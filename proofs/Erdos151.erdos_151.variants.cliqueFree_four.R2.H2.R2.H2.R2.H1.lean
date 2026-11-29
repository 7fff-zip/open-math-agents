import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R2

-- Step Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R2.H1
-- Credit: @IUnknownClass

/-!
Proves `Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R2.H1`:
for `52 <= n < 58` with `Erdos151.H n = 12` and a `K_4`-free graph `G` of max degree at most `11`,
`G.cliqueTransversalNumber <= n - Erdos151.H n`.

Case `n = 52` is ruled out by Kolodyazhny's 52-vertex triangle-free witness (`R(3,12) >= 53`,
adjacency matrix from the Google Research Ramsey number bounds dataset, Apache-2.0, with
matching-cover certificate). Cases `53 <= n <= 57` follow from the full-neighborhood exchange,
averaged safe-outsider bounds, and triangle-edge incidence rank contradiction, reusing
`Erdos151ThresholdTwelve.CoreDensity.small_link_extension` from the parent reduction.
-/

namespace Ramsey151Witness

private def rows : Array Nat :=
#[44017215603840,90164472848640,4400659583488,290293904098304,582788038264832,1161177761715200,2322356060299264,145510543392769,612571054082,400508388356,148030347018793,2328164340858896,152729039667236,6409199550530,1128889273417740,658951196639496,51267212673536,384004989665312,767460223486272,1254544981889544,2509227402731776,2854343191581186,3141304720557190,1990667412703237,2990783296831502,3729685175607317,2815033772425251,1407941820317783,1214995247464588,175990923985232,2322306005476024,141012368949621,1649302045418,291370667345360,582741296950184,285873308455761,290271623441056,580543247899712,1161086493702784,2322172995532032,140750646585344,17189688338,34362600580,1125977221959689,2251954710282258,275439747105,551133284418,1408477097628800,140849337991176,154717683728,149808904421408,18143140382784]

private def edge (a b : Nat) : Bool := (rows.getD a 0).testBit b

private def matrixOK : Bool :=
  (List.range 52).all fun a =>
    !(edge a a) && (List.range 52).all fun b => edge a b == edge b a

private def triangleOK : Bool :=
  (List.range 52).all fun a =>
    (List.range 52).all fun b =>
      !(edge a b) || ((rows.getD a 0 &&& rows.getD b 0) == 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem matrix_checked : matrixOK = true := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem triangle_checked : triangleOK = true := by rfl

private inductive Tree where
  | leaf (matching : List (Nat × Nat))
  | branch (vertex : Nat) (take skip : Tree)

private def kept (v : Nat) (pool : List Nat) : List Nat :=
  (pool.erase v).filter fun w => !(edge v w)

private def pairOK (a b : Nat) (pool : List Nat) (need : Nat) : Bool :=
  (pool.contains a && pool.contains b) && (edge a b && decide (0 < need))

private def matchOK : List (Nat × Nat) → List Nat → Nat → Bool
  | [], pool, need => decide (pool.length < need)
  | (a, b) :: rest, pool, need =>
      pairOK a b pool need && matchOK rest ((pool.erase a).erase b) (need - 1)

private def pivotOK (v : Nat) (pool : List Nat) (need : Nat) : Bool :=
  pool.contains v && decide (0 < need)

private def treeOK : Tree → List Nat → Nat → Bool
  | .leaf matching, pool, need => matchOK matching pool need
  | .branch v take skip, pool, need =>
      pivotOK v pool need &&
        (treeOK take (kept v pool) (need - 1) && treeOK skip (pool.erase v) need)

private theorem joinChecks (v : Nat) (take skip : Tree) (pool : List Nat) (need : Nat)
    (hv : pivotOK v pool need = true)
    (ht : treeOK take (kept v pool) (need - 1) = true)
    (hs : treeOK skip (pool.erase v) need = true) :
    treeOK (.branch v take skip) pool need = true := by
  rw [treeOK, hv, ht, hs] <;> rfl

-- Closed certificate subtrees and their incoming candidate lists.
set_option maxRecDepth 32768 in
private def treeRootTTTT : Tree :=
  (.leaf [(7, 33), (9, 35), (12, 39), (17, 29), (20, 45), (25, 50)])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTTTT : treeOK treeRootTTTT ([7, 9, 12, 17, 20, 25, 29, 33, 35, 39, 45, 49, 50]) 8 = true := by rfl

set_option maxRecDepth 32768 in
private def treeRootTTTST : Tree :=
  (.leaf [(9, 16), (17, 29), (6, 33), (7, 0), (20, 45), (25, 50)])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTTTST : treeOK treeRootTTTST ([0, 6, 7, 9, 16, 17, 20, 25, 29, 33, 45, 49, 50]) 8 = true := by rfl

set_option maxRecDepth 32768 in
private def treeRootTTTSS : Tree :=
  (.branch 45
    (.branch 2
      (.leaf [(35, 6), (33, 7), (47, 50)])
      (.leaf [(9, 35), (6, 33), (7, 47), (25, 50)]))
    (.branch 47
      (.leaf [(5, 17), (33, 6), (39, 16), (0, 25), (2, 9)])
      (.branch 0
        (.leaf [(2, 9), (16, 39), (33, 6), (29, 17), (5, 50)])
        (.branch 6
          (.leaf [(17, 5), (39, 16), (9, 2), (25, 50)])
          (.leaf [(7, 33), (29, 17), (5, 50), (25, 2), (35, 9), (16, 39)])))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTTTSS : treeOK treeRootTTTSS ([0, 2, 5, 6, 7, 9, 16, 17, 20, 25, 29, 33, 35, 39, 45, 47, 49, 50]) 9 = true := by rfl

private def treeRootTTTS : Tree := .branch 12 treeRootTTTST treeRootTTTSS
private theorem checkedRootTTTS : treeOK treeRootTTTS ([0, 2, 5, 6, 7, 9, 12, 16, 17, 20, 25, 29, 33, 35, 39, 45, 47, 49, 50]) 9 = true := by
  exact joinChecks 12 treeRootTTTST treeRootTTTSS ([0, 2, 5, 6, 7, 9, 12, 16, 17, 20, 25, 29, 33, 35, 39, 45, 47, 49, 50]) 9
    (by rfl) checkedRootTTTST checkedRootTTTSS

private def treeRootTTT : Tree := .branch 31 treeRootTTTT treeRootTTTS
private theorem checkedRootTTT : treeOK treeRootTTT ([0, 2, 5, 6, 7, 9, 12, 16, 17, 20, 25, 29, 31, 33, 35, 39, 45, 47, 49, 50]) 9 = true := by
  exact joinChecks 31 treeRootTTTT treeRootTTTS ([0, 2, 5, 6, 7, 9, 12, 16, 17, 20, 25, 29, 31, 33, 35, 39, 45, 47, 49, 50]) 9
    (by rfl) checkedRootTTTT checkedRootTTTS

set_option maxRecDepth 32768 in
private def treeRootTTSTT : Tree :=
  (.leaf [(6, 33), (15, 49), (25, 0), (39, 14), (43, 17), (5, 45)])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTTSTT : treeOK treeRootTTSTT ([0, 5, 6, 14, 15, 17, 25, 28, 33, 39, 43, 45, 49]) 8 = true := by rfl

set_option maxRecDepth 32768 in
private def treeRootTTSTS : Tree :=
  (.branch 0
    (.leaf [(6, 33), (15, 49), (30, 5), (17, 14), (2, 28), (16, 39)])
    (.branch 14
      (.leaf [(6, 33), (15, 49), (19, 45), (5, 30), (28, 16)])
      (.leaf [(15, 49), (19, 45), (25, 2), (30, 5), (17, 43), (33, 6), (35, 28), (16, 39)])))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTTSTS : treeOK treeRootTTSTS ([0, 2, 5, 6, 14, 15, 16, 17, 19, 25, 28, 30, 33, 35, 39, 43, 45, 49]) 9 = true := by rfl

private def treeRootTTST : Tree := .branch 9 treeRootTTSTT treeRootTTSTS
private theorem checkedRootTTST : treeOK treeRootTTST ([0, 2, 5, 6, 9, 14, 15, 16, 17, 19, 25, 28, 30, 33, 35, 39, 43, 45, 49]) 9 = true := by
  exact joinChecks 9 treeRootTTSTT treeRootTTSTS ([0, 2, 5, 6, 9, 14, 15, 16, 17, 19, 25, 28, 30, 33, 35, 39, 43, 45, 49]) 9
    (by rfl) checkedRootTTSTT checkedRootTTSTS

set_option maxRecDepth 32768 in
private def treeRootTTSST : Tree :=
  (.branch 2
    (.branch 5
      (.leaf [(15, 49), (16, 39), (29, 6), (33, 48)])
      (.branch 6
        (.leaf [(15, 49), (16, 39), (17, 48), (19, 50)])
        (.leaf [(15, 49), (16, 39), (19, 50), (29, 17), (33, 48)])))
    (.branch 5
      (.leaf [(14, 39), (15, 49), (19, 9), (16, 28), (29, 6), (33, 48)])
      (.branch 9
        (.leaf [(12, 39), (15, 49), (6, 33), (48, 17), (14, 50), (28, 29)])
        (.branch 14
          (.leaf [(12, 19), (15, 49), (16, 28), (29, 6), (33, 48)])
          (.branch 28
            (.leaf [(6, 33), (15, 49), (17, 48), (19, 12)])
            (.branch 6
              (.leaf [(15, 49), (16, 39), (12, 19), (17, 48)])
              (.leaf [(15, 49), (16, 39), (12, 19), (29, 17), (33, 48)])))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTTSST : treeOK treeRootTTSST ([2, 5, 6, 9, 12, 14, 15, 16, 17, 19, 20, 28, 29, 30, 33, 39, 48, 49, 50]) 9 = true := by rfl

set_option maxRecDepth 32768 in
private def treeRootTTSSS : Tree :=
  (.branch 5
    (.branch 28
      (.leaf [(6, 33), (9, 19), (14, 39), (15, 49), (20, 43)])
      (.branch 9
        (.leaf [(7, 33), (6, 29), (14, 39), (15, 49), (20, 43)])
        (.branch 33
          (.leaf [(15, 49), (16, 39), (25, 2), (14, 35)])
          (.branch 14
            (.leaf [(6, 29), (15, 49), (16, 43), (25, 48)])
            (.leaf [(2, 25), (15, 49), (20, 43), (16, 39), (29, 6), (35, 48)])))))
    (.branch 2
      (.branch 33
        (.leaf [(15, 49), (17, 29), (20, 45), (16, 39), (19, 50)])
        (.branch 43
          (.leaf [(7, 30), (10, 39), (15, 49), (19, 45), (29, 6)])
          (.branch 45
            (.leaf [(6, 35), (7, 30), (10, 39), (15, 49)])
            (.branch 6
              (.leaf [(7, 30), (10, 39), (15, 49), (17, 48), (19, 50)])
              (.leaf [(7, 30), (10, 39), (15, 49), (19, 50), (29, 17), (35, 48)])))))
      (.branch 16
        (.branch 33
          (.leaf [(15, 49), (25, 50), (19, 12), (29, 17), (14, 35)])
          (.branch 35
            (.leaf [(7, 30), (15, 49), (17, 29), (19, 50)])
            (.branch 17
              (.leaf [(7, 30), (12, 19), (15, 49), (25, 50)])
              (.leaf [(6, 29), (7, 30), (12, 19), (14, 50), (15, 49), (25, 48)]))))
        (.branch 35
          (.leaf [(15, 49), (25, 50), (30, 7), (31, 19), (39, 10), (33, 43), (17, 29), (20, 45)])
          (.branch 19
            (.leaf [(15, 49), (20, 43), (25, 48), (30, 7), (28, 29), (6, 33), (10, 39), (14, 17)])
            (.branch 33
              (.leaf [(9, 30), (12, 39), (15, 49), (20, 45), (25, 50), (14, 17), (28, 29)])
              (.branch 17
                (.leaf [(6, 31), (12, 39), (10, 9), (15, 49), (20, 45), (25, 50), (28, 7)])
                (.branch 50
                  (.leaf [(7, 30), (9, 10), (12, 39), (15, 49), (20, 45), (29, 6)])
                  (.leaf [(14, 39), (10, 9), (12, 43), (15, 49), (20, 45), (25, 48), (30, 7), (28, 29), (6, 31)])))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTTSSS : treeOK treeRootTTSSS ([2, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 19, 20, 25, 28, 29, 30, 31, 33, 35, 39, 43, 45, 48, 49, 50]) 10 = true := by rfl

private def treeRootTTSS : Tree := .branch 0 treeRootTTSST treeRootTTSSS
private theorem checkedRootTTSS : treeOK treeRootTTSS ([0, 2, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 19, 20, 25, 28, 29, 30, 31, 33, 35, 39, 43, 45, 48, 49, 50]) 10 = true := by
  exact joinChecks 0 treeRootTTSST treeRootTTSSS ([0, 2, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 19, 20, 25, 28, 29, 30, 31, 33, 35, 39, 43, 45, 48, 49, 50]) 10
    (by rfl) checkedRootTTSST checkedRootTTSSS

private def treeRootTTS : Tree := .branch 47 treeRootTTST treeRootTTSS
private theorem checkedRootTTS : treeOK treeRootTTS ([0, 2, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 19, 20, 25, 28, 29, 30, 31, 33, 35, 39, 43, 45, 47, 48, 49, 50]) 10 = true := by
  exact joinChecks 47 treeRootTTST treeRootTTSS ([0, 2, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 19, 20, 25, 28, 29, 30, 31, 33, 35, 39, 43, 45, 47, 48, 49, 50]) 10
    (by rfl) checkedRootTTST checkedRootTTSS

private def treeRootTT : Tree := .branch 3 treeRootTTT treeRootTTS
private theorem checkedRootTT : treeOK treeRootTT ([0, 2, 3, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 19, 20, 25, 28, 29, 30, 31, 33, 35, 39, 43, 45, 47, 48, 49, 50]) 10 = true := by
  exact joinChecks 3 treeRootTTT treeRootTTS ([0, 2, 3, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 19, 20, 25, 28, 29, 30, 31, 33, 35, 39, 43, 45, 47, 48, 49, 50]) 10
    (by rfl) checkedRootTTT checkedRootTTS

set_option maxRecDepth 32768 in
private def treeRootTSTTT : Tree :=
  (.leaf [(34, 49), (39, 10), (6, 35), (48, 47), (29, 45), (19, 40), (15, 38)])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTSTTT : treeOK treeRootTSTTT ([6, 10, 15, 19, 29, 34, 35, 38, 39, 40, 45, 47, 48, 49]) 8 = true := by rfl

set_option maxRecDepth 32768 in
private def treeRootTSTTS : Tree :=
  (.branch 47
    (.leaf [(19, 45), (5, 34), (38, 15), (39, 51), (4, 35), (6, 37)])
    (.branch 6
      (.leaf [(4, 49), (39, 10), (5, 34), (7, 38), (15, 40), (19, 45)])
      (.branch 45
        (.leaf [(7, 34), (40, 15), (48, 35), (4, 49), (37, 10)])
        (.leaf [(19, 40), (29, 4), (35, 48), (51, 39), (5, 10), (37, 49), (15, 38), (7, 34)]))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTSTTS : treeOK treeRootTSTTS ([4, 5, 6, 7, 10, 15, 19, 29, 34, 35, 37, 38, 39, 40, 45, 47, 48, 49, 51]) 9 = true := by rfl

private def treeRootTSTT : Tree := .branch 30 treeRootTSTTT treeRootTSTTS
private theorem checkedRootTSTT : treeOK treeRootTSTT ([4, 5, 6, 7, 10, 15, 19, 29, 30, 34, 35, 37, 38, 39, 40, 45, 47, 48, 49, 51]) 9 = true := by
  exact joinChecks 30 treeRootTSTTT treeRootTSTTS ([4, 5, 6, 7, 10, 15, 19, 29, 30, 34, 35, 37, 38, 39, 40, 45, 47, 48, 49, 51]) 9
    (by rfl) checkedRootTSTTT checkedRootTSTTS

set_option maxRecDepth 32768 in
private def treeRootTSTST : Tree :=
  (.branch 35
    (.leaf [(34, 49), (39, 10), (15, 38), (29, 45), (19, 31), (40, 47)])
    (.branch 47
      (.branch 15
        (.leaf [(14, 39), (19, 45)])
        (.leaf [(14, 39), (34, 49), (38, 45), (19, 42)]))
      (.branch 15
        (.leaf [(10, 39), (25, 48), (28, 29), (6, 31), (19, 45)])
        (.leaf [(14, 39), (10, 42), (25, 48), (34, 49), (6, 29), (28, 40), (19, 31), (38, 45)]))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTSTST : treeOK treeRootTSTST ([6, 10, 14, 15, 19, 25, 28, 29, 31, 34, 35, 38, 39, 40, 42, 45, 47, 48, 49]) 9 = true := by rfl

set_option maxRecDepth 32768 in
private def treeRootTSTSS : Tree :=
  (.branch 35
    (.branch 47
      (.leaf [(19, 45), (5, 34), (38, 15), (23, 39), (49, 37)])
      (.branch 5
        (.leaf [(7, 38), (19, 40), (15, 49), (29, 23), (37, 25)])
        (.leaf [(7, 34), (10, 37), (25, 51), (39, 23), (29, 45), (49, 15), (38, 31), (19, 40)])))
    (.branch 10
      (.branch 29
        (.leaf [(48, 25), (7, 34), (49, 15), (38, 31), (19, 40)])
        (.branch 31
          (.leaf [(51, 25), (48, 23), (7, 28), (34, 49), (15, 40)])
          (.branch 49
            (.leaf [(6, 51), (25, 48), (7, 28), (38, 45)])
            (.leaf [(4, 25), (6, 51), (23, 48), (34, 7), (28, 40), (15, 38), (19, 45)]))))
      (.branch 29
        (.branch 15
          (.leaf [(7, 34), (5, 31), (9, 19), (48, 25), (37, 14)])
          (.leaf [(40, 19), (42, 7), (48, 25), (51, 39), (14, 37), (49, 34), (5, 31), (9, 38)]))
        (.branch 31
          (.branch 49
            (.leaf [(14, 39), (40, 28), (7, 42), (48, 25)])
            (.branch 7
              (.leaf [(15, 40), (14, 37), (23, 39), (48, 25)])
              (.leaf [(9, 34), (28, 40), (15, 42), (14, 37), (23, 39), (48, 25)])))
          (.branch 7
            (.leaf [(5, 45), (9, 19), (40, 15), (4, 49), (6, 37), (14, 39), (23, 48), (25, 51)])
            (.branch 49
              (.leaf [(5, 45), (6, 51), (14, 39), (25, 48), (28, 40), (38, 9), (19, 42)])
              (.branch 19
                (.leaf [(4, 25), (5, 34), (15, 38), (47, 48), (23, 39), (14, 37), (6, 51)])
                (.branch 25
                  (.branch 15
                    (.leaf [(9, 34), (5, 45), (14, 39)])
                    (.branch 5
                      (.leaf [(9, 38), (14, 39), (28, 40)])
                      (.leaf [(14, 39), (28, 40), (34, 9), (38, 45)])))
                  (.branch 15
                    (.leaf [(9, 34), (5, 45), (47, 48), (23, 39), (14, 37), (6, 51)])
                    (.branch 39
                      (.leaf [(6, 37), (28, 40), (47, 48), (5, 34), (9, 38)])
                      (.branch 5
                        (.leaf [(9, 38), (14, 37), (6, 51), (23, 48), (28, 40)])
                        (.leaf [(14, 37), (6, 51), (23, 48), (28, 40), (34, 9), (38, 45)]))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTSTSS : treeOK treeRootTSTSS ([4, 5, 6, 7, 9, 10, 14, 15, 19, 23, 25, 28, 29, 31, 34, 35, 37, 38, 39, 40, 42, 45, 47, 48, 49, 51]) 10 = true := by rfl

private def treeRootTSTS : Tree := .branch 30 treeRootTSTST treeRootTSTSS
private theorem checkedRootTSTS : treeOK treeRootTSTS ([4, 5, 6, 7, 9, 10, 14, 15, 19, 23, 25, 28, 29, 30, 31, 34, 35, 37, 38, 39, 40, 42, 45, 47, 48, 49, 51]) 10 = true := by
  exact joinChecks 30 treeRootTSTST treeRootTSTSS ([4, 5, 6, 7, 9, 10, 14, 15, 19, 23, 25, 28, 29, 30, 31, 34, 35, 37, 38, 39, 40, 42, 45, 47, 48, 49, 51]) 10
    (by rfl) checkedRootTSTST checkedRootTSTSS

private def treeRootTST : Tree := .branch 2 treeRootTSTT treeRootTSTS
private theorem checkedRootTST : treeOK treeRootTST ([2, 4, 5, 6, 7, 9, 10, 14, 15, 19, 23, 25, 28, 29, 30, 31, 34, 35, 37, 38, 39, 40, 42, 45, 47, 48, 49, 51]) 10 = true := by
  exact joinChecks 2 treeRootTSTT treeRootTSTS ([2, 4, 5, 6, 7, 9, 10, 14, 15, 19, 23, 25, 28, 29, 30, 31, 34, 35, 37, 38, 39, 40, 42, 45, 47, 48, 49, 51]) 10
    (by rfl) checkedRootTSTT checkedRootTSTS

set_option maxRecDepth 32768 in
private def treeRootTSSTT : Tree :=
  (.branch 14
    (.leaf [(5, 45), (42, 15), (0, 23), (49, 4), (25, 51), (6, 33)])
    (.branch 25
      (.leaf [(6, 33), (28, 3), (39, 23), (45, 5), (17, 42)])
      (.leaf [(28, 3), (0, 45), (5, 17), (42, 15), (4, 33), (6, 37), (49, 23), (39, 51)])))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTSSTT : treeOK treeRootTSSTT ([0, 3, 4, 5, 6, 14, 15, 17, 23, 25, 28, 33, 37, 39, 42, 45, 49, 51]) 9 = true := by rfl

set_option maxRecDepth 32768 in
private def treeRootTSSTS : Tree :=
  (.branch 14
    (.branch 45
      (.leaf [(34, 49), (15, 42), (23, 30), (4, 25), (33, 6)])
      (.branch 4
        (.leaf [(0, 23), (5, 34), (6, 51), (19, 42), (15, 38)])
        (.leaf [(19, 42), (16, 28), (33, 6), (38, 15), (0, 25), (51, 30), (5, 34), (23, 49)])))
    (.branch 30
      (.branch 42
        (.leaf [(6, 33), (25, 0), (34, 49), (38, 45)])
        (.branch 45
          (.leaf [(25, 2), (28, 35), (6, 33), (34, 49), (15, 36)])
          (.branch 15
            (.branch 28
              (.leaf [(0, 25), (6, 33)])
              (.leaf [(2, 25), (0, 35), (6, 33), (16, 39)]))
            (.branch 28
              (.leaf [(0, 25), (6, 33), (17, 38), (34, 49)])
              (.leaf [(2, 25), (0, 35), (6, 33), (16, 39), (17, 38), (34, 49)])))))
      (.branch 42
        (.branch 25
          (.leaf [(6, 33), (28, 3), (36, 5), (34, 49), (23, 39)])
          (.leaf [(28, 3), (36, 5), (34, 49), (4, 33), (37, 6), (38, 45), (0, 23), (39, 51)]))
        (.branch 25
          (.branch 3
            (.leaf [(33, 6), (36, 5), (17, 38), (45, 16), (39, 23)])
            (.leaf [(19, 45), (33, 6), (35, 28), (16, 39), (23, 49), (34, 5), (17, 38), (15, 36)]))
          (.branch 45
            (.branch 49
              (.leaf [(2, 28), (33, 6), (39, 51)])
              (.leaf [(34, 3), (15, 36), (37, 6), (33, 4), (35, 28), (2, 23), (39, 51)]))
            (.branch 49
              (.leaf [(0, 35), (2, 28), (3, 19), (16, 39), (33, 6), (36, 5), (17, 38)])
              (.branch 3
                (.leaf [(2, 23), (0, 35), (4, 33), (36, 5), (17, 38), (6, 37), (16, 39)])
                (.branch 6
                  (.leaf [(0, 23), (2, 28), (16, 39), (34, 5), (17, 38), (15, 36)])
                  (.branch 5
                    (.leaf [(15, 38), (33, 4), (37, 16), (51, 39), (0, 23), (2, 28)])
                    (.branch 16
                      (.leaf [(2, 23), (0, 35), (4, 33), (17, 38), (15, 36)])
                      (.branch 23
                        (.leaf [(17, 38), (15, 36), (28, 35), (4, 33)])
                        (.leaf [(0, 35), (2, 28), (4, 33), (17, 38), (15, 36), (39, 51)]))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTSSTS : treeOK treeRootTSSTS ([0, 2, 3, 4, 5, 6, 14, 15, 16, 17, 19, 23, 25, 28, 30, 33, 34, 35, 36, 37, 38, 39, 42, 45, 49, 51]) 10 = true := by rfl

private def treeRootTSST : Tree := .branch 9 treeRootTSSTT treeRootTSSTS
private theorem checkedRootTSST : treeOK treeRootTSST ([0, 2, 3, 4, 5, 6, 9, 14, 15, 16, 17, 19, 23, 25, 28, 30, 33, 34, 35, 36, 37, 38, 39, 42, 45, 49, 51]) 10 = true := by
  exact joinChecks 9 treeRootTSSTT treeRootTSSTS ([0, 2, 3, 4, 5, 6, 9, 14, 15, 16, 17, 19, 23, 25, 28, 30, 33, 34, 35, 36, 37, 38, 39, 42, 45, 49, 51]) 10
    (by rfl) checkedRootTSSTT checkedRootTSSTS

set_option maxRecDepth 32768 in
private def treeRootTSSST : Tree :=
  (.branch 35
    (.branch 15
      (.branch 25
        (.leaf [(7, 33), (16, 39)])
        (.branch 23
          (.leaf [(7, 33), (16, 37)])
          (.branch 16
            (.leaf [(7, 33), (20, 51)])
            (.leaf [(7, 33), (37, 20), (39, 51)]))))
      (.branch 23
        (.leaf [(3, 19), (16, 37), (18, 25), (20, 51), (38, 7)])
        (.branch 25
          (.leaf [(3, 19), (16, 39), (38, 7), (33, 40)])
          (.branch 37
            (.leaf [(3, 19), (38, 7), (33, 40), (39, 51)])
            (.leaf [(3, 19), (16, 39), (18, 49), (20, 51), (38, 7), (33, 40)])))))
    (.branch 25
      (.branch 15
        (.leaf [(14, 39), (19, 9), (16, 28), (7, 33), (6, 29)])
        (.branch 28
          (.leaf [(6, 33), (14, 39), (23, 49), (38, 9)])
          (.branch 19
            (.leaf [(14, 39), (38, 7), (33, 6), (29, 23)])
            (.leaf [(3, 14), (40, 33), (6, 29), (49, 23), (39, 16), (9, 38), (7, 42)]))))
      (.branch 23
        (.branch 3
          (.leaf [(4, 33), (18, 6), (51, 20), (37, 16), (9, 38), (7, 42)])
          (.branch 6
            (.branch 42
              (.leaf [(9, 38)])
              (.leaf [(7, 28), (16, 9), (19, 40), (15, 38)]))
            (.branch 7
              (.leaf [(14, 37), (15, 40), (16, 9), (20, 51)])
              (.leaf [(4, 33), (14, 37), (20, 51), (28, 16), (9, 38), (15, 40), (19, 42)]))))
        (.branch 28
          (.branch 6
            (.branch 15
              (.leaf [(9, 19), (14, 39)])
              (.leaf [(4, 49), (14, 39), (38, 9), (19, 42)]))
            (.branch 49
              (.leaf [(14, 39), (20, 51), (33, 48), (38, 9)])
              (.branch 9
                (.branch 14
                  (.leaf [(4, 33), (15, 42), (20, 51)])
                  (.leaf [(4, 33), (15, 42), (37, 20), (39, 51)]))
                (.branch 14
                  (.leaf [(4, 33), (19, 42), (15, 38), (20, 51)])
                  (.leaf [(4, 33), (19, 42), (15, 38), (37, 20), (39, 51)])))))
          (.branch 6
            (.branch 15
              (.leaf [(0, 7), (19, 9), (2, 14), (16, 39)])
              (.branch 9
                (.leaf [(0, 7), (4, 49), (39, 14), (3, 48)])
                (.branch 42
                  (.leaf [(4, 49), (39, 14), (3, 48)])
                  (.leaf [(0, 7), (2, 14), (4, 49), (16, 39), (40, 19), (3, 48)]))))
            (.branch 15
              (.branch 9
                (.leaf [(0, 7), (29, 4), (33, 48), (14, 37), (20, 51)])
                (.branch 14
                  (.leaf [(0, 7), (20, 51), (29, 4), (33, 48)])
                  (.branch 33
                    (.branch 16
                      (.leaf [(20, 51)])
                      (.leaf [(37, 20), (39, 51)]))
                    (.branch 16
                      (.leaf [(0, 7), (4, 29), (20, 51)])
                      (.leaf [(0, 7), (4, 29), (37, 20), (39, 51)])))))
              (.branch 7
                (.leaf [(18, 49), (4, 29), (40, 19), (48, 3), (2, 9), (14, 37), (16, 39), (20, 51)])
                (.branch 9
                  (.branch 4
                    (.branch 14
                      (.leaf [(20, 51)])
                      (.leaf [(3, 48), (37, 20), (39, 51)]))
                    (.branch 14
                      (.leaf [(18, 49), (20, 51), (40, 33)])
                      (.leaf [(3, 48), (18, 49), (33, 40), (37, 20), (39, 51)])))
                  (.branch 14
                    (.leaf [(16, 42), (18, 49), (19, 40), (20, 51), (29, 4), (33, 48)])
                    (.branch 4
                      (.branch 16
                        (.leaf [(20, 51), (40, 19), (3, 48)])
                        (.leaf [(2, 42), (37, 20), (39, 51), (40, 19), (3, 48)]))
                      (.branch 16
                        (.branch 3
                          (.leaf [(18, 49), (20, 51), (33, 40)])
                          (.leaf [(18, 49), (19, 40), (20, 51), (33, 48)]))
                        (.branch 19
                          (.leaf [(18, 49), (33, 48), (37, 20), (39, 51)])
                          (.leaf [(2, 42), (3, 48), (18, 49), (33, 40), (37, 20), (39, 51)])))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTSSST : treeOK treeRootTSSST ([0, 2, 3, 4, 6, 7, 9, 14, 15, 16, 18, 19, 20, 23, 25, 28, 29, 33, 35, 37, 38, 39, 40, 42, 48, 49, 51]) 10 = true := by rfl

set_option maxRecDepth 32768 in
private def treeRootTSSSS : Tree :=
  (.branch 9
    (.branch 25
      (.branch 29
        (.leaf [(12, 39), (14, 3), (49, 15), (40, 33), (7, 42)])
        (.branch 15
          (.leaf [(12, 39), (14, 17), (20, 45), (28, 7), (31, 6)])
          (.leaf [(12, 39), (20, 45), (23, 49), (31, 6), (3, 14), (17, 42), (7, 28), (33, 40)])))
      (.branch 6
        (.branch 23
          (.leaf [(20, 45), (7, 28), (3, 14), (15, 40), (17, 42)])
          (.branch 3
            (.leaf [(4, 49), (12, 39), (20, 45), (0, 7), (40, 17)])
            (.leaf [(4, 49), (12, 39), (20, 45), (0, 7), (48, 17), (14, 50), (28, 40), (15, 42)])))
        (.branch 23
          (.branch 40
            (.leaf [(3, 14), (4, 31), (7, 42), (12, 37), (18, 45)])
            (.leaf [(12, 37), (18, 45), (20, 51), (31, 4), (33, 7), (28, 3), (14, 17), (15, 42)]))
          (.branch 14
            (.branch 4
              (.leaf [(18, 45), (0, 7), (20, 51), (28, 40), (15, 42)])
              (.branch 7
                (.leaf [(29, 45), (18, 49), (15, 40), (20, 51)])
                (.leaf [(31, 0), (42, 15), (48, 33), (40, 28), (29, 45), (18, 49), (20, 51)])))
            (.branch 28
              (.leaf [(0, 31), (4, 33), (48, 17), (42, 15), (12, 39), (51, 20), (37, 49), (18, 45)])
              (.branch 4
                (.branch 15
                  (.leaf [(7, 0), (17, 48), (18, 45), (12, 37), (20, 51)])
                  (.branch 17
                    (.leaf [(7, 0), (18, 45), (12, 37), (20, 51)])
                    (.branch 20
                      (.leaf [(0, 7), (3, 48), (12, 39)])
                      (.leaf [(3, 48), (18, 45), (0, 7), (37, 12), (39, 51)]))))
                (.branch 15
                  (.branch 45
                    (.leaf [(7, 33), (17, 48), (37, 12)])
                    (.branch 0
                      (.leaf [(29, 17), (33, 48), (12, 37), (20, 51)])
                      (.branch 12
                        (.leaf [(7, 33), (20, 51), (29, 17)])
                        (.leaf [(7, 33), (29, 17), (37, 20), (39, 51)]))))
                  (.branch 17
                    (.leaf [(31, 0), (7, 33), (12, 39), (51, 20), (37, 49), (18, 45)])
                    (.branch 45
                      (.leaf [(3, 48), (40, 33), (7, 42), (49, 37), (12, 39)])
                      (.branch 7
                        (.branch 37
                          (.leaf [(3, 48), (39, 51)])
                          (.leaf [(3, 48), (12, 39), (18, 49), (20, 51)]))
                        (.branch 37
                          (.leaf [(0, 31), (3, 48), (33, 40), (39, 51)])
                          (.leaf [(0, 31), (3, 48), (12, 39), (18, 49), (20, 51), (33, 40)]))))))))))))
    (.branch 37
      (.branch 7
        (.branch 19
          (.leaf [(2, 23), (39, 51), (4, 29), (17, 48)])
          (.leaf [(18, 45), (50, 23), (2, 31), (39, 51), (3, 15), (40, 17), (29, 4), (35, 48)]))
        (.branch 19
          (.branch 23
            (.leaf [(17, 38), (15, 36), (28, 35), (4, 33)])
            (.branch 29
              (.leaf [(0, 35), (15, 38), (33, 48), (39, 51)])
              (.branch 35
                (.leaf [(17, 38), (15, 36), (39, 51)])
                (.branch 48
                  (.leaf [(2, 28), (15, 38), (39, 51)])
                  (.leaf [(2, 28), (4, 33), (17, 38), (15, 36), (39, 51)])))))
          (.branch 23
            (.branch 15
              (.leaf [(18, 45), (28, 35), (31, 4)])
              (.branch 4
                (.leaf [(18, 45), (34, 3), (28, 40), (38, 17)])
                (.leaf [(18, 45), (31, 38), (33, 40), (17, 42), (34, 3), (28, 35)])))
            (.branch 28
              (.leaf [(18, 45), (0, 31), (4, 33), (39, 51), (36, 48), (15, 38), (17, 42)])
              (.branch 15
                (.branch 4
                  (.leaf [(0, 45), (17, 48), (39, 51)])
                  (.leaf [(2, 31), (18, 45), (0, 35), (29, 17), (33, 48), (39, 51)]))
                (.branch 17
                  (.leaf [(2, 31), (3, 34), (18, 45), (0, 35), (4, 33), (39, 51)])
                  (.branch 4
                    (.leaf [(0, 45), (2, 42), (34, 3), (36, 48), (38, 50), (39, 51)])
                    (.leaf [(18, 45), (29, 36), (34, 3), (39, 51), (40, 33), (48, 35), (0, 31), (2, 42), (38, 50)]))))))))
      (.branch 3
        (.branch 0
          (.branch 6
            (.branch 12
              (.leaf [(4, 49), (16, 42), (17, 40)])
              (.leaf [(2, 42), (4, 49), (16, 39), (40, 17), (38, 50)]))
            (.branch 17
              (.leaf [(2, 12), (16, 39), (18, 49), (4, 33), (20, 51)])
              (.branch 4
                (.branch 12
                  (.leaf [(16, 42), (20, 51)])
                  (.leaf [(2, 42), (16, 39), (20, 51), (38, 50)]))
                (.leaf [(18, 49), (20, 51), (29, 36), (33, 40), (50, 38), (2, 12), (39, 16)]))))
          (.branch 4
            (.branch 38
              (.leaf [(18, 6), (20, 51), (2, 23), (39, 16)])
              (.leaf [(36, 7), (40, 17), (50, 23), (2, 12), (42, 16), (39, 51), (6, 18), (20, 45)]))
            (.branch 6
              (.leaf [(20, 45), (36, 7), (40, 17), (49, 23), (16, 39), (42, 2), (12, 38), (25, 50)])
              (.branch 38
                (.leaf [(20, 51), (33, 40), (35, 42), (16, 39), (36, 29), (2, 23), (25, 18)])
                (.branch 2
                  (.branch 45
                    (.leaf [(17, 40), (33, 7), (39, 51)])
                    (.leaf [(16, 39), (18, 49), (20, 51), (7, 33), (36, 29), (17, 40)]))
                  (.branch 16
                    (.leaf [(12, 35), (20, 51), (7, 33), (36, 29), (17, 40), (18, 25), (49, 23)])
                    (.branch 23
                      (.leaf [(12, 35), (36, 7), (33, 40), (17, 42), (18, 25), (45, 20)])
                      (.branch 7
                        (.leaf [(35, 12), (39, 51), (20, 45), (29, 17), (49, 18), (25, 50)])
                        (.leaf [(33, 40), (36, 29), (17, 42), (35, 12), (39, 51), (20, 45), (49, 18), (25, 50)])))))))))
        (.branch 7
          (.branch 23
            (.branch 6
              (.leaf [(4, 25), (12, 19), (14, 17), (15, 40), (16, 45)])
              (.branch 19
                (.leaf [(17, 14), (18, 25), (4, 35), (20, 51)])
                (.leaf [(12, 35), (14, 17), (15, 40), (4, 31), (16, 45), (18, 25), (20, 51)])))
            (.branch 25
              (.leaf [(10, 39), (20, 45), (16, 31), (49, 15), (6, 29), (12, 19), (35, 14), (17, 40)])
              (.branch 6
                (.branch 14
                  (.leaf [(4, 49), (12, 19), (15, 40), (16, 45)])
                  (.leaf [(2, 12), (4, 49), (10, 39), (15, 40), (16, 45), (17, 48), (19, 50)]))
                (.branch 14
                  (.branch 45
                    (.leaf [(31, 4), (40, 15)])
                    (.leaf [(12, 19), (16, 31), (18, 49), (4, 29), (15, 40), (20, 51)]))
                  (.branch 19
                    (.branch 4
                      (.leaf [(10, 39), (17, 48), (20, 51)])
                      (.leaf [(10, 39), (15, 49), (20, 51), (29, 17), (35, 48)]))
                    (.branch 4
                      (.leaf [(2, 12), (10, 39), (15, 40), (16, 45), (17, 48), (20, 51)])
                      (.branch 39
                        (.leaf [(2, 31), (20, 45), (18, 49), (15, 40), (29, 17)])
                        (.branch 45
                          (.leaf [(31, 2), (12, 35), (48, 17), (40, 15)])
                          (.leaf [(16, 31), (2, 12), (18, 49), (15, 40), (20, 51), (29, 17), (35, 48)])))))))))
          (.branch 23
            (.branch 35
              (.branch 45
                (.leaf [(10, 33), (17, 40), (15, 36)])
                (.leaf [(10, 33), (16, 31), (18, 25), (19, 40), (17, 38), (15, 36), (20, 51)]))
              (.branch 19
                (.branch 6
                  (.branch 14
                    (.leaf [(4, 25), (15, 38), (16, 28)])
                    (.leaf [(4, 25), (16, 28), (17, 38), (15, 36)]))
                  (.branch 25
                    (.leaf [(10, 33), (16, 28), (14, 17), (36, 15)])
                    (.branch 14
                      (.leaf [(4, 33), (15, 38), (16, 28), (20, 51)])
                      (.leaf [(4, 33), (16, 28), (17, 38), (15, 36), (20, 51)]))))
                (.branch 38
                  (.leaf [(14, 36), (20, 51), (4, 25), (18, 6), (10, 33), (40, 28), (16, 42)])
                  (.branch 6
                    (.branch 42
                      (.leaf [(4, 25), (14, 36), (20, 45)])
                      (.branch 40
                        (.leaf [(4, 25), (14, 36), (16, 45)])
                        (.leaf [(4, 25), (15, 36), (14, 17), (20, 45), (16, 28)])))
                    (.branch 16
                      (.branch 25
                        (.leaf [(10, 33), (14, 17), (36, 15)])
                        (.branch 33
                          (.leaf [(15, 36), (14, 17)])
                          (.branch 14
                            (.leaf [(15, 40), (20, 51)])
                            (.leaf [(17, 40), (15, 36), (20, 51)]))))
                      (.branch 40
                        (.leaf [(10, 42), (14, 36), (31, 4), (18, 25), (45, 20)])
                        (.branch 4
                          (.leaf [(10, 42), (15, 36), (14, 17), (18, 45), (20, 51)])
                          (.branch 42
                            (.branch 18
                              (.leaf [(14, 36), (20, 51)])
                              (.leaf [(14, 36), (25, 51), (20, 45)]))
                            (.branch 14
                              (.branch 18
                                (.leaf [(10, 33), (20, 51)])
                                (.leaf [(10, 33), (25, 51), (20, 45)]))
                              (.branch 18
                                (.leaf [(10, 33), (15, 36), (20, 51)])
                                (.leaf [(10, 33), (15, 36), (25, 51), (20, 45)])))))))))))
            (.branch 35
              (.branch 45
                (.leaf [(17, 40), (30, 51), (31, 2), (25, 50), (33, 10), (34, 49), (15, 36)])
                (.branch 15
                  (.branch 25
                    (.leaf [(17, 29), (19, 31), (16, 39), (10, 33)])
                    (.leaf [(2, 31), (16, 39), (10, 33), (17, 29), (18, 30), (19, 50), (20, 51)]))
                  (.branch 25
                    (.branch 17
                      (.leaf [(19, 31), (16, 39), (10, 33), (34, 49)])
                      (.leaf [(29, 36), (34, 49), (38, 31), (16, 39), (10, 33), (19, 40)]))
                    (.branch 31
                      (.leaf [(20, 51), (30, 18), (34, 49), (36, 29), (17, 40), (33, 10)])
                      (.branch 17
                        (.leaf [(16, 39), (10, 33), (19, 50), (20, 51), (30, 18), (34, 49)])
                        (.leaf [(16, 39), (10, 33), (20, 51), (29, 36), (30, 18), (34, 49), (38, 50), (19, 40)]))))))
              (.branch 25
                (.branch 15
                  (.branch 16
                    (.leaf [(10, 33), (6, 29), (12, 19), (14, 17)])
                    (.branch 29
                      (.leaf [(14, 39), (10, 33), (12, 19)])
                      (.branch 19
                        (.leaf [(6, 33), (10, 39), (14, 17)])
                        (.leaf [(12, 39), (10, 33), (6, 31), (14, 17), (20, 45)]))))
                  (.branch 16
                    (.branch 17
                      (.leaf [(6, 33), (12, 19), (34, 49)])
                      (.leaf [(10, 33), (6, 29), (14, 36), (34, 49), (38, 12), (19, 40)]))
                    (.branch 17
                      (.branch 19
                        (.leaf [(6, 33), (10, 39), (34, 49)])
                        (.leaf [(12, 39), (10, 33), (6, 31), (20, 45), (34, 49)]))
                      (.branch 19
                        (.leaf [(28, 29), (6, 33), (10, 39), (14, 36), (34, 49)])
                        (.branch 29
                          (.leaf [(14, 39), (12, 38), (34, 49), (40, 33), (10, 42)])
                          (.leaf [(20, 45), (28, 40), (34, 49), (36, 14), (42, 10), (33, 6), (31, 38), (12, 39)]))))))
                (.branch 31
                  (.branch 17
                    (.leaf [(12, 39), (10, 33), (28, 50), (34, 49), (15, 36), (18, 30), (45, 20)])
                    (.branch 15
                      (.branch 39
                        (.leaf [(20, 45), (18, 30), (29, 28)])
                        (.branch 45
                          (.leaf [(10, 33), (14, 50), (30, 51)])
                          (.leaf [(10, 33), (14, 50), (18, 30), (20, 51), (28, 29)])))
                      (.branch 39
                        (.leaf [(20, 45), (30, 18), (34, 49), (50, 28), (29, 36), (40, 33)])
                        (.branch 18
                          (.leaf [(20, 51), (42, 10), (14, 50), (28, 29), (36, 48), (33, 40)])
                          (.leaf [(30, 51), (20, 45), (34, 49), (42, 10), (14, 50), (28, 29), (36, 48), (33, 40)])))))
                  (.branch 45
                    (.branch 14
                      (.leaf [(28, 40), (34, 49), (15, 42), (10, 33), (4, 30), (6, 51)])
                      (.branch 33
                        (.leaf [(17, 42), (30, 51), (34, 49), (15, 36), (39, 12)])
                        (.leaf [(6, 51), (30, 4), (34, 49), (50, 28), (2, 12), (39, 10), (36, 48), (15, 40), (17, 42)])))
                    (.branch 17
                      (.branch 39
                        (.branch 49
                          (.leaf [(2, 28), (6, 33), (19, 50)])
                          (.branch 4
                            (.leaf [(2, 28), (6, 18), (15, 36), (19, 50)])
                            (.leaf [(2, 28), (15, 36), (19, 50), (30, 18), (6, 33)])))
                        (.branch 49
                          (.leaf [(0, 10), (16, 28), (2, 12), (19, 50), (20, 51), (6, 33)])
                          (.branch 6
                            (.leaf [(0, 10), (4, 30), (15, 36), (16, 28), (2, 12), (19, 50)])
                            (.leaf [(0, 10), (15, 36), (16, 28), (2, 12), (18, 30), (4, 33), (19, 50), (20, 51)]))))
                      (.branch 15
                        (.branch 39
                          (.branch 4
                            (.leaf [(2, 28), (6, 18), (19, 50)])
                            (.leaf [(2, 28), (19, 50), (29, 6), (18, 30), (33, 48)]))
                          (.branch 6
                            (.branch 2
                              (.leaf [(0, 10), (4, 30), (19, 50)])
                              (.leaf [(0, 10), (4, 30), (12, 19), (14, 50), (16, 28)]))
                            (.branch 28
                              (.leaf [(0, 10), (12, 19), (18, 30), (4, 33), (20, 51)])
                              (.branch 4
                                (.branch 2
                                  (.leaf [(0, 10), (19, 50), (20, 51)])
                                  (.leaf [(0, 10), (12, 19), (14, 50), (20, 51)]))
                                (.branch 2
                                  (.leaf [(0, 10), (18, 30), (19, 50), (20, 51), (33, 48)])
                                  (.leaf [(0, 10), (12, 19), (14, 50), (18, 30), (20, 51), (33, 48)]))))))
                        (.branch 28
                          (.branch 10
                            (.leaf [(14, 36), (19, 12), (20, 51), (6, 18), (30, 4), (34, 49)])
                            (.branch 51
                              (.leaf [(14, 36), (18, 49), (4, 33), (38, 12), (19, 42)])
                              (.branch 4
                                (.leaf [(6, 18), (38, 12), (19, 42), (39, 14), (36, 48)])
                                (.leaf [(30, 18), (6, 33), (34, 49), (38, 12), (19, 42), (39, 14), (36, 48)]))))
                          (.branch 33
                            (.branch 12
                              (.leaf [(16, 42), (20, 51), (29, 36), (14, 50), (30, 18)])
                              (.leaf [(20, 51), (29, 36), (30, 18), (34, 49), (38, 50), (19, 42), (2, 14), (16, 39)]))
                            (.branch 39
                              (.branch 4
                                (.leaf [(2, 42), (6, 18), (36, 48), (38, 50), (19, 40)])
                                (.leaf [(2, 42), (30, 18), (6, 29), (34, 49), (36, 48), (38, 50), (19, 40)]))
                              (.branch 19
                                (.branch 4
                                  (.leaf [(0, 10), (2, 14), (18, 6), (20, 51), (36, 48)])
                                  (.leaf [(0, 10), (2, 14), (20, 51), (30, 18), (6, 29), (34, 49), (36, 48)]))
                                (.branch 2
                                  (.branch 4
                                    (.leaf [(0, 10), (18, 6), (20, 51), (36, 48), (38, 50)])
                                    (.leaf [(0, 10), (20, 51), (30, 18), (6, 29), (34, 49), (36, 48), (38, 50)]))
                                  (.branch 4
                                    (.leaf [(0, 10), (12, 38), (16, 42), (18, 6), (20, 51), (48, 36), (14, 50)])
                                    (.leaf [(0, 10), (12, 38), (16, 42), (20, 51), (30, 18), (6, 29), (34, 49), (48, 36), (14, 50)]))))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootTSSSS : treeOK treeRootTSSSS ([0, 2, 3, 4, 6, 7, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 45, 48, 49, 50, 51]) 11 = true := by rfl

private def treeRootTSSS : Tree := .branch 5 treeRootTSSST treeRootTSSSS
private theorem checkedRootTSSS : treeOK treeRootTSSS ([0, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 45, 48, 49, 50, 51]) 11 = true := by
  exact joinChecks 5 treeRootTSSST treeRootTSSSS ([0, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 45, 48, 49, 50, 51]) 11
    (by rfl) checkedRootTSSST checkedRootTSSSS

private def treeRootTSS : Tree := .branch 47 treeRootTSST treeRootTSSS
private theorem checkedRootTSS : treeOK treeRootTSS ([0, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 45, 47, 48, 49, 50, 51]) 11 = true := by
  exact joinChecks 47 treeRootTSST treeRootTSSS ([0, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 45, 47, 48, 49, 50, 51]) 11
    (by rfl) checkedRootTSST checkedRootTSSS

private def treeRootTS : Tree := .branch 43 treeRootTST treeRootTSS
private theorem checkedRootTS : treeOK treeRootTS ([0, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 47, 48, 49, 50, 51]) 11 = true := by
  exact joinChecks 43 treeRootTST treeRootTSS ([0, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 47, 48, 49, 50, 51]) 11
    (by rfl) checkedRootTST checkedRootTSS

private def treeRootT : Tree := .branch 11 treeRootTT treeRootTS
private theorem checkedRootT : treeOK treeRootT ([0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 47, 48, 49, 50, 51]) 11 = true := by
  exact joinChecks 11 treeRootTT treeRootTS ([0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 47, 48, 49, 50, 51]) 11
    (by rfl) checkedRootTT checkedRootTS

set_option maxRecDepth 32768 in
private def treeRootSTTTT : Tree :=
  (.branch 13
    (.leaf [(4, 35), (17, 46)])
    (.leaf [(4, 35), (7, 36), (37, 20), (39, 46), (17, 40)]))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSTTTT : treeOK treeRootSTTTT ([4, 7, 13, 17, 20, 21, 35, 36, 37, 39, 40, 46, 50]) 8 = true := by rfl

set_option maxRecDepth 32768 in
private def treeRootSTTTS : Tree :=
  (.branch 13
    (.leaf [(4, 35), (7, 32), (10, 37), (15, 46), (17, 48)])
    (.branch 32
      (.branch 48
        (.leaf [(10, 37), (15, 46)])
        (.leaf [(4, 35), (10, 37), (17, 46), (15, 36)]))
      (.branch 46
        (.leaf [(4, 35), (10, 37), (34, 7), (36, 48)])
        (.branch 36
          (.leaf [(4, 35), (17, 40), (20, 37), (10, 39)])
          (.leaf [(4, 35), (7, 34), (15, 40), (17, 48), (20, 37), (10, 39)])))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSTTTS : treeOK treeRootSTTTS ([4, 7, 10, 13, 15, 17, 20, 21, 32, 34, 35, 36, 37, 39, 40, 46, 48, 50]) 9 = true := by rfl

private def treeRootSTTT : Tree := .branch 3 treeRootSTTTT treeRootSTTTS
private theorem checkedRootSTTT : treeOK treeRootSTTT ([3, 4, 7, 10, 13, 15, 17, 20, 21, 32, 34, 35, 36, 37, 39, 40, 46, 48, 50]) 9 = true := by
  exact joinChecks 3 treeRootSTTTT treeRootSTTTS ([3, 4, 7, 10, 13, 15, 17, 20, 21, 32, 34, 35, 36, 37, 39, 40, 46, 48, 50]) 9
    (by rfl) checkedRootSTTTT checkedRootSTTTS

set_option maxRecDepth 32768 in
private def treeRootSTTST : Tree :=
  (.branch 13
    (.leaf [(16, 37), (46, 17), (5, 50), (29, 4), (35, 0), (7, 33), (21, 51)])
    (.branch 17
      (.leaf [(36, 7), (0, 35), (4, 33), (21, 51), (20, 37), (16, 39)])
      (.branch 7
        (.branch 20
          (.leaf [(5, 50), (16, 39), (29, 4)])
          (.leaf [(5, 50), (21, 51), (29, 4), (37, 16), (39, 46)]))
        (.branch 4
          (.branch 20
            (.leaf [(16, 39), (36, 5), (38, 50)])
            (.leaf [(21, 51), (36, 5), (37, 16), (38, 50), (39, 46)]))
          (.branch 20
            (.leaf [(0, 35), (16, 39), (21, 33), (29, 36), (5, 50)])
            (.leaf [(0, 35), (29, 36), (5, 50), (37, 16), (40, 33), (21, 51), (39, 46)]))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSTTST : treeOK treeRootSTTST ([0, 4, 5, 7, 13, 16, 17, 20, 21, 29, 33, 35, 36, 37, 38, 39, 40, 46, 50, 51]) 9 = true := by rfl

set_option maxRecDepth 32768 in
private def treeRootSTTSS : Tree :=
  (.branch 5
    (.branch 33
      (.leaf [(0, 35), (19, 46), (15, 38), (13, 20), (37, 16), (39, 51)])
      (.branch 13
        (.leaf [(7, 0), (15, 46), (16, 37), (21, 51), (29, 4), (35, 48)])
        (.branch 46
          (.leaf [(16, 37), (21, 51), (29, 4), (38, 7), (0, 35)])
          (.leaf [(19, 40), (15, 38), (7, 0), (21, 51), (20, 37), (16, 39), (29, 4), (35, 48)]))))
    (.branch 7
      (.branch 39
        (.leaf [(15, 40), (19, 50), (20, 37), (4, 29), (17, 48)])
        (.branch 17
          (.leaf [(4, 35), (10, 37), (13, 20), (19, 50), (21, 51)])
          (.branch 20
            (.leaf [(15, 40), (19, 50), (29, 4), (35, 48)])
            (.leaf [(10, 37), (13, 40), (15, 46), (19, 50), (21, 51), (29, 4), (35, 48)]))))
      (.branch 13
        (.branch 33
          (.leaf [(0, 35), (15, 46), (16, 37), (17, 29), (19, 50)])
          (.branch 17
            (.leaf [(4, 35), (0, 10), (16, 37), (19, 50), (21, 51)])
            (.leaf [(15, 46), (16, 37), (10, 0), (19, 50), (21, 51), (29, 4), (35, 48)])))
        (.branch 17
          (.branch 10
            (.leaf [(4, 35), (15, 36), (19, 50), (21, 51), (20, 32)])
            (.branch 20
              (.leaf [(0, 35), (4, 33), (15, 36), (16, 39), (19, 50)])
              (.leaf [(0, 35), (4, 33), (15, 36), (19, 50), (21, 51), (32, 39), (16, 37)])))
          (.branch 33
            (.branch 20
              (.leaf [(0, 35), (16, 39), (19, 50), (29, 36)])
              (.branch 39
                (.leaf [(0, 35), (19, 50), (29, 36)])
                (.branch 15
                  (.leaf [(0, 35), (16, 37), (19, 50)])
                  (.leaf [(0, 35), (16, 37), (29, 36), (38, 50), (19, 46)]))))
            (.branch 39
              (.branch 15
                (.leaf [(0, 35), (4, 29), (19, 50), (20, 37)])
                (.leaf [(0, 35), (4, 29), (20, 37), (36, 48), (38, 50), (19, 40)]))
              (.branch 15
                (.leaf [(16, 37), (10, 0), (19, 50), (21, 51), (20, 32), (29, 4), (35, 48)])
                (.branch 20
                  (.branch 35
                    (.leaf [(29, 36), (38, 50), (19, 40)])
                    (.leaf [(0, 10), (4, 29), (36, 48), (38, 50), (19, 40)]))
                  (.branch 19
                    (.branch 35
                      (.leaf [(10, 37), (21, 51), (29, 36)])
                      (.leaf [(0, 10), (4, 29), (16, 37), (21, 51), (36, 48)]))
                    (.branch 35
                      (.leaf [(10, 37), (21, 51), (29, 36), (32, 40), (38, 50)])
                      (.leaf [(0, 10), (4, 29), (16, 37), (21, 51), (32, 40), (36, 48), (38, 50)])))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSTTSS : treeOK treeRootSTTSS ([0, 4, 5, 7, 10, 13, 15, 16, 17, 19, 20, 21, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 46, 48, 50, 51]) 10 = true := by rfl

private def treeRootSTTS : Tree := .branch 3 treeRootSTTST treeRootSTTSS
private theorem checkedRootSTTS : treeOK treeRootSTTS ([0, 3, 4, 5, 7, 10, 13, 15, 16, 17, 19, 20, 21, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 46, 48, 50, 51]) 10 = true := by
  exact joinChecks 3 treeRootSTTST treeRootSTTSS ([0, 3, 4, 5, 7, 10, 13, 15, 16, 17, 19, 20, 21, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 46, 48, 50, 51]) 10
    (by rfl) checkedRootSTTST checkedRootSTTSS

private def treeRootSTT : Tree := .branch 26 treeRootSTTT treeRootSTTS
private theorem checkedRootSTT : treeOK treeRootSTT ([0, 3, 4, 5, 7, 10, 13, 15, 16, 17, 19, 20, 21, 26, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 46, 48, 50, 51]) 10 = true := by
  exact joinChecks 26 treeRootSTTT treeRootSTTS ([0, 3, 4, 5, 7, 10, 13, 15, 16, 17, 19, 20, 21, 26, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 46, 48, 50, 51]) 10
    (by rfl) checkedRootSTTT checkedRootSTTS

set_option maxRecDepth 32768 in
private def treeRootSTSTT : Tree :=
  (.branch 3
    (.branch 4
      (.leaf [(7, 36), (17, 40)])
      (.leaf [(6, 35), (7, 36), (11, 40), (17, 44)]))
    (.branch 4
      (.branch 36
        (.leaf [(10, 39), (17, 40)])
        (.leaf [(7, 34), (10, 39), (15, 40), (17, 48)]))
      (.branch 36
        (.leaf [(6, 35), (10, 39), (34, 44), (17, 40)])
        (.branch 17
          (.leaf [(6, 35), (10, 39), (11, 34), (7, 30)])
          (.branch 34
            (.leaf [(6, 35), (10, 39), (15, 40)])
            (.leaf [(6, 35), (7, 30), (10, 39), (11, 40), (15, 44)]))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSTSTT : treeOK treeRootSTSTT ([3, 4, 6, 7, 10, 11, 15, 17, 21, 30, 34, 35, 36, 39, 40, 44, 48, 50]) 9 = true := by rfl

set_option maxRecDepth 32768 in
private def treeRootSTSTS : Tree :=
  (.branch 4
    (.branch 3
      (.leaf [(0, 7), (16, 39), (36, 5), (40, 17), (38, 50)])
      (.branch 5
        (.leaf [(0, 7), (16, 39), (19, 40), (15, 38)])
        (.branch 7
          (.leaf [(10, 39), (15, 40), (17, 48), (19, 50)])
          (.branch 15
            (.leaf [(0, 10), (16, 39), (17, 48), (19, 50)])
            (.branch 17
              (.leaf [(0, 10), (16, 39), (19, 50)])
              (.leaf [(0, 10), (16, 39), (36, 48), (38, 50), (19, 40)]))))))
    (.branch 3
      (.branch 17
        (.leaf [(11, 36), (16, 39), (49, 21), (0, 7), (33, 6)])
        (.branch 7
          (.leaf [(5, 50), (11, 40), (16, 39), (21, 49), (29, 6)])
          (.branch 6
            (.leaf [(16, 39), (21, 49), (40, 11), (36, 5), (38, 50)])
            (.leaf [(0, 35), (16, 39), (29, 36), (5, 50), (38, 11), (40, 33), (21, 49)]))))
      (.branch 5
        (.branch 33
          (.leaf [(0, 35), (11, 38), (16, 39), (19, 44)])
          (.leaf [(16, 39), (21, 49), (29, 6), (48, 35), (0, 7), (11, 38), (15, 40), (19, 44)]))
        (.branch 7
          (.branch 17
            (.leaf [(6, 35), (10, 39), (15, 49), (19, 50)])
            (.leaf [(10, 39), (11, 40), (21, 49), (15, 44), (19, 50), (29, 6), (35, 48)]))
          (.branch 15
            (.branch 33
              (.leaf [(0, 35), (11, 34), (16, 39), (17, 29)])
              (.branch 35
                (.leaf [(10, 39), (11, 34), (17, 29), (19, 50)])
                (.leaf [(0, 10), (6, 29), (11, 34), (16, 39), (17, 48), (19, 50)])))
            (.branch 17
              (.leaf [(16, 39), (19, 50), (36, 11), (34, 49), (21, 33), (6, 35), (0, 10)])
              (.branch 33
                (.leaf [(0, 35), (16, 39), (29, 36), (49, 34), (11, 38), (44, 19)])
                (.branch 11
                  (.leaf [(16, 39), (10, 0), (21, 49), (29, 6), (35, 48), (44, 19)])
                  (.branch 19
                    (.branch 35
                      (.leaf [(10, 39), (21, 49), (29, 36)])
                      (.leaf [(0, 10), (6, 29), (16, 39), (21, 49), (36, 48)]))
                    (.branch 35
                      (.leaf [(10, 39), (21, 49), (29, 36), (34, 44), (38, 50)])
                      (.leaf [(0, 10), (6, 29), (16, 39), (21, 49), (34, 44), (36, 48), (38, 50)])))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSTSTS : treeOK treeRootSTSTS ([0, 3, 4, 5, 6, 7, 10, 11, 15, 16, 17, 19, 21, 29, 30, 33, 34, 35, 36, 38, 39, 40, 44, 48, 49, 50]) 10 = true := by rfl

private def treeRootSTST : Tree := .branch 26 treeRootSTSTT treeRootSTSTS
private theorem checkedRootSTST : treeOK treeRootSTST ([0, 3, 4, 5, 6, 7, 10, 11, 15, 16, 17, 19, 21, 26, 29, 30, 33, 34, 35, 36, 38, 39, 40, 44, 48, 49, 50]) 10 = true := by
  exact joinChecks 26 treeRootSTSTT treeRootSTSTS ([0, 3, 4, 5, 6, 7, 10, 11, 15, 16, 17, 19, 21, 26, 29, 30, 33, 34, 35, 36, 38, 39, 40, 44, 48, 49, 50]) 10
    (by rfl) checkedRootSTSTT checkedRootSTSTS

set_option maxRecDepth 32768 in
private def treeRootSTSST : Tree :=
  (.branch 5
    (.branch 15
      (.leaf [(0, 35), (13, 39), (16, 37), (11, 51)])
      (.branch 11
        (.leaf [(0, 35), (3, 19), (13, 39), (16, 41), (29, 47)])
        (.leaf [(0, 35), (3, 19), (29, 47), (38, 13), (41, 16), (46, 39), (49, 37), (44, 51)])))
    (.branch 15
      (.branch 39
        (.leaf [(17, 29), (30, 37), (11, 34), (35, 0), (45, 19)])
        (.branch 45
          (.leaf [(47, 50), (13, 34), (11, 37), (30, 51)])
          (.branch 11
            (.leaf [(0, 35), (13, 30), (17, 29), (19, 50)])
            (.leaf [(0, 35), (16, 37), (17, 29), (19, 50), (34, 13), (30, 51)]))))
      (.branch 11
        (.branch 19
          (.leaf [(0, 35), (17, 29), (30, 13), (32, 39), (16, 41)])
          (.branch 16
            (.leaf [(0, 35), (13, 30), (3, 32), (44, 17), (29, 47)])
            (.branch 29
              (.branch 3
                (.leaf [(0, 35), (13, 39)])
                (.leaf [(0, 35), (30, 13), (32, 39)]))
              (.branch 0
                (.leaf [(17, 44), (47, 50), (3, 30), (13, 39)])
                (.branch 3
                  (.leaf [(13, 39), (17, 44), (47, 50)])
                  (.leaf [(17, 44), (30, 13), (32, 39), (47, 50)]))))))
        (.branch 13
          (.branch 19
            (.leaf [(0, 35), (17, 29), (41, 16), (37, 49)])
            (.leaf [(3, 32), (35, 0), (41, 16), (45, 29), (46, 17), (47, 50), (49, 37), (44, 51)]))
          (.branch 19
            (.branch 16
              (.leaf [(0, 35), (30, 51), (34, 49), (36, 29), (17, 38)])
              (.leaf [(0, 35), (32, 39), (36, 29), (17, 38), (41, 34), (49, 37), (30, 51)]))
            (.branch 16
              (.leaf [(0, 35), (32, 3), (36, 29), (47, 50), (38, 17), (46, 30), (49, 34), (44, 51)])
              (.branch 17
                (.branch 3
                  (.leaf [(35, 0), (37, 49), (39, 51), (47, 50)])
                  (.leaf [(32, 39), (35, 0), (41, 34), (47, 50), (49, 37), (30, 51)]))
                (.branch 30
                  (.leaf [(32, 39), (35, 0), (36, 29), (41, 34), (45, 38), (47, 50)])
                  (.leaf [(35, 0), (36, 29), (41, 34), (3, 32), (45, 38), (46, 39), (47, 50), (49, 37), (44, 51)])))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSTSST : treeOK treeRootSTSST ([0, 3, 5, 11, 13, 15, 16, 17, 19, 29, 30, 32, 34, 35, 36, 37, 38, 39, 41, 44, 45, 46, 47, 49, 50, 51]) 10 = true := by rfl

set_option maxRecDepth 32768 in
private def treeRootSTSSS : Tree :=
  (.branch 5
    (.branch 15
      (.branch 6
        (.leaf [(4, 11), (39, 16), (43, 0), (7, 47)])
        (.branch 0
          (.leaf [(13, 39), (16, 37), (21, 51), (11, 4), (29, 47)])
          (.leaf [(7, 47), (13, 39), (21, 51), (29, 4), (11, 37), (16, 43), (35, 48)])))
      (.branch 4
        (.branch 39
          (.leaf [(6, 37), (38, 7), (0, 43), (3, 19), (40, 47)])
          (.branch 6
            (.branch 3
              (.leaf [(0, 7), (40, 47)])
              (.leaf [(16, 43), (0, 7), (19, 40), (47, 48)]))
            (.branch 3
              (.leaf [(0, 7), (16, 37), (21, 51), (38, 13), (40, 47)])
              (.leaf [(21, 51), (37, 16), (43, 0), (46, 19), (48, 47), (7, 38), (13, 40)]))))
        (.branch 6
          (.branch 3
            (.leaf [(0, 7), (8, 39), (16, 41), (21, 49), (38, 11), (40, 47)])
            (.leaf [(8, 39), (21, 49), (41, 16), (43, 0), (44, 19), (48, 47), (7, 38), (11, 40)]))
          (.branch 11
            (.branch 0
              (.leaf [(13, 39), (8, 29), (16, 41), (21, 49), (44, 19), (3, 48)])
              (.leaf [(7, 47), (13, 39), (21, 49), (29, 8), (35, 48), (41, 16), (43, 3), (19, 44)]))
            (.branch 39
              (.branch 47
                (.leaf [(21, 49), (35, 0), (37, 44), (19, 3)])
                (.branch 0
                  (.leaf [(21, 49), (37, 44), (40, 19), (3, 48)])
                  (.leaf [(7, 38), (21, 49), (35, 48), (37, 44), (40, 19), (3, 43)])))
              (.branch 19
                (.leaf [(13, 38), (41, 16), (37, 49), (21, 51), (43, 0), (7, 47), (29, 8), (35, 48)])
                (.branch 47
                  (.branch 16
                    (.leaf [(0, 35), (13, 38), (44, 51), (21, 49)])
                    (.branch 0
                      (.branch 21
                        (.leaf [(13, 38), (37, 44)])
                        (.leaf [(13, 38), (49, 37), (44, 51)]))
                      (.leaf [(3, 43), (8, 35), (13, 38), (21, 49), (37, 44)])))
                  (.branch 0
                    (.branch 37
                      (.leaf [(3, 48), (8, 29), (21, 51), (38, 13)])
                      (.leaf [(3, 48), (8, 29), (16, 41), (38, 13), (44, 51), (21, 49)]))
                    (.branch 16
                      (.leaf [(3, 48), (7, 38), (13, 40), (29, 8), (44, 51), (21, 49)])
                      (.branch 3
                        (.branch 8
                          (.leaf [(7, 38), (13, 40), (21, 49), (37, 44)])
                          (.branch 13
                            (.branch 21
                              (.leaf [(37, 44)])
                              (.leaf [(49, 37), (44, 51)]))
                            (.branch 21
                              (.leaf [(7, 38), (37, 44)])
                              (.leaf [(7, 38), (49, 37), (44, 51)]))))
                        (.branch 8
                          (.branch 13
                            (.branch 21
                              (.leaf [(37, 44)])
                              (.leaf [(49, 37), (44, 51)]))
                            (.branch 21
                              (.leaf [(7, 38), (37, 44)])
                              (.leaf [(7, 38), (49, 37), (44, 51)])))
                          (.branch 13
                            (.branch 21
                              (.leaf [(35, 48), (37, 44)])
                              (.leaf [(35, 48), (49, 37), (44, 51)]))
                            (.branch 21
                              (.leaf [(7, 38), (35, 48), (37, 44)])
                              (.leaf [(7, 38), (35, 48), (49, 37), (44, 51)]))))))))))))))
    (.branch 15
      (.branch 0
        (.branch 6
          (.leaf [(16, 39), (17, 48), (19, 50), (30, 4), (11, 34)])
          (.branch 11
            (.leaf [(16, 39), (13, 30), (19, 50), (17, 29), (47, 48)])
            (.leaf [(19, 50), (21, 51), (32, 39), (16, 37), (34, 13), (30, 4), (17, 29), (47, 48)])))
        (.branch 6
          (.branch 16
            (.leaf [(10, 47), (17, 48), (19, 50), (4, 11), (30, 7)])
            (.branch 47
              (.leaf [(17, 43), (21, 45), (19, 26), (30, 4)])
              (.leaf [(10, 39), (21, 45), (26, 19), (48, 17), (43, 50), (4, 11), (30, 7)])))
          (.branch 16
            (.branch 47
              (.leaf [(21, 51), (35, 4), (11, 34), (13, 30)])
              (.branch 4
                (.leaf [(13, 34), (7, 32), (17, 48), (19, 50)])
                (.leaf [(19, 50), (21, 51), (11, 34), (13, 30), (7, 32), (29, 17), (35, 48)])))
            (.branch 29
              (.branch 30
                (.leaf [(10, 39), (11, 34), (19, 50), (35, 48)])
                (.leaf [(19, 50), (21, 51), (35, 48), (7, 32), (10, 37), (11, 34), (13, 39)]))
              (.branch 30
                (.leaf [(11, 34), (21, 45), (26, 19), (32, 39), (10, 47), (35, 48), (17, 43)])
                (.branch 11
                  (.leaf [(13, 39), (10, 47), (7, 32), (21, 45), (26, 19), (35, 48), (17, 43)])
                  (.branch 39
                    (.leaf [(4, 35), (21, 45), (26, 19), (34, 7), (17, 43), (48, 47)])
                    (.leaf [(4, 35), (13, 34), (32, 7), (37, 10), (17, 43), (48, 47), (50, 19), (26, 51), (21, 45)]))))))))
      (.branch 11
        (.branch 0
          (.branch 3
            (.leaf [(21, 49), (41, 16), (44, 17), (50, 47), (6, 13), (29, 8)])
            (.branch 29
              (.leaf [(21, 49), (30, 13), (32, 39), (16, 41), (44, 19)])
              (.leaf [(8, 39), (16, 41), (21, 49), (30, 13), (6, 32), (17, 44), (19, 50), (47, 48)])))
          (.branch 3
            (.branch 29
              (.leaf [(13, 39), (16, 41), (21, 49)])
              (.branch 16
                (.leaf [(7, 47), (8, 35), (6, 13), (17, 44)])
                (.branch 6
                  (.leaf [(7, 47), (8, 39), (17, 44), (26, 49), (21, 45)])
                  (.leaf [(7, 47), (13, 39), (8, 35), (17, 44), (26, 49), (21, 45)]))))
            (.branch 29
              (.branch 39
                (.leaf [(7, 30), (21, 49), (35, 48), (43, 50)])
                (.leaf [(10, 41), (13, 30), (7, 32), (16, 43), (21, 49), (35, 48), (44, 19)]))
              (.branch 16
                (.branch 47
                  (.leaf [(8, 35), (17, 44), (21, 49), (30, 13)])
                  (.branch 6
                    (.leaf [(7, 30), (21, 49), (48, 17), (44, 19)])
                    (.leaf [(8, 35), (13, 30), (7, 32), (21, 49), (48, 17), (44, 19)])))
                (.branch 19
                  (.leaf [(21, 49), (41, 10), (43, 17), (8, 35), (48, 47), (6, 13), (30, 7), (32, 39)])
                  (.branch 39
                    (.leaf [(6, 35), (26, 49), (21, 45), (30, 7), (44, 17), (43, 50), (47, 48)])
                    (.branch 47
                      (.leaf [(8, 35), (26, 49), (21, 45), (30, 13), (6, 32), (43, 17)])
                      (.branch 6
                        (.leaf [(7, 30), (10, 41), (26, 49), (21, 45), (44, 17), (43, 50)])
                        (.leaf [(8, 35), (10, 41), (13, 30), (7, 32), (26, 49), (21, 45), (44, 17), (43, 50)])))))))))
        (.branch 29
          (.branch 3
            (.branch 39
              (.leaf [(21, 49), (35, 0), (7, 38), (37, 44)])
              (.branch 37
                (.leaf [(21, 51), (35, 0), (7, 38), (13, 40)])
                (.leaf [(16, 41), (35, 0), (7, 38), (13, 40), (44, 51), (21, 49)])))
            (.branch 39
              (.leaf [(21, 49), (40, 19), (41, 34), (44, 37), (30, 7), (38, 50), (43, 0), (35, 48)])
              (.branch 7
                (.leaf [(13, 40), (35, 48), (46, 19), (50, 43), (10, 41), (16, 37), (44, 51), (21, 49)])
                (.branch 37
                  (.leaf [(21, 51), (32, 40), (41, 34), (13, 38), (46, 19), (48, 35), (0, 43)])
                  (.branch 13
                    (.leaf [(46, 19), (44, 51), (21, 49), (48, 35), (50, 43), (0, 10), (16, 41)])
                    (.branch 19
                      (.leaf [(30, 51), (21, 49), (34, 41), (10, 0), (16, 43), (35, 48)])
                      (.leaf [(32, 40), (38, 50), (46, 30), (48, 35), (0, 10), (43, 16), (41, 34), (44, 51), (21, 49)])))))))
          (.branch 3
            (.branch 38
              (.branch 4
                (.leaf [(8, 39), (16, 37), (21, 51), (6, 46), (40, 47)])
                (.branch 6
                  (.leaf [(8, 39), (16, 41), (21, 49), (40, 47)])
                  (.branch 39
                    (.leaf [(0, 35), (21, 49), (37, 44)])
                    (.branch 37
                      (.leaf [(0, 35), (21, 51), (40, 47)])
                      (.leaf [(0, 35), (16, 41), (40, 47), (44, 51), (21, 49)])))))
              (.branch 6
                (.branch 16
                  (.leaf [(0, 7), (21, 49), (4, 44), (17, 40), (47, 50)])
                  (.branch 0
                    (.leaf [(8, 39), (21, 49), (41, 4), (44, 17), (40, 47)])
                    (.leaf [(8, 39), (26, 49), (21, 45), (36, 7), (41, 4), (44, 17), (40, 47)])))
                (.branch 16
                  (.branch 4
                    (.leaf [(0, 7), (21, 51), (36, 13), (46, 17), (40, 47)])
                    (.leaf [(8, 35), (0, 7), (36, 13), (46, 17), (40, 47), (44, 51), (21, 49)]))
                  (.branch 0
                    (.branch 39
                      (.leaf [(21, 49), (37, 44), (4, 41), (17, 40)])
                      (.branch 44
                        (.leaf [(21, 49), (36, 13), (40, 47)])
                        (.leaf [(36, 13), (37, 49), (4, 41), (21, 51), (46, 17), (40, 47)])))
                    (.branch 4
                      (.leaf [(8, 39), (26, 51), (21, 45), (46, 17), (50, 47), (7, 36), (13, 40)])
                      (.branch 39
                        (.leaf [(26, 49), (21, 45), (36, 7), (37, 44), (17, 40), (47, 50)])
                        (.branch 17
                          (.leaf [(8, 35), (13, 36), (7, 47), (37, 49), (26, 51), (21, 45)])
                          (.branch 21
                            (.leaf [(8, 35), (37, 44), (50, 47), (7, 36), (13, 40)])
                            (.branch 47
                              (.leaf [(8, 35), (13, 36), (26, 49), (37, 44)])
                              (.branch 13
                                (.branch 26
                                  (.leaf [(8, 35), (37, 44)])
                                  (.leaf [(8, 35), (49, 37), (44, 51)]))
                                (.branch 26
                                  (.leaf [(7, 36), (8, 35), (37, 44)])
                                  (.leaf [(7, 36), (8, 35), (49, 37), (44, 51)]))))))))))))
            (.branch 7
              (.branch 16
                (.branch 6
                  (.leaf [(21, 49), (4, 44), (48, 17), (40, 19)])
                  (.branch 17
                    (.leaf [(8, 35), (4, 49), (19, 50)])
                    (.branch 19
                      (.leaf [(8, 35), (4, 49)])
                      (.branch 4
                        (.leaf [(13, 40), (21, 51)])
                        (.leaf [(8, 35), (13, 40), (44, 51), (21, 49)])))))
                (.branch 19
                  (.leaf [(43, 17), (48, 35), (8, 39), (13, 6), (51, 21), (4, 41), (10, 37)])
                  (.branch 6
                    (.leaf [(8, 39), (10, 41), (26, 49), (4, 44), (21, 45), (40, 17), (43, 50)])
                    (.branch 17
                      (.leaf [(13, 39), (8, 35), (45, 21), (51, 26), (4, 41), (10, 37)])
                      (.branch 39
                        (.leaf [(26, 49), (21, 45), (37, 44), (41, 4), (35, 48)])
                        (.branch 4
                          (.leaf [(10, 37), (13, 40), (26, 51), (21, 45), (43, 50)])
                          (.branch 21
                            (.leaf [(8, 35), (13, 40), (41, 10), (37, 44), (43, 50)])
                            (.branch 37
                              (.leaf [(8, 35), (13, 40), (26, 51), (43, 50)])
                              (.leaf [(8, 35), (10, 41), (13, 40), (43, 50), (44, 51), (26, 49)])))))))))
              (.branch 13
                (.branch 0
                  (.branch 44
                    (.leaf [(16, 41), (21, 49), (48, 47)])
                    (.branch 49
                      (.leaf [(16, 41), (17, 46), (19, 50), (47, 48)])
                      (.leaf [(4, 41), (16, 37), (21, 51), (17, 46), (19, 50), (47, 48)])))
                  (.branch 16
                    (.branch 44
                      (.leaf [(8, 35), (10, 47), (21, 49)])
                      (.leaf [(8, 35), (4, 49), (10, 47), (21, 51), (48, 17), (46, 19)]))
                    (.branch 19
                      (.leaf [(8, 35), (43, 17), (48, 47), (51, 21), (4, 41), (10, 37)])
                      (.branch 4
                        (.leaf [(26, 51), (21, 45), (37, 10), (46, 17), (43, 50), (47, 48)])
                        (.branch 17
                          (.leaf [(8, 35), (41, 10), (37, 49), (26, 51), (21, 45)])
                          (.branch 10
                            (.leaf [(8, 35), (43, 50), (44, 51), (26, 49), (21, 45)])
                            (.branch 21
                              (.leaf [(8, 35), (37, 44), (43, 50), (47, 48)])
                              (.branch 26
                                (.leaf [(8, 35), (37, 44), (43, 50), (47, 48)])
                                (.leaf [(8, 35), (43, 50), (47, 48), (49, 37), (44, 51)])))))))))
                (.branch 16
                  (.branch 17
                    (.branch 35
                      (.leaf [(10, 47), (19, 50), (30, 51), (21, 49)])
                      (.branch 49
                        (.leaf [(0, 10), (19, 50), (30, 51), (6, 32)])
                        (.leaf [(0, 10), (4, 30), (8, 34), (19, 50), (21, 51), (6, 32)])))
                    (.branch 35
                      (.leaf [(10, 47), (32, 40), (38, 50), (19, 46), (30, 51), (21, 49), (34, 44)])
                      (.branch 19
                        (.branch 49
                          (.leaf [(0, 10), (30, 51), (6, 32), (36, 48)])
                          (.leaf [(0, 10), (4, 30), (8, 34), (21, 51), (6, 32), (36, 48)]))
                        (.branch 47
                          (.branch 51
                            (.leaf [(4, 49), (8, 34)])
                            (.leaf [(8, 34), (21, 49), (32, 6), (44, 4), (30, 46)]))
                          (.leaf [(0, 10), (8, 34), (36, 48), (38, 50), (40, 32), (6, 46), (21, 49), (4, 30), (44, 51)])))))
                  (.branch 17
                    (.branch 10
                      (.leaf [(32, 6), (50, 19), (45, 21), (8, 34), (35, 4), (30, 51), (26, 49)])
                      (.branch 49
                        (.leaf [(30, 51), (47, 50), (19, 45), (0, 35), (6, 32), (8, 39)])
                        (.branch 51
                          (.leaf [(47, 50), (19, 45), (0, 35), (4, 41), (8, 34)])
                          (.branch 35
                            (.leaf [(21, 45), (26, 19), (30, 37), (32, 39), (34, 41)])
                            (.branch 19
                              (.branch 4
                                (.leaf [(34, 8), (37, 6), (32, 39)])
                                (.leaf [(30, 37), (6, 32), (39, 8), (34, 41)]))
                              (.leaf [(21, 45), (0, 26), (47, 50), (4, 30), (37, 6), (32, 39), (8, 34)]))))))
                    (.branch 19
                      (.branch 10
                        (.leaf [(32, 6), (43, 36), (48, 35), (8, 34), (4, 30), (49, 21)])
                        (.branch 35
                          (.leaf [(32, 39), (36, 43), (41, 34), (21, 49), (37, 30)])
                          (.branch 49
                            (.leaf [(0, 43), (8, 39), (30, 51), (6, 32), (36, 48)])
                            (.branch 51
                              (.leaf [(0, 43), (4, 41), (8, 34), (36, 48)])
                              (.branch 4
                                (.leaf [(0, 43), (34, 8), (36, 48), (37, 6), (32, 39)])
                                (.leaf [(0, 43), (30, 37), (6, 32), (36, 48), (39, 8), (34, 41)]))))))
                      (.branch 51
                        (.branch 0
                          (.leaf [(8, 34), (32, 40), (36, 48), (37, 49), (4, 41), (38, 50)])
                          (.branch 47
                            (.leaf [(36, 43), (37, 49), (38, 45), (4, 35), (8, 34)])
                            (.leaf [(32, 40), (45, 38), (50, 43), (36, 48), (8, 35), (4, 41), (10, 37), (34, 49)])))
                        (.branch 0
                          (.branch 4
                            (.leaf [(34, 8), (36, 48), (37, 6), (38, 50), (46, 39), (32, 40)])
                            (.leaf [(21, 49), (36, 48), (38, 50), (41, 34), (8, 39), (44, 37), (30, 46), (6, 32), (40, 47)]))
                          (.branch 4
                            (.branch 39
                              (.leaf [(6, 37), (21, 45), (26, 38), (40, 47), (48, 36)])
                              (.leaf [(8, 34), (21, 45), (26, 38), (46, 6), (32, 40), (37, 10), (36, 43), (48, 47)]))
                            (.branch 37
                              (.leaf [(21, 45), (26, 38), (41, 34), (46, 39), (8, 35), (32, 40), (36, 43), (48, 47)])
                              (.branch 34
                                (.leaf [(21, 45), (26, 38), (30, 46), (6, 35), (10, 39), (32, 40), (36, 43), (48, 47)])
                                (.branch 39
                                  (.branch 38
                                    (.leaf [(6, 35), (21, 49), (40, 47), (43, 36)])
                                    (.leaf [(6, 35), (26, 49), (21, 45), (40, 47), (48, 36), (43, 50)]))
                                  (.branch 47
                                    (.leaf [(8, 35), (30, 46), (6, 32), (36, 43), (21, 45), (38, 26)])
                                    (.branch 6
                                      (.branch 38
                                        (.leaf [(10, 41), (21, 49), (43, 36)])
                                        (.leaf [(10, 41), (26, 49), (21, 45), (48, 36), (43, 50)]))
                                      (.leaf [(8, 35), (10, 41), (30, 46), (32, 40), (48, 36), (43, 50), (21, 45), (38, 26)])))))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSTSSS : treeOK treeRootSTSSS ([0, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 19, 21, 26, 29, 30, 32, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 11 = true := by rfl

private def treeRootSTSS : Tree := .branch 33 treeRootSTSST treeRootSTSSS
private theorem checkedRootSTSS : treeOK treeRootSTSS ([0, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 19, 21, 26, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 11 = true := by
  exact joinChecks 33 treeRootSTSST treeRootSTSSS ([0, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 19, 21, 26, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 11
    (by rfl) checkedRootSTSST checkedRootSTSSS

private def treeRootSTS : Tree := .branch 20 treeRootSTST treeRootSTSS
private theorem checkedRootSTS : treeOK treeRootSTS ([0, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 19, 20, 21, 26, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 11 = true := by
  exact joinChecks 20 treeRootSTST treeRootSTSS ([0, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 19, 20, 21, 26, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 11
    (by rfl) checkedRootSTST checkedRootSTSS

private def treeRootST : Tree := .branch 18 treeRootSTT treeRootSTS
private theorem checkedRootST : treeOK treeRootST ([0, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 26, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 11 = true := by
  exact joinChecks 18 treeRootSTT treeRootSTS ([0, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 26, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 11
    (by rfl) checkedRootSTT checkedRootSTS

set_option maxRecDepth 32768 in
private def treeRootSSTTT : Tree :=
  (.branch 20
    (.leaf [(0, 23), (5, 36), (6, 18), (21, 42), (16, 39)])
    (.branch 39
      (.leaf [(5, 36), (21, 42), (22, 40), (37, 6)])
      (.leaf [(0, 23), (5, 36), (8, 18), (46, 6), (37, 16), (42, 21), (47, 40), (22, 51)])))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSSTTT : treeOK treeRootSSTTT ([0, 5, 6, 8, 16, 18, 20, 21, 22, 23, 36, 37, 39, 40, 42, 46, 47, 51]) 9 = true := by rfl

set_option maxRecDepth 32768 in
private def treeRootSSTTS : Tree :=
  (.branch 20
    (.branch 5
      (.leaf [(6, 18), (40, 22), (0, 7), (23, 39), (9, 16)])
      (.branch 7
        (.leaf [(6, 18), (17, 40), (26, 16), (9, 21), (12, 39)])
        (.leaf [(6, 18), (22, 40), (17, 42), (36, 9), (21, 12), (50, 23), (0, 26), (16, 39)])))
    (.branch 39
      (.branch 5
        (.leaf [(0, 7), (9, 21), (22, 40), (37, 6)])
        (.leaf [(26, 0), (37, 6), (50, 47), (18, 45), (9, 21), (36, 7), (22, 40), (17, 42)]))
      (.branch 5
        (.branch 6
          (.leaf [(23, 0), (9, 16), (21, 42), (7, 22)])
          (.branch 7
            (.leaf [(8, 18), (13, 40), (37, 16), (9, 21)])
            (.leaf [(0, 23), (8, 18), (37, 16), (9, 21), (42, 13), (47, 40), (22, 51)])))
        (.branch 6
          (.branch 7
            (.leaf [(12, 21), (9, 16), (17, 40), (23, 50)])
            (.branch 16
              (.leaf [(0, 23), (17, 40), (21, 12), (47, 50)])
              (.leaf [(26, 0), (23, 50), (36, 9), (12, 47), (17, 40), (22, 45), (21, 42)])))
          (.branch 7
            (.leaf [(8, 18), (13, 40), (17, 46), (23, 50), (9, 16), (26, 51), (37, 12), (21, 45)])
            (.branch 16
              (.leaf [(0, 23), (8, 18), (36, 13), (46, 17), (50, 47), (12, 21), (40, 22)])
              (.branch 21
                (.leaf [(8, 18), (22, 40), (13, 36), (17, 46), (26, 0), (23, 50)])
                (.branch 40
                  (.leaf [(8, 18), (9, 36), (12, 37), (45, 0), (23, 50), (26, 51)])
                  (.leaf [(8, 18), (9, 36), (13, 42), (17, 46), (37, 12), (47, 50), (23, 0), (26, 51), (22, 45)])))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSSTTS : treeOK treeRootSSTTS ([0, 5, 6, 7, 8, 9, 12, 13, 16, 17, 18, 20, 21, 22, 23, 26, 36, 37, 39, 40, 42, 45, 46, 47, 50, 51]) 10 = true := by rfl

private def treeRootSSTT : Tree := .branch 38 treeRootSSTTT treeRootSSTTS
private theorem checkedRootSSTT : treeOK treeRootSSTT ([0, 5, 6, 7, 8, 9, 12, 13, 16, 17, 18, 20, 21, 22, 23, 26, 36, 37, 38, 39, 40, 42, 45, 46, 47, 50, 51]) 10 = true := by
  exact joinChecks 38 treeRootSSTTT treeRootSSTTS ([0, 5, 6, 7, 8, 9, 12, 13, 16, 17, 18, 20, 21, 22, 23, 26, 36, 37, 38, 39, 40, 42, 45, 46, 47, 50, 51]) 10
    (by rfl) checkedRootSSTTT checkedRootSSTTS

set_option maxRecDepth 32768 in
private def treeRootSSTST : Tree :=
  (.branch 38
    (.branch 23
      (.leaf [(5, 36), (8, 20), (16, 42), (22, 40)])
      (.branch 16
        (.leaf [(0, 25), (5, 36), (8, 20), (21, 49), (22, 40)])
        (.leaf [(0, 25), (5, 36), (39, 8), (41, 20), (42, 21), (47, 40), (22, 49)])))
    (.branch 23
      (.branch 5
        (.leaf [(8, 20), (9, 16), (21, 42), (7, 22)])
        (.branch 7
          (.leaf [(8, 20), (12, 21), (9, 16), (17, 40)])
          (.leaf [(8, 20), (26, 16), (36, 9), (12, 47), (17, 40), (22, 45), (21, 42)])))
      (.branch 5
        (.branch 7
          (.leaf [(11, 40), (49, 21), (9, 16), (39, 8), (20, 41)])
          (.branch 16
            (.leaf [(0, 25), (8, 20), (11, 40), (21, 49)])
            (.leaf [(0, 25), (9, 21), (39, 8), (41, 20), (42, 11), (47, 40), (22, 49)])))
        (.branch 16
          (.leaf [(8, 20), (44, 17), (0, 25), (50, 47), (12, 21), (49, 22), (7, 36), (11, 40)])
          (.branch 7
            (.leaf [(9, 21), (11, 40), (17, 44), (25, 50), (26, 49), (45, 20), (8, 39), (12, 41)])
            (.branch 21
              (.leaf [(22, 40), (11, 36), (17, 44), (26, 0), (25, 50), (39, 8), (41, 20)])
              (.branch 20
                (.leaf [(9, 36), (12, 39), (44, 17), (42, 11), (40, 22), (49, 26), (0, 25)])
                (.branch 40
                  (.leaf [(8, 39), (9, 36), (12, 41), (45, 0), (25, 50), (26, 49)])
                  (.leaf [(8, 39), (9, 36), (11, 42), (17, 44), (41, 12), (47, 50), (25, 0), (26, 49), (22, 45)])))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSSTST : treeOK treeRootSSTST ([0, 5, 7, 8, 9, 11, 12, 16, 17, 20, 21, 22, 23, 25, 26, 36, 38, 39, 40, 41, 42, 44, 45, 47, 49, 50]) 10 = true := by rfl

set_option maxRecDepth 32768 in
private def treeRootSSTSS : Tree :=
  (.branch 38
    (.branch 20
      (.branch 23
        (.leaf [(5, 36), (16, 42), (18, 25), (21, 33)])
        (.branch 18
          (.leaf [(0, 35), (5, 36), (22, 40), (33, 21), (39, 16)])
          (.branch 21
            (.leaf [(5, 36), (16, 39), (22, 40), (25, 0)])
            (.leaf [(5, 36), (25, 0), (33, 40), (22, 49), (35, 42), (16, 39)]))))
      (.branch 18
        (.branch 39
          (.leaf [(0, 35), (5, 36), (22, 40), (33, 21)])
          (.branch 0
            (.leaf [(5, 36), (37, 16), (42, 21), (33, 40), (22, 51)])
            (.branch 21
              (.leaf [(5, 36), (16, 37), (22, 40), (23, 29)])
              (.leaf [(5, 36), (23, 29), (33, 40), (22, 51), (35, 42), (16, 37)]))))
        (.branch 23
          (.branch 21
            (.leaf [(5, 36), (8, 35), (16, 37), (22, 40), (25, 46)])
            (.leaf [(5, 36), (46, 25), (37, 16), (42, 35), (8, 33), (47, 40), (22, 51)]))
          (.branch 39
            (.branch 21
              (.leaf [(5, 36), (22, 40), (29, 47), (35, 0), (25, 37)])
              (.leaf [(5, 36), (29, 47), (33, 40), (22, 49), (42, 35), (0, 25), (37, 44)]))
            (.branch 21
              (.leaf [(5, 36), (22, 40), (27, 0), (35, 8), (29, 47), (41, 16), (44, 37), (25, 46)])
              (.branch 25
                (.branch 8
                  (.leaf [(5, 36), (41, 16), (47, 40), (22, 49)])
                  (.leaf [(5, 36), (29, 47), (33, 40), (22, 49), (35, 42), (16, 41)]))
                (.branch 8
                  (.branch 16
                    (.leaf [(0, 27), (5, 36), (44, 51), (47, 40)])
                    (.branch 22
                      (.leaf [(0, 27), (5, 36), (37, 44)])
                      (.leaf [(0, 27), (5, 36), (40, 47), (49, 37), (44, 51)])))
                  (.branch 16
                    (.leaf [(5, 36), (27, 0), (29, 47), (33, 40), (44, 51), (22, 49)])
                    (.branch 22
                      (.leaf [(5, 36), (27, 0), (29, 47), (35, 42), (37, 44)])
                      (.leaf [(5, 36), (27, 0), (29, 47), (33, 40), (35, 42), (49, 37), (44, 51)]))))))))))
    (.branch 20
      (.branch 23
        (.branch 5
          (.leaf [(18, 25), (16, 9), (35, 42), (21, 33)])
          (.leaf [(18, 25), (12, 35), (17, 40), (22, 7), (36, 9), (26, 33), (16, 31), (21, 42)]))
        (.branch 5
          (.branch 42
            (.leaf [(0, 25), (33, 40), (22, 49), (18, 44)])
            (.branch 18
              (.leaf [(39, 16), (0, 35), (9, 21), (7, 22)])
              (.branch 0
                (.leaf [(11, 40), (22, 49), (33, 21), (9, 16)])
                (.branch 9
                  (.leaf [(11, 40), (33, 7), (22, 49)])
                  (.branch 22
                    (.leaf [(16, 39), (21, 33)])
                    (.leaf [(7, 33), (11, 40), (16, 39), (21, 49)]))))))
          (.branch 21
            (.leaf [(35, 0), (39, 16), (26, 29), (50, 25), (7, 22), (36, 11), (18, 44), (17, 40)])
            (.branch 0
              (.branch 11
                (.leaf [(9, 16), (12, 39), (22, 49), (29, 17)])
                (.leaf [(12, 39), (33, 40), (22, 49), (18, 44), (9, 16), (36, 29), (17, 42)]))
              (.branch 16
                (.leaf [(12, 35), (50, 25), (29, 17), (44, 18), (49, 22), (7, 33), (36, 11)])
                (.branch 7
                  (.leaf [(9, 35), (12, 39), (50, 25), (11, 40), (17, 29), (26, 49), (18, 44)])
                  (.branch 11
                    (.leaf [(9, 35), (12, 39), (22, 49), (25, 50), (33, 26), (29, 17)])
                    (.branch 17
                      (.leaf [(22, 49), (18, 25), (26, 33), (36, 9), (35, 12)])
                      (.leaf [(39, 12), (42, 35), (9, 36), (29, 26), (33, 40), (22, 49), (44, 18), (25, 50)])))))))))
      (.branch 0
        (.branch 11
          (.branch 12
            (.leaf [(9, 16), (22, 49), (33, 8), (29, 17)])
            (.leaf [(13, 39), (22, 49), (41, 16), (9, 21), (33, 8), (44, 17), (5, 50), (29, 47)]))
          (.branch 12
            (.branch 17
              (.leaf [(13, 36), (9, 16), (33, 8), (18, 49)])
              (.branch 8
                (.leaf [(44, 51), (49, 22), (40, 13), (36, 9), (16, 42)])
                (.branch 13
                  (.branch 18
                    (.leaf [(9, 16), (22, 51)])
                    (.leaf [(9, 16), (44, 51), (22, 49)]))
                  (.branch 22
                    (.leaf [(18, 44), (29, 36), (9, 16)])
                    (.leaf [(29, 36), (9, 16), (33, 40), (49, 18), (44, 51)])))))
            (.branch 17
              (.leaf [(50, 47), (13, 36), (9, 16), (37, 49), (22, 51), (21, 33), (39, 8), (18, 41)])
              (.branch 16
                (.branch 18
                  (.leaf [(29, 36), (5, 50), (13, 40), (22, 51)])
                  (.leaf [(44, 51), (5, 50), (8, 29), (36, 13), (47, 40), (22, 49), (21, 33)]))
                (.branch 18
                  (.leaf [(29, 36), (5, 50), (9, 21), (33, 40), (22, 51), (42, 13), (39, 46)])
                  (.branch 21
                    (.leaf [(22, 40), (37, 44), (46, 39), (8, 29), (13, 36), (5, 50)])
                    (.branch 13
                      (.branch 8
                        (.branch 22
                          (.leaf [(5, 50), (37, 44)])
                          (.leaf [(5, 50), (49, 37), (44, 51)]))
                        (.branch 22
                          (.leaf [(5, 50), (29, 47), (37, 44)])
                          (.leaf [(5, 50), (29, 47), (49, 37), (44, 51)])))
                      (.branch 8
                        (.branch 22
                          (.leaf [(9, 36), (5, 50), (37, 44)])
                          (.leaf [(9, 36), (5, 50), (40, 47), (49, 37), (44, 51)]))
                        (.branch 22
                          (.leaf [(9, 36), (5, 50), (29, 47), (37, 44), (39, 46)])
                          (.leaf [(9, 36), (5, 50), (29, 47), (33, 40), (46, 39), (49, 37), (44, 51)]))))))))))
        (.branch 11
          (.branch 5
            (.branch 8
              (.leaf [(13, 25), (41, 16), (9, 21), (47, 7), (22, 49)])
              (.branch 7
                (.leaf [(25, 13), (27, 39), (35, 9), (16, 41), (21, 49)])
                (.leaf [(22, 49), (25, 13), (27, 39), (29, 47), (33, 21), (35, 9), (16, 41)])))
            (.branch 16
              (.leaf [(13, 25), (27, 50), (44, 17), (22, 49), (7, 33), (21, 12), (35, 8), (29, 47)])
              (.branch 21
                (.leaf [(22, 7), (26, 29), (17, 44), (35, 8), (47, 50), (25, 13), (27, 39)])
                (.branch 8
                  (.leaf [(13, 25), (17, 44), (26, 49), (27, 50), (41, 12), (45, 22), (7, 47)])
                  (.branch 47
                    (.leaf [(9, 35), (17, 44), (25, 13), (27, 39), (33, 26), (45, 22)])
                    (.branch 12
                      (.branch 22
                        (.leaf [(13, 25), (27, 50), (33, 26), (29, 17)])
                        (.leaf [(7, 33), (13, 25), (27, 50), (44, 17), (45, 29), (26, 49)]))
                      (.branch 22
                        (.branch 13
                          (.leaf [(9, 35), (27, 50), (33, 26), (29, 17)])
                          (.leaf [(9, 35), (25, 50), (27, 39), (33, 26), (29, 17)]))
                        (.branch 26
                          (.branch 13
                            (.leaf [(9, 35), (17, 44), (27, 50)])
                            (.leaf [(9, 35), (17, 44), (25, 50), (27, 39)]))
                          (.branch 13
                            (.leaf [(7, 33), (9, 35), (27, 50), (44, 17), (29, 45)])
                            (.leaf [(7, 33), (9, 35), (25, 50), (27, 39), (44, 17), (29, 45)]))))))))))
          (.branch 16
            (.branch 47
              (.branch 51
                (.leaf [(13, 36), (5, 17), (23, 49), (33, 8)])
                (.leaf [(22, 49), (21, 33), (8, 35), (23, 44), (5, 17), (36, 13), (25, 46)]))
              (.branch 17
                (.leaf [(27, 50), (23, 49), (12, 35), (8, 18), (13, 25), (36, 7), (22, 51), (21, 33)])
                (.branch 25
                  (.leaf [(44, 23), (5, 12), (35, 8), (29, 36), (7, 22), (40, 33), (21, 49)])
                  (.branch 8
                    (.leaf [(27, 50), (5, 12), (7, 36), (13, 40), (21, 49), (22, 51), (23, 44)])
                    (.branch 21
                      (.leaf [(18, 44), (27, 50), (5, 36), (7, 22), (13, 40), (23, 29)])
                      (.branch 22
                        (.leaf [(13, 36), (18, 44), (27, 50), (5, 12), (23, 29)])
                        (.leaf [(27, 50), (35, 12), (5, 36), (7, 33), (13, 40), (29, 23), (49, 18), (44, 51)])))))))
            (.branch 21
              (.branch 29
                (.leaf [(5, 50), (7, 22), (27, 39), (40, 13), (41, 18), (44, 37), (25, 46)])
                (.branch 18
                  (.branch 5
                    (.leaf [(7, 22), (23, 39), (13, 40)])
                    (.branch 39
                      (.leaf [(17, 40), (22, 7)])
                      (.branch 40
                        (.leaf [(7, 36), (23, 50)])
                        (.leaf [(13, 36), (7, 22), (17, 46), (23, 50)]))))
                  (.branch 39
                    (.leaf [(26, 5), (36, 7), (22, 40), (17, 44), (37, 25), (47, 50)])
                    (.branch 50
                      (.leaf [(8, 35), (37, 44), (46, 17), (7, 22), (36, 13)])
                      (.branch 17
                        (.leaf [(8, 35), (22, 7), (23, 41), (36, 13), (25, 37)])
                        (.leaf [(8, 35), (26, 5), (41, 23), (44, 37), (46, 25), (13, 36), (7, 22), (40, 47)]))))))
              (.branch 5
                (.branch 18
                  (.branch 39
                    (.leaf [(9, 35), (42, 7)])
                    (.branch 7
                      (.leaf [(9, 35), (13, 40), (23, 29)])
                      (.leaf [(9, 35), (23, 29), (33, 40), (13, 42), (22, 51)])))
                  (.branch 39
                    (.leaf [(9, 35), (25, 37), (29, 47), (42, 7), (33, 40), (22, 49)])
                    (.branch 7
                      (.leaf [(9, 35), (8, 29), (40, 13), (41, 23), (46, 25), (49, 37), (44, 51)])
                      (.branch 23
                        (.leaf [(9, 35), (8, 33), (37, 25), (42, 13), (47, 40), (22, 51)])
                        (.branch 25
                          (.branch 8
                            (.leaf [(47, 40), (22, 49)])
                            (.leaf [(9, 35), (29, 47), (33, 40), (22, 49)]))
                          (.branch 40
                            (.leaf [(9, 35), (8, 29), (49, 37), (44, 51)])
                            (.branch 8
                              (.branch 22
                                (.leaf [(13, 42), (37, 44)])
                                (.leaf [(13, 42), (49, 37), (44, 51)]))
                              (.branch 22
                                (.leaf [(9, 35), (13, 42), (29, 47), (37, 44)])
                                (.leaf [(9, 35), (13, 42), (29, 47), (49, 37), (44, 51)])))))))))
                (.branch 18
                  (.branch 39
                    (.branch 7
                      (.leaf [(9, 35), (26, 29)])
                      (.leaf [(22, 40), (33, 26), (9, 35), (36, 29), (17, 42)]))
                    (.branch 7
                      (.leaf [(9, 35), (12, 37), (13, 40), (27, 50), (23, 29), (17, 46), (26, 51)])
                      (.branch 17
                        (.leaf [(13, 36), (9, 35), (12, 37), (22, 51), (23, 50), (26, 33)])
                        (.branch 13
                          (.leaf [(9, 35), (12, 37), (22, 51), (27, 50), (23, 29), (26, 33)])
                          (.branch 26
                            (.leaf [(22, 40), (23, 50), (36, 9), (37, 12), (35, 42)])
                            (.leaf [(27, 50), (23, 29), (33, 40), (22, 51), (36, 9), (37, 12), (35, 42)]))))))
                  (.branch 29
                    (.branch 25
                      (.leaf [(9, 35), (27, 39), (12, 41), (42, 7), (33, 40), (22, 49)])
                      (.branch 39
                        (.leaf [(9, 35), (42, 7), (33, 40), (22, 49), (37, 44)])
                        (.branch 22
                          (.leaf [(9, 35), (13, 42), (27, 50), (41, 12), (37, 44)])
                          (.branch 12
                            (.branch 7
                              (.leaf [(13, 40), (27, 50), (44, 51)])
                              (.leaf [(27, 50), (33, 40), (13, 42), (44, 51)]))
                            (.branch 42
                              (.leaf [(27, 50), (33, 40), (49, 37), (44, 51)])
                              (.leaf [(7, 33), (9, 35), (13, 40), (27, 50), (49, 37), (44, 51)]))))))
                    (.branch 39
                      (.branch 7
                        (.leaf [(9, 35), (26, 49), (40, 17), (44, 37), (25, 50)])
                        (.branch 40
                          (.leaf [(26, 49), (36, 9), (35, 42), (44, 37), (25, 50)])
                          (.leaf [(31, 47), (33, 26), (36, 9), (35, 42), (17, 44), (45, 22), (49, 37), (25, 50)])))
                      (.branch 7
                        (.branch 25
                          (.leaf [(9, 35), (8, 31), (12, 41), (26, 49), (23, 44), (17, 40)])
                          (.branch 23
                            (.leaf [(9, 35), (8, 31), (12, 37), (13, 40), (17, 46), (26, 51)])
                            (.branch 12
                              (.leaf [(8, 31), (13, 40), (27, 50), (46, 17), (44, 51), (26, 49)])
                              (.branch 17
                                (.leaf [(9, 35), (8, 31), (27, 50), (37, 49), (26, 51)])
                                (.branch 8
                                  (.branch 26
                                    (.leaf [(13, 40), (27, 50), (37, 44)])
                                    (.leaf [(13, 40), (27, 50), (49, 37), (44, 51)]))
                                  (.branch 26
                                    (.leaf [(9, 35), (13, 40), (27, 50), (37, 44)])
                                    (.leaf [(9, 35), (13, 40), (27, 50), (49, 37), (44, 51)])))))))
                        (.branch 25
                          (.branch 35
                            (.leaf [(31, 47), (41, 23), (44, 17), (45, 22), (40, 33), (26, 49)])
                            (.branch 40
                              (.leaf [(8, 31), (9, 36), (12, 41), (26, 49), (23, 44)])
                              (.leaf [(9, 36), (42, 17), (44, 23), (41, 12), (45, 22), (47, 31), (8, 33), (26, 49)])))
                          (.branch 40
                            (.branch 23
                              (.leaf [(26, 51), (31, 8), (36, 9), (37, 12), (35, 42)])
                              (.branch 35
                                (.branch 26
                                  (.leaf [(27, 50), (37, 44)])
                                  (.leaf [(27, 50), (49, 37), (44, 51)]))
                                (.branch 37
                                  (.leaf [(8, 31), (9, 36), (26, 51), (27, 50)])
                                  (.leaf [(8, 31), (9, 36), (12, 41), (27, 50), (44, 51), (26, 49)]))))
                            (.branch 12
                              (.leaf [(9, 36), (13, 42), (27, 50), (31, 8), (33, 26), (45, 22), (46, 17), (49, 23), (44, 51)])
                              (.branch 23
                                (.branch 8
                                  (.leaf [(9, 36), (13, 42), (17, 46), (26, 51), (22, 45)])
                                  (.branch 42
                                    (.leaf [(9, 36), (31, 47), (33, 26), (45, 22)])
                                    (.leaf [(13, 36), (9, 35), (17, 46), (31, 47), (33, 26), (45, 22)])))
                                (.branch 8
                                  (.branch 17
                                    (.leaf [(9, 36), (27, 50), (37, 49), (26, 51), (22, 45)])
                                    (.branch 22
                                      (.leaf [(9, 36), (13, 42), (27, 50), (37, 44)])
                                      (.branch 13
                                        (.branch 26
                                          (.leaf [(27, 50), (37, 44)])
                                          (.leaf [(27, 50), (49, 37), (44, 51)]))
                                        (.branch 26
                                          (.leaf [(9, 36), (27, 50), (37, 44)])
                                          (.leaf [(9, 36), (27, 50), (49, 37), (44, 51)])))))
                                  (.branch 17
                                    (.leaf [(13, 36), (9, 35), (27, 50), (31, 47), (33, 26), (37, 49), (45, 22)])
                                    (.branch 22
                                      (.leaf [(26, 33), (27, 50), (31, 47), (37, 44), (9, 35), (36, 13)])
                                      (.branch 26
                                        (.leaf [(27, 50), (31, 47), (37, 44), (9, 35), (36, 13)])
                                        (.branch 9
                                          (.leaf [(13, 42), (27, 50), (31, 47), (49, 37), (44, 51)])
                                          (.leaf [(27, 50), (31, 47), (35, 42), (13, 36), (49, 37), (44, 51)])))))))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSSTSS : treeOK treeRootSSTSS ([0, 5, 7, 8, 9, 11, 12, 13, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 29, 31, 33, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 49, 50, 51]) 11 = true := by rfl

private def treeRootSSTS : Tree := .branch 6 treeRootSSTST treeRootSSTSS
private theorem checkedRootSSTS : treeOK treeRootSSTS ([0, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 29, 31, 33, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 49, 50, 51]) 11 = true := by
  exact joinChecks 6 treeRootSSTST treeRootSSTSS ([0, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 29, 31, 33, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 49, 50, 51]) 11
    (by rfl) checkedRootSSTST checkedRootSSTSS

private def treeRootSST : Tree := .branch 4 treeRootSSTT treeRootSSTS
private theorem checkedRootSST : treeOK treeRootSST ([0, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 29, 31, 33, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 49, 50, 51]) 11 = true := by
  exact joinChecks 4 treeRootSSTT treeRootSSTS ([0, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 29, 31, 33, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 49, 50, 51]) 11
    (by rfl) checkedRootSSTT checkedRootSSTS

set_option maxRecDepth 32768 in
private def treeRootSSSTT : Tree :=
  (.branch 45
    (.branch 7
      (.leaf [(6, 37), (15, 40), (48, 17)])
      (.leaf [(6, 37), (34, 9), (28, 50), (42, 15), (36, 43), (17, 40), (47, 48)]))
    (.branch 7
      (.branch 17
        (.leaf [(18, 6), (20, 37), (21, 9)])
        (.branch 19
          (.branch 6
            (.leaf [(20, 43)])
            (.leaf [(18, 43), (20, 37)]))
          (.leaf [(9, 21), (15, 40), (26, 5), (50, 43), (18, 6), (20, 37)])))
      (.branch 17
        (.branch 9
          (.leaf [(0, 26), (28, 50), (6, 18), (37, 20)])
          (.branch 47
            (.leaf [(0, 26), (6, 37), (15, 36), (21, 28)])
            (.leaf [(0, 26), (15, 36), (18, 6), (19, 50), (20, 37), (21, 28)])))
        (.branch 36
          (.branch 19
            (.branch 6
              (.leaf [(20, 47), (21, 28)])
              (.leaf [(18, 47), (20, 37), (21, 28)]))
            (.branch 47
              (.leaf [(0, 26), (6, 37), (28, 21)])
              (.leaf [(0, 26), (18, 6), (20, 37), (22, 40), (38, 50), (28, 21)])))
          (.branch 47
            (.leaf [(6, 37), (22, 43), (0, 26), (5, 34), (28, 21), (9, 19), (38, 15)])
            (.branch 19
              (.leaf [(0, 43), (5, 34), (15, 38), (18, 6), (20, 37), (21, 28), (22, 48)])
              (.branch 43
                (.leaf [(6, 37), (5, 26), (34, 9), (38, 15), (40, 28), (21, 42)])
                (.branch 38
                  (.leaf [(5, 34), (18, 6), (20, 37), (42, 21), (28, 40), (22, 48)])
                  (.branch 5
                    (.leaf [(9, 21), (18, 6), (20, 37), (28, 40), (15, 42), (22, 48)])
                    (.leaf [(0, 26), (18, 6), (20, 37), (34, 9), (48, 22), (50, 28), (21, 42), (15, 40)]))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSSSTT : treeOK treeRootSSSTT ([0, 5, 6, 7, 9, 15, 17, 18, 19, 20, 21, 22, 24, 26, 28, 34, 36, 37, 38, 40, 42, 43, 45, 47, 48, 50]) 10 = true := by rfl

set_option maxRecDepth 32768 in
private def treeRootSSSTS : Tree :=
  (.branch 45
    (.branch 36
      (.branch 6
        (.leaf [(8, 34), (12, 47), (10, 42), (17, 40), (23, 50)])
        (.leaf [(8, 34), (23, 50), (26, 51), (32, 40), (28, 46), (17, 42), (10, 37), (12, 47)]))
      (.branch 17
        (.branch 6
          (.leaf [(12, 47), (10, 9), (15, 8), (23, 50), (28, 7)])
          (.leaf [(13, 34), (8, 15), (23, 50), (26, 51), (28, 7), (32, 9), (10, 37), (12, 47)]))
        (.branch 47
          (.branch 6
            (.leaf [(9, 34), (8, 15), (14, 26)])
            (.branch 15
              (.leaf [(13, 34), (9, 32), (37, 14), (26, 51)])
              (.leaf [(8, 34), (9, 32), (13, 42), (28, 46), (37, 14), (26, 51)])))
          (.branch 6
            (.leaf [(12, 43), (26, 14), (48, 23), (50, 28), (40, 15), (8, 34), (7, 42), (9, 10)])
            (.branch 7
              (.branch 14
                (.leaf [(8, 15), (9, 10), (12, 43), (13, 40), (23, 48)])
                (.leaf [(8, 15), (9, 10), (13, 40), (26, 51), (37, 12), (43, 50), (23, 48)]))
              (.branch 15
                (.leaf [(13, 34), (28, 50), (23, 48), (32, 9), (10, 37), (12, 43), (14, 26)])
                (.branch 50
                  (.leaf [(8, 34), (12, 37), (26, 51), (9, 10), (32, 40), (13, 42)])
                  (.leaf [(8, 34), (23, 48), (43, 12), (46, 28), (51, 26), (14, 37), (9, 10), (32, 40), (13, 42)]))))))))
    (.branch 7
      (.branch 17
        (.branch 37
          (.leaf [(15, 8), (23, 50), (9, 19), (21, 51)])
          (.leaf [(10, 9), (15, 8), (16, 26), (18, 6), (13, 20), (23, 50), (19, 12), (21, 51)]))
        (.branch 19
          (.branch 20
            (.leaf [(5, 10), (6, 18), (14, 21), (23, 48)])
            (.leaf [(5, 10), (13, 6), (15, 8), (18, 43), (16, 37), (14, 21), (23, 48), (24, 51)]))
          (.branch 20
            (.branch 5
              (.leaf [(6, 18), (14, 21), (9, 16), (15, 40)])
              (.leaf [(6, 18), (10, 9), (12, 21), (15, 40), (16, 26), (14, 50), (23, 48)]))
            (.branch 6
              (.branch 5
                (.leaf [(8, 15), (14, 21), (9, 16), (23, 48)])
                (.branch 9
                  (.leaf [(8, 15), (12, 43), (26, 14), (48, 23)])
                  (.branch 14
                    (.leaf [(8, 15), (12, 43), (23, 48)])
                    (.leaf [(8, 15), (21, 12), (26, 16), (43, 50), (23, 48)]))))
              (.branch 5
                (.leaf [(13, 40), (23, 48), (24, 51), (46, 15), (8, 18), (43, 16), (9, 21), (14, 37)])
                (.branch 14
                  (.leaf [(10, 9), (12, 43), (13, 40), (18, 8), (15, 46), (23, 48), (24, 51)])
                  (.branch 16
                    (.leaf [(12, 21), (13, 40), (18, 8), (15, 46), (24, 51), (48, 23)])
                    (.branch 12
                      (.leaf [(9, 10), (13, 40), (18, 8), (15, 46), (24, 51), (48, 23)])
                      (.leaf [(13, 40), (24, 51), (21, 9), (10, 37), (46, 15), (8, 18), (43, 50), (23, 48)])))))))))
      (.branch 17
        (.branch 9
          (.branch 20
            (.leaf [(6, 18), (26, 0), (23, 50)])
            (.leaf [(13, 6), (15, 8), (18, 47), (12, 37), (22, 51), (26, 0), (23, 50)]))
          (.branch 20
            (.branch 0
              (.leaf [(6, 18), (15, 36), (16, 28), (21, 12), (19, 50)])
              (.leaf [(6, 18), (10, 22), (15, 36), (23, 50), (12, 19), (21, 28), (16, 26)]))
            (.branch 6
              (.leaf [(22, 10), (34, 8), (15, 36), (0, 23), (16, 26), (19, 12), (21, 28), (47, 50)])
              (.branch 10
                (.branch 8
                  (.leaf [(13, 36), (23, 50), (12, 19), (16, 26), (28, 21)])
                  (.branch 19
                    (.leaf [(15, 36), (13, 34), (16, 28), (21, 51)])
                    (.leaf [(12, 21), (15, 36), (13, 34), (23, 50), (28, 16), (26, 51)])))
                (.branch 12
                  (.leaf [(18, 8), (15, 36), (13, 34), (22, 51), (0, 23), (26, 16), (28, 50)])
                  (.branch 26
                    (.branch 8
                      (.leaf [(13, 36), (21, 28), (23, 50)])
                      (.leaf [(15, 36), (13, 34), (18, 47), (21, 28), (23, 50)]))
                    (.branch 50
                      (.leaf [(16, 37), (18, 8), (15, 36), (13, 34), (21, 51)])
                      (.branch 8
                        (.leaf [(0, 23), (13, 36), (22, 51), (21, 28), (16, 37)])
                        (.leaf [(0, 23), (15, 36), (13, 34), (18, 47), (22, 51), (21, 28), (16, 37)])))))))))
        (.branch 9
          (.branch 20
            (.branch 50
              (.leaf [(0, 26), (6, 18), (42, 15), (40, 22)])
              (.leaf [(6, 18), (12, 5), (14, 26), (0, 23), (28, 40), (15, 42), (22, 48)]))
            (.branch 47
              (.leaf [(5, 26), (8, 15), (14, 37), (23, 0), (28, 46), (42, 13), (6, 51), (22, 43)])
              (.branch 6
                (.branch 50
                  (.leaf [(0, 26), (8, 15), (40, 22)])
                  (.branch 0
                    (.leaf [(5, 12), (8, 15), (28, 40), (22, 48)])
                    (.leaf [(8, 15), (14, 26), (5, 12), (23, 48), (28, 40), (22, 43)])))
                (.branch 43
                  (.leaf [(5, 26), (8, 15), (14, 37), (23, 48), (24, 51), (42, 13), (40, 28)])
                  (.branch 15
                    (.branch 26
                      (.leaf [(12, 37), (22, 48), (23, 50)])
                      (.leaf [(0, 23), (24, 51), (22, 48), (28, 50), (5, 12), (14, 37)]))
                    (.branch 26
                      (.leaf [(8, 18), (12, 37), (42, 13), (46, 28), (40, 22), (48, 23)])
                      (.branch 50
                        (.leaf [(8, 18), (12, 37), (24, 51), (42, 13), (40, 22)])
                        (.leaf [(0, 23), (5, 12), (8, 18), (14, 37), (24, 51), (42, 13), (46, 28), (40, 22)]))))))))
          (.branch 20
            (.branch 5
              (.branch 40
                (.leaf [(0, 23), (6, 18), (14, 21), (16, 42)])
                (.leaf [(0, 23), (6, 18), (14, 21), (19, 42), (15, 38), (16, 28), (22, 48)]))
              (.branch 19
                (.branch 36
                  (.leaf [(6, 18), (16, 28), (22, 10), (0, 23)])
                  (.branch 0
                    (.leaf [(6, 18), (14, 21), (15, 38), (16, 28), (22, 48)])
                    (.leaf [(6, 18), (10, 22), (14, 21), (15, 38), (16, 28), (23, 48)])))
                (.branch 14
                  (.branch 10
                    (.leaf [(6, 18), (12, 38), (15, 40), (16, 28), (23, 48)])
                    (.branch 15
                      (.leaf [(0, 23), (6, 18), (16, 28), (22, 48)])
                      (.leaf [(0, 23), (6, 18), (12, 38), (42, 16), (28, 40), (22, 48)])))
                  (.branch 15
                    (.branch 0
                      (.leaf [(6, 18), (12, 21), (16, 28), (22, 48)])
                      (.leaf [(6, 18), (10, 22), (12, 21), (26, 16), (28, 50), (23, 48)]))
                    (.branch 28
                      (.leaf [(6, 18), (12, 38), (24, 36), (26, 0), (23, 48), (22, 10)])
                      (.branch 0
                        (.leaf [(6, 18), (16, 42), (21, 12), (24, 36), (38, 50), (40, 22)])
                        (.leaf [(6, 18), (24, 36), (40, 22), (10, 42), (16, 26), (21, 12), (38, 50), (23, 48)])))))))
            (.branch 50
              (.branch 6
                (.leaf [(12, 21), (24, 36), (34, 8), (48, 22), (40, 15), (0, 10), (26, 16)])
                (.branch 15
                  (.branch 51
                    (.leaf [(0, 10), (12, 37), (13, 34)])
                    (.branch 10
                      (.leaf [(12, 21), (13, 34), (16, 26)])
                      (.leaf [(0, 26), (13, 34), (16, 37), (12, 21), (22, 48)])))
                  (.branch 10
                    (.leaf [(12, 21), (16, 26), (18, 8), (32, 40), (34, 13), (48, 36), (24, 51)])
                    (.branch 13
                      (.leaf [(0, 26), (8, 18), (16, 37), (12, 21), (24, 51), (22, 48)])
                      (.branch 51
                        (.leaf [(12, 37), (16, 42), (18, 8), (32, 40), (36, 48)])
                        (.branch 16
                          (.leaf [(12, 21), (18, 8), (24, 36), (32, 40), (22, 48)])
                          (.leaf [(0, 26), (18, 8), (24, 36), (32, 40), (22, 48), (37, 12), (21, 42)])))))))
              (.branch 12
                (.branch 6
                  (.leaf [(24, 36), (14, 26), (34, 8), (0, 23), (48, 22), (10, 42), (15, 40), (16, 28)])
                  (.branch 15
                    (.branch 26
                      (.leaf [(10, 22), (13, 34), (23, 48)])
                      (.branch 22
                        (.leaf [(0, 23), (13, 34), (16, 28)])
                        (.leaf [(10, 0), (13, 34), (16, 28), (23, 48), (24, 51)])))
                    (.branch 13
                      (.branch 26
                        (.leaf [(8, 18), (10, 22), (23, 48)])
                        (.branch 22
                          (.leaf [(0, 23), (8, 18), (16, 28)])
                          (.leaf [(8, 18), (10, 0), (16, 28), (23, 48), (24, 51)])))
                      (.branch 22
                        (.leaf [(18, 8), (23, 0), (24, 36), (14, 26), (42, 16), (28, 46)])
                        (.branch 26
                          (.leaf [(10, 42), (18, 8), (23, 48), (24, 36), (32, 40)])
                          (.leaf [(14, 36), (18, 8), (24, 51), (32, 40), (46, 28), (16, 42), (10, 0), (23, 48)]))))))
                (.branch 26
                  (.branch 40
                    (.leaf [(21, 42), (10, 37), (23, 48), (24, 36), (34, 8), (43, 18)])
                    (.branch 6
                      (.leaf [(23, 48), (28, 21), (34, 8), (15, 42), (10, 22), (43, 36)])
                      (.branch 36
                        (.leaf [(22, 10), (34, 8), (18, 47), (42, 21), (28, 46)])
                        (.branch 10
                          (.leaf [(13, 34), (21, 28), (23, 48), (43, 18), (8, 15)])
                          (.branch 8
                            (.leaf [(13, 42), (21, 28), (23, 48), (22, 43), (24, 47)])
                            (.branch 42
                              (.leaf [(23, 48), (22, 43), (18, 47), (28, 46)])
                              (.leaf [(13, 34), (15, 46), (21, 28), (23, 48), (22, 43), (18, 47)])))))))
                  (.branch 36
                    (.branch 6
                      (.leaf [(8, 34), (23, 0), (16, 28), (21, 42), (19, 40), (22, 10)])
                      (.branch 10
                        (.leaf [(16, 28), (18, 8), (21, 51), (32, 40), (19, 46)])
                        (.branch 40
                          (.leaf [(0, 23), (18, 8), (37, 16), (42, 21)])
                          (.branch 16
                            (.leaf [(0, 23), (19, 46), (21, 51), (34, 8), (18, 47)])
                            (.branch 21
                              (.leaf [(0, 23), (19, 46), (34, 8), (18, 47)])
                              (.leaf [(0, 23), (22, 51), (28, 46), (19, 42), (34, 8), (18, 47)]))))))
                    (.branch 40
                      (.branch 6
                        (.leaf [(8, 34), (5, 10), (14, 21), (42, 16), (43, 0), (23, 48)])
                        (.branch 10
                          (.leaf [(14, 21), (16, 43), (18, 8), (23, 48), (24, 51)])
                          (.branch 16
                            (.leaf [(0, 23), (5, 34), (8, 18), (14, 21), (24, 51)])
                            (.leaf [(5, 34), (8, 18), (24, 51), (37, 14), (21, 42), (43, 0), (23, 48)]))))
                      (.branch 6
                        (.branch 10
                          (.leaf [(14, 21), (23, 48), (28, 16), (34, 8), (15, 38)])
                          (.branch 42
                            (.branch 48
                              (.leaf [(0, 43), (5, 34)])
                              (.leaf [(5, 34), (22, 43), (0, 23), (24, 47)]))
                            (.branch 43
                              (.leaf [(5, 34), (8, 15), (14, 21), (23, 48), (24, 47)])
                              (.leaf [(0, 23), (5, 34), (8, 15), (14, 21), (16, 28), (22, 48), (24, 47)]))))
                        (.branch 10
                          (.branch 8
                            (.leaf [(13, 38), (14, 21), (19, 46), (23, 48), (24, 51), (28, 16)])
                            (.leaf [(14, 21), (18, 43), (16, 28), (19, 46), (15, 38), (13, 34), (23, 48), (24, 51)]))
                          (.branch 42
                            (.branch 18
                              (.leaf [(0, 23), (14, 37), (24, 51), (22, 48), (28, 46), (32, 5)])
                              (.leaf [(8, 34), (5, 32), (14, 37), (28, 46), (0, 23), (43, 22), (48, 47), (24, 51)]))
                            (.branch 43
                              (.branch 15
                                (.leaf [(13, 34), (5, 32), (23, 48), (28, 21), (14, 37), (47, 24)])
                                (.leaf [(8, 34), (5, 32), (13, 38), (19, 46), (23, 48), (28, 21), (14, 37), (47, 24)]))
                              (.branch 8
                                (.leaf [(0, 23), (5, 32), (13, 38), (19, 46), (14, 37), (16, 28), (21, 51), (22, 48), (24, 47)])
                                (.branch 21
                                  (.leaf [(0, 23), (16, 37), (18, 47), (19, 46), (15, 38), (13, 34), (5, 32), (22, 48)])
                                  (.leaf [(0, 23), (14, 37), (16, 28), (18, 47), (19, 46), (15, 38), (13, 34), (5, 32), (24, 51), (22, 48)])))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSSSTS : treeOK treeRootSSSTS ([0, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 32, 34, 36, 37, 38, 40, 42, 43, 45, 46, 47, 48, 50, 51]) 11 = true := by rfl

private def treeRootSSST : Tree := .branch 39 treeRootSSSTT treeRootSSSTS
private theorem checkedRootSSST : treeOK treeRootSSST ([0, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 32, 34, 36, 37, 38, 39, 40, 42, 43, 45, 46, 47, 48, 50, 51]) 11 = true := by
  exact joinChecks 39 treeRootSSSTT treeRootSSSTS ([0, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 32, 34, 36, 37, 38, 39, 40, 42, 43, 45, 46, 47, 48, 50, 51]) 11
    (by rfl) checkedRootSSSTT checkedRootSSSTS

set_option maxRecDepth 32768 in
private def treeRootSSSST : Tree :=
  (.branch 6
    (.branch 15
      (.branch 0
        (.branch 9
          (.leaf [(14, 39), (20, 47), (22, 48)])
          (.branch 47
            (.leaf [(14, 21), (28, 16)])
            (.branch 14
              (.leaf [(16, 28), (22, 48)])
              (.leaf [(21, 28), (16, 39), (22, 48)]))))
        (.branch 16
          (.leaf [(11, 23), (14, 21), (20, 47), (7, 22), (25, 48)])
          (.leaf [(11, 23), (19, 9), (24, 47), (20, 43), (25, 48), (22, 7), (28, 21), (14, 39)])))
      (.branch 23
        (.branch 7
          (.leaf [(8, 20), (14, 21), (40, 19), (9, 16)])
          (.branch 9
            (.leaf [(8, 20), (24, 47), (28, 40), (22, 43)])
            (.branch 40
              (.leaf [(8, 20), (14, 21), (42, 16)])
              (.leaf [(8, 20), (14, 21), (19, 42), (22, 43), (16, 28), (24, 47)]))))
        (.branch 7
          (.branch 16
            (.leaf [(8, 20), (11, 40), (14, 21), (19, 44), (24, 49)])
            (.leaf [(11, 40), (24, 49), (25, 48), (43, 20), (8, 39), (41, 14), (21, 9), (19, 44)]))
          (.branch 16
            (.leaf [(0, 25), (8, 20), (14, 21), (38, 11), (44, 19), (24, 49), (22, 40), (47, 48)])
            (.branch 21
              (.leaf [(24, 47), (38, 11), (39, 8), (41, 20), (44, 19), (40, 22), (43, 0), (25, 48)])
              (.branch 40
                (.branch 20
                  (.leaf [(0, 25), (9, 38), (14, 39), (24, 49)])
                  (.leaf [(8, 39), (9, 38), (14, 41), (24, 49), (43, 0), (25, 48)]))
                (.branch 20
                  (.leaf [(0, 25), (14, 39), (24, 49), (22, 48), (28, 44), (9, 19), (38, 11)])
                  (.branch 19
                    (.leaf [(8, 39), (11, 38), (14, 41), (0, 25), (43, 22), (48, 47), (24, 49)])
                    (.leaf [(8, 39), (9, 38), (11, 42), (14, 41), (28, 44), (0, 25), (43, 22), (48, 47), (24, 49)])))))))))
    (.branch 15
      (.branch 51
        (.branch 35
          (.leaf [(23, 29), (37, 16), (7, 33), (43, 18)])
          (.branch 7
            (.leaf [(14, 37), (18, 43), (16, 9), (29, 23)])
            (.leaf [(14, 37), (19, 9), (0, 23), (16, 28), (29, 47), (18, 43), (33, 48)])))
        (.branch 35
          (.branch 43
            (.leaf [(7, 47), (29, 23), (11, 37), (25, 13)])
            (.branch 37
              (.leaf [(13, 39), (18, 47), (21, 33), (7, 22)])
              (.leaf [(16, 39), (21, 33), (22, 7), (11, 23), (29, 47), (18, 25), (13, 20)])))
          (.branch 43
            (.leaf [(19, 9), (24, 47), (7, 28), (21, 14), (29, 23), (11, 37), (39, 13), (25, 48)])
            (.branch 47
              (.leaf [(19, 9), (33, 21), (28, 16), (0, 23), (11, 37), (14, 39), (13, 25)])
              (.branch 23
                (.leaf [(18, 25), (13, 20), (19, 9), (22, 7), (24, 33), (14, 21), (28, 16)])
                (.branch 25
                  (.leaf [(19, 9), (22, 7), (24, 33), (29, 28), (16, 39), (14, 21)])
                  (.branch 7
                    (.branch 37
                      (.leaf [(13, 39), (19, 9)])
                      (.leaf [(11, 18), (19, 9), (16, 39), (13, 20), (14, 21)]))
                    (.branch 16
                      (.leaf [(11, 18), (13, 20), (14, 21), (22, 48), (24, 33)])
                      (.leaf [(18, 11), (19, 9), (22, 48), (24, 33), (29, 28), (21, 14), (37, 20), (13, 39)])))))))))
      (.branch 20
        (.branch 23
          (.leaf [(18, 25), (14, 21), (22, 40), (19, 9), (38, 7), (33, 24), (16, 28), (35, 42)])
          (.branch 28
            (.leaf [(0, 25), (14, 39), (9, 19), (38, 11), (18, 49), (22, 48), (24, 33)])
            (.branch 35
              (.leaf [(16, 39), (25, 18), (44, 19), (11, 38), (7, 22), (40, 33), (21, 49)])
              (.branch 7
                (.branch 18
                  (.leaf [(40, 19), (9, 16), (21, 14)])
                  (.leaf [(11, 40), (24, 49), (25, 48), (44, 19), (9, 16), (21, 14)]))
                (.branch 21
                  (.leaf [(0, 25), (16, 39), (38, 11), (18, 44), (19, 40), (22, 48)])
                  (.branch 11
                    (.leaf [(0, 25), (14, 39), (16, 9), (19, 44), (22, 48), (33, 24)])
                    (.branch 19
                      (.leaf [(0, 25), (14, 39), (18, 49), (22, 48), (24, 33)])
                      (.leaf [(0, 25), (14, 39), (38, 9), (16, 42), (44, 18), (24, 49), (22, 40), (33, 48)]))))))))
        (.branch 11
          (.branch 35
            (.leaf [(19, 44), (25, 13), (27, 39), (29, 47), (41, 16), (7, 22), (43, 33), (21, 49)])
            (.branch 33
              (.branch 16
                (.leaf [(13, 25), (0, 27), (19, 44), (22, 49)])
                (.leaf [(9, 19), (22, 49), (41, 14), (44, 28), (29, 47), (0, 25), (13, 39)]))
              (.branch 16
                (.leaf [(8, 29), (13, 25), (14, 21), (19, 44), (0, 27), (7, 22), (48, 47), (24, 49)])
                (.branch 0
                  (.leaf [(13, 39), (8, 29), (41, 14), (9, 19), (44, 28), (21, 49), (22, 48), (24, 47)])
                  (.branch 21
                    (.branch 47
                      (.leaf [(8, 39), (13, 25), (19, 44)])
                      (.branch 22
                        (.leaf [(19, 44), (25, 13), (27, 39)])
                        (.branch 39
                          (.leaf [(19, 44), (25, 48)])
                          (.leaf [(8, 29), (13, 25), (19, 44), (27, 48)]))))
                    (.branch 22
                      (.leaf [(9, 19), (24, 47), (25, 13), (27, 39), (8, 29), (14, 41)])
                      (.branch 39
                        (.leaf [(9, 19), (25, 48), (44, 28), (7, 47), (24, 49)])
                        (.leaf [(8, 29), (9, 19), (13, 25), (14, 41), (27, 48), (44, 28), (7, 47), (24, 49)]))))))))
          (.branch 28
            (.branch 18
              (.branch 39
                (.leaf [(22, 48), (24, 33), (38, 9)])
                (.leaf [(14, 37), (0, 23), (27, 48), (22, 51), (24, 33), (9, 19), (38, 13)]))
              (.branch 39
                (.leaf [(38, 9), (19, 42), (0, 25), (37, 49), (22, 43), (24, 33), (47, 48)])
                (.branch 48
                  (.leaf [(0, 43), (41, 14), (37, 49), (24, 51), (9, 19), (38, 13)])
                  (.branch 0
                    (.leaf [(8, 33), (41, 14), (37, 49), (22, 51), (24, 47), (9, 19), (38, 13)])
                    (.branch 24
                      (.leaf [(22, 43), (23, 41), (14, 37), (25, 13), (38, 9), (19, 42)])
                      (.branch 13
                        (.branch 22
                          (.leaf [(8, 33), (9, 19), (23, 41)])
                          (.branch 14
                            (.leaf [(8, 33), (9, 19), (23, 49)])
                            (.leaf [(8, 33), (9, 19), (37, 49), (23, 41)])))
                        (.branch 22
                          (.leaf [(8, 33), (23, 41), (14, 37), (38, 9), (19, 42)])
                          (.branch 37
                            (.leaf [(8, 33), (23, 41), (38, 9), (19, 42)])
                            (.leaf [(8, 33), (14, 41), (23, 49), (25, 51), (38, 9), (19, 42)])))))))))
            (.branch 39
              (.branch 7
                (.branch 18
                  (.leaf [(21, 9), (19, 40)])
                  (.branch 9
                    (.leaf [(24, 49), (44, 37), (25, 48)])
                    (.leaf [(21, 49), (24, 35), (40, 19), (44, 37), (25, 48)])))
                (.branch 18
                  (.leaf [(0, 35), (24, 33), (38, 9), (21, 42), (19, 40), (22, 48)])
                  (.branch 33
                    (.leaf [(22, 49), (29, 47), (38, 9), (0, 25), (35, 42), (19, 44)])
                    (.branch 35
                      (.leaf [(21, 49), (25, 37), (29, 47), (43, 22), (40, 19)])
                      (.branch 19
                        (.leaf [(21, 49), (24, 47), (37, 25), (0, 43), (22, 48)])
                        (.leaf [(29, 47), (24, 49), (38, 9), (21, 42), (40, 22), (43, 0), (44, 37), (25, 48)]))))))
              (.branch 18
                (.branch 35
                  (.leaf [(16, 37), (23, 29), (46, 19), (13, 38), (7, 22), (40, 33), (21, 51)])
                  (.branch 7
                    (.leaf [(13, 40), (24, 51), (27, 48), (23, 29), (46, 19), (9, 16), (21, 14)])
                    (.branch 21
                      (.leaf [(16, 37), (29, 23), (0, 27), (38, 13), (46, 19), (40, 22)])
                      (.branch 19
                        (.leaf [(13, 38), (14, 37), (29, 23), (0, 27), (22, 48), (33, 24)])
                        (.branch 48
                          (.leaf [(14, 37), (24, 51), (40, 13), (38, 9), (16, 42)])
                          (.branch 13
                            (.leaf [(9, 16), (14, 37), (22, 51), (24, 33), (27, 0)])
                            (.leaf [(14, 37), (27, 0), (23, 29), (38, 9), (16, 42), (22, 40), (33, 24)])))))))
                (.branch 33
                  (.branch 23
                    (.branch 9
                      (.leaf [(14, 37), (22, 51), (42, 13)])
                      (.leaf [(22, 51), (38, 13), (14, 35), (16, 37), (25, 46), (19, 42)]))
                    (.branch 25
                      (.leaf [(22, 49), (29, 47), (38, 9), (44, 19), (14, 35), (41, 16)])
                      (.branch 9
                        (.leaf [(0, 27), (13, 42), (29, 47), (41, 14), (22, 49), (37, 44)])
                        (.leaf [(27, 0), (29, 47), (38, 13), (46, 19), (22, 49), (51, 44), (35, 42), (14, 37), (16, 41)]))))
                  (.branch 35
                    (.branch 22
                      (.leaf [(38, 13), (47, 29), (16, 41), (23, 44), (19, 46), (25, 37)])
                      (.branch 23
                        (.leaf [(21, 51), (43, 16), (37, 25), (46, 19), (7, 38), (13, 40)])
                        (.branch 25
                          (.leaf [(21, 49), (29, 47), (7, 38), (40, 19), (41, 16)])
                          (.branch 16
                            (.leaf [(29, 47), (7, 38), (13, 40), (46, 19), (44, 51)])
                            (.branch 19
                              (.leaf [(13, 38), (7, 47), (37, 49), (21, 51)])
                              (.branch 47
                                (.leaf [(13, 38), (21, 49), (37, 44)])
                                (.branch 13
                                  (.branch 21
                                    (.leaf [(37, 44)])
                                    (.leaf [(49, 37), (44, 51)]))
                                  (.branch 21
                                    (.leaf [(7, 38), (37, 44)])
                                    (.leaf [(7, 38), (49, 37), (44, 51)])))))))))
                    (.branch 22
                      (.branch 9
                        (.leaf [(8, 29), (24, 47), (27, 0), (42, 13), (46, 25), (14, 37), (41, 23)])
                        (.branch 23
                          (.leaf [(24, 47), (38, 13), (14, 21), (16, 37), (25, 46), (19, 42)])
                          (.leaf [(8, 29), (24, 47), (27, 0), (38, 13), (21, 14), (41, 16), (42, 19), (44, 37), (25, 46)])))
                      (.branch 23
                        (.branch 42
                          (.leaf [(9, 38), (14, 37), (40, 47), (24, 51), (25, 46)])
                          (.branch 9
                            (.leaf [(7, 47), (14, 37), (24, 51), (40, 13), (25, 46)])
                            (.branch 25
                              (.leaf [(14, 21), (16, 43), (19, 40), (24, 47)])
                              (.leaf [(43, 16), (37, 14), (21, 51), (24, 47), (7, 38), (13, 40), (19, 46)]))))
                        (.branch 25
                          (.branch 9
                            (.leaf [(8, 29), (14, 41), (40, 47), (7, 42), (24, 49)])
                            (.leaf [(8, 29), (38, 7), (43, 16), (41, 14), (44, 19), (40, 47), (24, 49), (21, 42)]))
                          (.branch 16
                            (.leaf [(8, 29), (14, 21), (46, 19), (44, 51), (49, 24), (0, 27), (48, 47), (7, 38), (13, 40)])
                            (.branch 19
                              (.leaf [(8, 29), (13, 38), (41, 14), (37, 49), (21, 51), (24, 47), (7, 0), (27, 48)])
                              (.branch 21
                                (.leaf [(8, 29), (24, 47), (37, 44), (40, 13), (38, 7), (43, 0), (27, 48)])
                                (.branch 47
                                  (.leaf [(9, 38), (13, 42), (27, 0), (41, 14), (49, 37), (44, 51)])
                                  (.branch 0
                                    (.branch 13
                                      (.leaf [(8, 29), (41, 14), (24, 49), (37, 44)])
                                      (.branch 37
                                        (.leaf [(8, 29), (9, 38), (24, 51)])
                                        (.leaf [(8, 29), (9, 38), (14, 41), (44, 51), (24, 49)])))
                                    (.branch 13
                                      (.branch 37
                                        (.leaf [(8, 29), (24, 51), (27, 48)])
                                        (.leaf [(8, 29), (14, 41), (27, 48), (44, 51), (24, 49)]))
                                      (.branch 37
                                        (.leaf [(8, 29), (9, 38), (7, 42), (24, 51), (27, 48)])
                                        (.leaf [(8, 29), (9, 38), (7, 42), (14, 41), (27, 48), (44, 51), (24, 49)]))))))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSSSST : treeOK treeRootSSSST ([0, 6, 7, 8, 9, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 33, 35, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 51]) 11 = true := by rfl

set_option maxRecDepth 32768 in
private def treeRootSSSSS : Tree :=
  (.branch 6
    (.branch 7
      (.branch 19
        (.branch 41
          (.leaf [(8, 39), (21, 49), (24, 17)])
          (.leaf [(10, 39), (11, 23), (16, 43), (20, 8), (15, 49), (21, 14), (24, 17), (25, 48)]))
        (.branch 23
          (.branch 16
            (.leaf [(12, 21), (14, 17), (20, 8), (15, 40)])
            (.leaf [(10, 9), (26, 14), (8, 15), (40, 17), (24, 45), (20, 43), (12, 21)]))
          (.branch 14
            (.leaf [(10, 9), (11, 40), (12, 43), (16, 45), (20, 8), (24, 49), (15, 44), (25, 48)])
            (.branch 16
              (.leaf [(11, 40), (12, 21), (20, 8), (50, 25), (48, 17), (24, 49), (15, 44)])
              (.branch 15
                (.branch 43
                  (.leaf [(24, 45), (21, 9), (10, 39)])
                  (.branch 21
                    (.leaf [(10, 39), (24, 17), (48, 25)])
                    (.leaf [(9, 10), (12, 39), (20, 45), (24, 17), (48, 25)])))
                (.branch 17
                  (.leaf [(25, 50), (26, 49), (8, 20), (45, 21), (9, 10), (39, 12)])
                  (.branch 12
                    (.leaf [(8, 20), (9, 10), (11, 40), (26, 49), (24, 45), (48, 25)])
                    (.branch 20
                      (.leaf [(11, 40), (24, 49), (21, 9), (10, 39), (48, 25)])
                      (.leaf [(8, 39), (11, 40), (26, 49), (24, 45), (21, 9), (10, 41), (43, 50), (25, 48)])))))))))
      (.branch 23
        (.branch 9
          (.branch 17
            (.leaf [(12, 47), (15, 8), (20, 45)])
            (.leaf [(14, 26), (28, 40), (42, 15), (8, 20), (12, 43), (22, 45), (24, 47)]))
          (.branch 45
            (.leaf [(26, 14), (28, 40), (34, 8), (10, 47), (12, 43), (17, 42), (15, 36)])
            (.branch 17
              (.leaf [(22, 10), (34, 8), (15, 36), (20, 47), (12, 19), (21, 28), (16, 26)])
              (.branch 12
                (.branch 15
                  (.leaf [(10, 22), (14, 26), (16, 28)])
                  (.leaf [(20, 8), (24, 36), (14, 26), (10, 22), (40, 28), (16, 42)]))
                (.branch 15
                  (.leaf [(19, 26), (14, 21), (24, 47), (10, 22), (20, 43), (16, 28)])
                  (.branch 16
                    (.leaf [(19, 40), (21, 14), (22, 10), (34, 8), (20, 47), (24, 36)])
                    (.branch 40
                      (.leaf [(10, 42), (21, 14), (24, 36), (26, 38), (34, 8)])
                      (.leaf [(28, 21), (34, 8), (38, 26), (14, 36), (19, 42), (24, 47), (10, 22), (20, 43)]))))))))
        (.branch 9
          (.branch 17
            (.branch 20
              (.leaf [(12, 39), (15, 49), (26, 0), (25, 50)])
              (.leaf [(28, 50), (25, 0), (26, 49), (22, 45), (47, 12), (39, 8), (15, 41)]))
            (.branch 15
              (.branch 43
                (.leaf [(25, 48), (26, 14), (45, 24)])
                (.leaf [(28, 50), (12, 39), (14, 26), (0, 25), (20, 45), (22, 48), (24, 47)]))
              (.branch 47
                (.leaf [(8, 39), (11, 42), (25, 0), (28, 44), (41, 14), (26, 49), (43, 22)])
                (.branch 22
                  (.branch 14
                    (.leaf [(0, 25), (8, 20), (11, 42)])
                    (.leaf [(11, 42), (26, 0), (25, 50), (28, 44), (8, 20), (39, 12)]))
                  (.branch 0
                    (.branch 14
                      (.leaf [(8, 20), (24, 49), (42, 11), (40, 28)])
                      (.branch 28
                        (.leaf [(11, 42), (24, 49), (8, 20)])
                        (.branch 8
                          (.leaf [(12, 41), (24, 49), (40, 11)])
                          (.leaf [(20, 41), (12, 39), (24, 49), (40, 11)]))))
                    (.branch 14
                      (.leaf [(8, 20), (12, 43), (25, 48), (42, 11), (40, 28), (45, 24)])
                      (.branch 20
                        (.leaf [(12, 39), (24, 49), (42, 11), (40, 28), (48, 25)])
                        (.leaf [(8, 39), (26, 49), (24, 45), (41, 12), (42, 11), (40, 28), (43, 50), (25, 48)]))))))))
          (.branch 15
            (.branch 43
              (.leaf [(11, 34), (25, 48), (28, 21), (10, 39), (14, 26), (19, 45), (24, 47)])
              (.branch 45
                (.leaf [(11, 34), (26, 14), (17, 48), (25, 50), (10, 39), (12, 47)])
                (.branch 47
                  (.leaf [(11, 34), (17, 14), (19, 26), (0, 25), (21, 28), (16, 39)])
                  (.branch 14
                    (.branch 0
                      (.leaf [(11, 34), (12, 19), (16, 28), (22, 48)])
                      (.leaf [(10, 22), (11, 34), (12, 19), (16, 28), (25, 48)]))
                    (.branch 0
                      (.branch 12
                        (.leaf [(11, 34), (16, 28), (22, 48), (17, 24)])
                        (.leaf [(11, 34), (19, 50), (21, 28), (16, 39), (22, 48), (17, 24)]))
                      (.branch 12
                        (.leaf [(10, 22), (11, 34), (24, 17), (26, 16), (28, 50), (25, 48)])
                        (.branch 16
                          (.leaf [(10, 22), (11, 34), (19, 50), (24, 17), (25, 48)])
                          (.leaf [(11, 34), (21, 28), (24, 17), (26, 19), (39, 10), (22, 48), (25, 50)]))))))))
            (.branch 17
              (.branch 45
                (.branch 34
                  (.leaf [(25, 50), (10, 39), (12, 47)])
                  (.leaf [(8, 39), (11, 36), (25, 50), (26, 49), (10, 41), (12, 47)]))
                (.branch 10
                  (.leaf [(20, 8), (25, 50), (36, 11), (34, 49), (12, 19), (21, 28), (16, 26)])
                  (.branch 12
                    (.leaf [(20, 8), (22, 49), (34, 11), (0, 25), (26, 16), (28, 50)])
                    (.branch 16
                      (.leaf [(0, 25), (19, 50), (21, 49), (36, 11), (34, 8), (20, 47)])
                      (.branch 34
                        (.branch 50
                          (.leaf [(0, 26)])
                          (.leaf [(19, 26), (0, 25), (20, 47), (21, 28)]))
                        (.leaf [(11, 36), (22, 49), (21, 28), (39, 8), (41, 20), (47, 50), (19, 26), (0, 25)]))))))
              (.branch 45
                (.branch 14
                  (.branch 34
                    (.leaf [(25, 48), (28, 40), (42, 10)])
                    (.branch 47
                      (.leaf [(11, 42), (28, 44)])
                      (.leaf [(10, 42), (11, 40), (12, 43), (25, 48), (28, 44)])))
                  (.branch 34
                    (.leaf [(42, 10), (39, 12), (25, 48), (36, 43), (28, 40), (47, 50)])
                    (.branch 47
                      (.leaf [(8, 39), (26, 49), (28, 44), (42, 11), (36, 43)])
                      (.branch 10
                        (.leaf [(12, 43), (26, 49), (44, 28), (40, 11), (36, 48), (25, 50)])
                        (.branch 11
                          (.leaf [(8, 39), (26, 49), (41, 12), (43, 50), (25, 48)])
                          (.branch 12
                            (.leaf [(26, 49), (36, 48), (25, 50), (40, 28)])
                            (.branch 28
                              (.leaf [(8, 39), (25, 48), (26, 49)])
                              (.branch 25
                                (.leaf [(8, 39), (26, 49), (36, 43)])
                                (.leaf [(8, 39), (26, 49), (48, 36), (43, 50)])))))))))
                (.branch 12
                  (.branch 11
                    (.branch 26
                      (.leaf [(8, 20), (10, 22), (44, 28), (48, 25)])
                      (.branch 22
                        (.leaf [(0, 25), (8, 20), (14, 50), (16, 28)])
                        (.leaf [(8, 20), (10, 0), (14, 50), (16, 28), (24, 49), (25, 48)])))
                    (.branch 22
                      (.leaf [(20, 8), (24, 36), (34, 44), (42, 16), (28, 50), (14, 26), (0, 25)])
                      (.branch 26
                        (.leaf [(10, 42), (20, 8), (24, 36), (34, 44), (40, 28), (48, 25)])
                        (.branch 28
                          (.leaf [(14, 36), (20, 8), (24, 49), (42, 10), (0, 25)])
                          (.branch 25
                            (.leaf [(10, 42), (14, 36), (20, 8), (24, 49), (34, 44)])
                            (.leaf [(0, 10), (16, 42), (20, 8), (44, 34), (48, 36), (14, 50), (24, 49)]))))))
                  (.branch 50
                    (.branch 10
                      (.leaf [(16, 26), (20, 8), (21, 49), (24, 36), (40, 11), (34, 44)])
                      (.branch 34
                        (.leaf [(0, 26), (21, 42), (16, 39), (24, 36), (40, 22)])
                        (.branch 16
                          (.leaf [(8, 20), (21, 49), (24, 36), (11, 40), (22, 48)])
                          (.branch 49
                            (.leaf [(39, 8), (20, 41), (40, 11), (36, 48)])
                            (.leaf [(0, 26), (21, 42), (24, 36), (11, 40), (22, 48), (39, 8), (20, 41)])))))
                    (.branch 10
                      (.branch 26
                        (.leaf [(21, 28), (24, 36), (25, 48), (40, 11), (43, 20), (8, 34)])
                        (.branch 36
                          (.leaf [(16, 28), (20, 8), (21, 49), (34, 44), (19, 40)])
                          (.branch 28
                            (.leaf [(24, 49), (25, 48), (38, 11), (34, 8), (20, 43)])
                            (.leaf [(14, 21), (16, 43), (20, 8), (24, 49), (25, 48), (38, 11), (34, 44), (19, 40)]))))
                      (.branch 16
                        (.branch 11
                          (.leaf [(0, 25), (8, 20), (14, 21), (19, 44), (22, 48), (47, 24)])
                          (.branch 47
                            (.leaf [(0, 25), (8, 34), (19, 44), (22, 49), (21, 14)])
                            (.branch 49
                              (.leaf [(0, 25), (8, 20), (14, 36), (40, 19)])
                              (.leaf [(0, 25), (20, 8), (21, 14), (24, 36), (34, 44), (19, 40), (22, 48)]))))
                        (.branch 11
                          (.branch 14
                            (.leaf [(8, 20), (19, 44), (0, 25), (43, 22), (48, 47), (24, 49)])
                            (.branch 20
                              (.leaf [(24, 49), (21, 28), (22, 48), (25, 0), (26, 19)])
                              (.branch 49
                                (.leaf [(8, 39), (19, 44), (43, 0), (25, 48)])
                                (.leaf [(8, 39), (21, 28), (24, 47), (44, 19), (26, 0), (25, 48), (22, 43)]))))
                          (.branch 14
                            (.branch 22
                              (.leaf [(0, 25), (24, 47), (20, 8), (28, 44), (19, 42)])
                              (.branch 47
                                (.leaf [(8, 34), (25, 0), (28, 44), (19, 42)])
                                (.leaf [(24, 49), (42, 19), (40, 28), (44, 34), (8, 20), (43, 0), (25, 48)])))
                            (.branch 49
                              (.branch 20
                                (.leaf [(0, 25), (36, 48), (42, 19), (40, 28)])
                                (.branch 19
                                  (.leaf [(8, 39), (47, 48), (25, 0), (36, 43)])
                                  (.branch 48
                                    (.leaf [(0, 43), (8, 39), (40, 28)])
                                    (.leaf [(8, 39), (25, 0), (36, 43), (44, 28), (40, 47)]))))
                              (.branch 19
                                (.branch 20
                                  (.leaf [(0, 25), (21, 28), (22, 48), (24, 36)])
                                  (.leaf [(21, 28), (39, 8), (34, 41), (0, 25), (22, 43), (24, 36), (47, 48)]))
                                (.branch 20
                                  (.leaf [(24, 36), (34, 44), (38, 26), (0, 25), (42, 21), (28, 40), (22, 48)])
                                  (.branch 48
                                    (.leaf [(38, 26), (0, 43), (39, 8), (40, 28), (21, 42), (41, 34)])
                                    (.leaf [(25, 0), (26, 38), (39, 8), (41, 34), (42, 21), (44, 28), (22, 40), (43, 36), (24, 47)])))))))))))))))))
    (.branch 7
      (.branch 39
        (.branch 18
          (.leaf [(15, 40), (20, 37), (50, 19), (26, 29), (31, 21), (9, 35), (24, 17)])
          (.branch 19
            (.leaf [(11, 37), (21, 49), (15, 41), (20, 43), (25, 48), (29, 17)])
            (.branch 17
              (.leaf [(11, 37), (25, 50), (26, 49), (15, 41), (20, 45), (31, 21)])
              (.branch 37
                (.leaf [(26, 29), (31, 21), (9, 35), (24, 45), (40, 15), (43, 50)])
                (.branch 15
                  (.leaf [(26, 29), (31, 21), (9, 35), (24, 45), (20, 43), (48, 25)])
                  (.branch 21
                    (.leaf [(11, 40), (24, 35), (26, 29), (41, 20), (43, 50)])
                    (.branch 20
                      (.leaf [(9, 35), (11, 40), (24, 49), (26, 29), (48, 25)])
                      (.branch 24
                        (.leaf [(11, 40), (26, 29), (43, 50), (25, 48)])
                        (.leaf [(9, 35), (11, 40), (43, 50), (25, 48), (45, 29), (26, 49)])))))))))
        (.branch 19
          (.branch 20
            (.branch 49
              (.leaf [(25, 48), (29, 17)])
              (.branch 17
                (.leaf [(23, 11), (18, 25)])
                (.leaf [(21, 14), (24, 35), (29, 23), (11, 18), (25, 48)])))
            (.branch 18
              (.branch 14
                (.leaf [(15, 27), (24, 51), (29, 23)])
                (.leaf [(10, 37), (15, 27), (21, 51), (23, 29), (17, 24), (35, 48)]))
              (.branch 37
                (.leaf [(21, 51), (43, 17), (24, 35), (8, 29), (15, 27), (41, 23)])
                (.branch 17
                  (.leaf [(10, 41), (13, 25), (27, 15), (8, 35), (11, 23), (49, 21)])
                  (.branch 23
                    (.leaf [(13, 25), (16, 43), (27, 15), (8, 35), (14, 21)])
                    (.leaf [(10, 41), (11, 51), (13, 25), (16, 43), (29, 8), (14, 21), (15, 27), (48, 35), (24, 49)]))))))
          (.branch 20
            (.branch 17
              (.leaf [(10, 9), (15, 49), (26, 16), (31, 21), (12, 35), (11, 18), (23, 50)])
              (.branch 23
                (.leaf [(10, 9), (15, 40), (18, 25), (24, 35), (12, 21), (14, 26)])
                (.branch 21
                  (.branch 18
                    (.leaf [(15, 40), (16, 26), (24, 35)])
                    (.leaf [(11, 40), (15, 44), (16, 26), (24, 35), (48, 25)]))
                  (.branch 35
                    (.leaf [(29, 26), (16, 31), (50, 25), (11, 40), (15, 44)])
                    (.branch 18
                      (.leaf [(10, 9), (15, 40), (29, 26), (14, 50), (16, 31)])
                      (.leaf [(10, 9), (11, 40), (24, 49), (15, 44), (29, 26), (14, 50), (16, 31), (25, 48)]))))))
            (.branch 17
              (.branch 16
                (.leaf [(13, 25), (12, 35), (8, 15), (27, 50), (18, 11), (23, 49), (21, 51)])
                (.branch 18
                  (.leaf [(15, 27), (23, 50), (26, 51), (31, 21), (9, 10), (35, 12)])
                  (.branch 21
                    (.leaf [(13, 25), (35, 8), (10, 37), (11, 23), (41, 15)])
                    (.branch 37
                      (.leaf [(9, 35), (26, 51), (31, 8), (15, 27), (41, 23)])
                      (.branch 15
                        (.leaf [(10, 9), (12, 35), (13, 25), (26, 51), (11, 23)])
                        (.leaf [(13, 25), (27, 50), (31, 8), (9, 10), (35, 12), (41, 23), (11, 51), (26, 49)]))))))
              (.branch 18
                (.branch 14
                  (.leaf [(10, 9), (13, 40), (16, 31), (24, 51), (29, 23), (46, 15), (27, 48)])
                  (.branch 9
                    (.leaf [(12, 37), (13, 40), (24, 51), (26, 29), (46, 15), (23, 48), (27, 50)])
                    (.branch 12
                      (.leaf [(13, 40), (24, 51), (31, 16), (26, 29), (46, 15), (23, 48), (27, 50)])
                      (.leaf [(10, 37), (13, 40), (46, 15), (16, 31), (21, 51), (24, 35), (26, 29), (23, 48), (27, 50)]))))
                (.branch 37
                  (.branch 15
                    (.leaf [(31, 21), (9, 35), (43, 50), (48, 23), (24, 45), (29, 26)])
                    (.branch 21
                      (.leaf [(13, 40), (24, 35), (8, 29), (41, 23), (43, 50), (27, 48)])
                      (.branch 23
                        (.leaf [(9, 35), (8, 31), (13, 40), (26, 51), (24, 45)])
                        (.branch 35
                          (.leaf [(13, 40), (27, 50), (45, 29), (26, 51)])
                          (.branch 29
                            (.leaf [(13, 40), (24, 51), (43, 50), (27, 48)])
                            (.leaf [(8, 31), (13, 40), (26, 51), (24, 45), (43, 50), (27, 48)]))))))
                  (.branch 15
                    (.branch 21
                      (.leaf [(11, 23), (13, 25), (24, 35), (29, 26), (16, 43)])
                      (.branch 16
                        (.leaf [(12, 35), (13, 25), (14, 50), (24, 51), (11, 23)])
                        (.branch 35
                          (.leaf [(13, 25), (43, 50), (45, 29), (23, 11)])
                          (.leaf [(9, 10), (12, 43), (13, 25), (48, 23), (11, 51), (24, 45), (29, 26), (14, 50)]))))
                    (.branch 21
                      (.branch 23
                        (.leaf [(8, 35), (26, 16), (40, 13), (25, 46)])
                        (.branch 25
                          (.leaf [(10, 41), (11, 40), (24, 35), (8, 29), (26, 16)])
                          (.leaf [(10, 41), (13, 40), (11, 46), (24, 35), (8, 29), (26, 16), (43, 50), (27, 48)])))
                      (.branch 23
                        (.branch 16
                          (.leaf [(8, 35), (24, 51), (40, 13), (25, 46)])
                          (.leaf [(10, 9), (31, 8), (40, 13), (43, 12), (45, 24), (35, 14), (26, 51), (25, 46)]))
                        (.branch 16
                          (.branch 25
                            (.leaf [(11, 40), (12, 35), (8, 29), (24, 49)])
                            (.leaf [(12, 35), (8, 29), (13, 40), (14, 50), (27, 48), (44, 51), (11, 46), (24, 49)]))
                          (.branch 35
                            (.branch 25
                              (.leaf [(10, 41), (11, 40), (45, 29), (26, 49)])
                              (.leaf [(10, 41), (13, 40), (27, 50), (44, 51), (11, 46), (45, 29), (26, 49)]))
                            (.branch 25
                              (.branch 26
                                (.leaf [(8, 31), (9, 10), (11, 40), (24, 45), (41, 12)])
                                (.leaf [(9, 10), (11, 40), (14, 41), (12, 43), (31, 8), (29, 45), (24, 49)]))
                              (.branch 26
                                (.leaf [(8, 31), (9, 10), (13, 40), (11, 46), (24, 45), (41, 12), (43, 50), (27, 48)])
                                (.branch 11
                                  (.branch 41
                                    (.leaf [(31, 8), (29, 45), (24, 49), (43, 50), (27, 48)])
                                    (.leaf [(9, 10), (12, 43), (14, 50), (27, 48), (31, 8), (29, 45), (24, 49)]))
                                  (.branch 24
                                    (.branch 41
                                      (.leaf [(13, 40), (29, 8), (43, 50), (27, 48)])
                                      (.leaf [(9, 10), (12, 43), (13, 40), (14, 50), (27, 48), (29, 8)]))
                                    (.branch 41
                                      (.leaf [(13, 40), (31, 8), (29, 45), (43, 50), (27, 48), (44, 51)])
                                      (.leaf [(9, 10), (12, 43), (13, 40), (14, 50), (27, 48), (31, 8), (29, 45), (44, 51)])))))))))))))))))
      (.branch 20
        (.branch 9
          (.branch 23
            (.branch 40
              (.leaf [(14, 26)])
              (.branch 17
                (.leaf [(18, 25), (26, 33)])
                (.leaf [(14, 26), (15, 42), (18, 25), (24, 33)])))
            (.branch 17
              (.leaf [(11, 18), (12, 39), (15, 49), (28, 50), (25, 0), (26, 33)])
              (.branch 26
                (.branch 40
                  (.leaf [(12, 39), (44, 18), (48, 25)])
                  (.leaf [(12, 39), (22, 48), (11, 42), (15, 44), (18, 25), (28, 50)]))
                (.branch 40
                  (.leaf [(12, 39), (14, 50), (24, 49), (31, 0), (44, 18), (25, 48)])
                  (.branch 18
                    (.leaf [(0, 31), (12, 39), (14, 50), (15, 42), (22, 48), (24, 33)])
                    (.leaf [(11, 42), (12, 39), (14, 50), (29, 28), (31, 0), (25, 48), (22, 49), (15, 44), (24, 33)]))))))
          (.branch 23
            (.branch 42
              (.branch 26
                (.leaf [(18, 25), (22, 40), (24, 36)])
                (.leaf [(12, 38), (14, 36), (18, 25), (22, 40), (24, 33)]))
              (.branch 40
                (.leaf [(18, 25), (16, 26), (24, 36), (14, 35), (12, 21), (31, 38)])
                (.branch 14
                  (.leaf [(15, 38), (12, 19), (18, 25), (22, 10), (24, 33), (28, 16)])
                  (.branch 38
                    (.leaf [(16, 28), (18, 25), (21, 33), (10, 22), (35, 24)])
                    (.branch 21
                      (.leaf [(10, 22), (15, 36), (16, 26), (17, 24), (18, 25)])
                      (.leaf [(15, 36), (17, 24), (18, 25), (22, 10), (33, 26), (12, 19), (31, 16), (28, 35)]))))))
            (.branch 17
              (.branch 49
                (.leaf [(11, 36), (33, 10), (25, 0), (31, 16), (39, 12), (19, 50), (28, 35)])
                (.branch 0
                  (.leaf [(15, 36), (30, 18), (11, 34), (33, 21), (12, 19), (39, 16), (28, 50)])
                  (.branch 12
                    (.leaf [(15, 36), (22, 10), (30, 18), (11, 34), (25, 50), (28, 16), (26, 33)])
                    (.branch 16
                      (.leaf [(15, 36), (19, 50), (21, 33), (10, 22), (25, 18), (11, 34)])
                      (.branch 10
                        (.leaf [(15, 36), (26, 19), (30, 18), (11, 34), (25, 50), (31, 21)])
                        (.branch 11
                          (.branch 19
                            (.leaf [(33, 21), (28, 35)])
                            (.leaf [(25, 50), (26, 33), (31, 21), (28, 35)]))
                          (.branch 19
                            (.leaf [(15, 36), (25, 18), (33, 21), (28, 35)])
                            (.leaf [(15, 36), (26, 33), (30, 18), (25, 50), (31, 21), (28, 35)]))))))))
              (.branch 26
                (.branch 11
                  (.leaf [(15, 44), (24, 35), (31, 21), (12, 39), (10, 22), (28, 50), (25, 48)])
                  (.branch 28
                    (.leaf [(12, 39), (24, 36), (15, 42), (10, 22), (30, 18), (25, 48)])
                    (.branch 15
                      (.leaf [(24, 35), (30, 18), (31, 21), (12, 39), (10, 22), (48, 25)])
                      (.branch 35
                        (.leaf [(21, 31), (30, 18), (25, 50), (34, 44), (39, 10)])
                        (.leaf [(24, 36), (30, 18), (31, 21), (12, 39), (34, 44), (40, 22), (10, 42), (48, 25)])))))
                (.branch 21
                  (.branch 11
                    (.branch 0
                      (.leaf [(15, 44), (16, 39), (19, 50), (22, 48)])
                      (.leaf [(15, 44), (16, 39), (10, 22), (19, 50), (24, 35), (25, 48)]))
                    (.branch 15
                      (.branch 25
                        (.leaf [(16, 39), (10, 22), (24, 35)])
                        (.leaf [(16, 39), (18, 30), (19, 50), (24, 35), (0, 10), (22, 48)]))
                      (.branch 25
                        (.leaf [(16, 39), (10, 22), (29, 36), (24, 35), (34, 44), (19, 40)])
                        (.leaf [(16, 39), (29, 36), (24, 35), (0, 10), (30, 18), (34, 44), (38, 50), (19, 40), (22, 48)]))))
                  (.branch 35
                    (.branch 11
                      (.leaf [(25, 50), (33, 10), (22, 49), (15, 44), (19, 31), (16, 39)])
                      (.branch 15
                        (.leaf [(22, 10), (30, 18), (25, 50), (19, 31), (16, 39)])
                        (.leaf [(29, 36), (30, 18), (25, 50), (38, 31), (16, 39), (10, 33), (19, 40), (22, 49), (34, 44)])))
                    (.branch 11
                      (.branch 10
                        (.leaf [(12, 19), (14, 50), (24, 49), (15, 44), (25, 48), (29, 28), (16, 31)])
                        (.branch 19
                          (.leaf [(0, 25), (14, 39), (15, 49), (16, 28), (22, 48), (24, 33)])
                          (.branch 28
                            (.leaf [(12, 39), (15, 49), (22, 48), (24, 33), (25, 0)])
                            (.branch 25
                              (.leaf [(12, 39), (16, 31), (22, 49), (15, 44), (24, 33)])
                              (.branch 39
                                (.leaf [(0, 31), (44, 15), (22, 48), (33, 24)])
                                (.branch 49
                                  (.leaf [(0, 31), (14, 50), (33, 48)])
                                  (.leaf [(0, 31), (14, 50), (15, 44), (22, 48), (24, 33)])))))))
                      (.branch 15
                        (.branch 10
                          (.leaf [(12, 19), (14, 50), (29, 28), (16, 31), (30, 18), (25, 48)])
                          (.branch 25
                            (.leaf [(14, 39), (12, 19), (24, 33), (29, 28), (16, 31)])
                            (.leaf [(0, 31), (18, 30), (22, 48), (24, 33), (29, 28), (16, 39), (12, 19), (14, 50)])))
                        (.branch 19
                          (.branch 10
                            (.leaf [(14, 36), (16, 28), (24, 49), (30, 18), (25, 48)])
                            (.leaf [(0, 25), (30, 18), (34, 49), (22, 48), (33, 24), (14, 36), (29, 28), (16, 39)]))
                          (.branch 10
                            (.leaf [(12, 38), (30, 18), (31, 16), (40, 28), (29, 36), (14, 50), (24, 49), (25, 48), (34, 44)])
                            (.branch 28
                              (.leaf [(30, 18), (34, 49), (22, 48), (25, 0), (31, 38), (12, 39), (14, 36), (24, 33)])
                              (.branch 18
                                (.branch 36
                                  (.leaf [(0, 31), (22, 40), (42, 16), (39, 12)])
                                  (.branch 16
                                    (.leaf [(12, 38), (14, 50), (24, 33), (40, 22)])
                                    (.branch 33
                                      (.leaf [(0, 31), (12, 38), (39, 14)])
                                      (.branch 38
                                        (.leaf [(14, 39), (40, 22)])
                                        (.leaf [(0, 31), (12, 39), (14, 50), (40, 22)])))))
                                (.branch 36
                                  (.leaf [(33, 40), (22, 49), (34, 44), (42, 16), (39, 12), (0, 25), (31, 38)])
                                  (.branch 16
                                    (.leaf [(0, 25), (12, 38), (14, 50), (44, 34), (24, 49), (22, 40), (33, 48)])
                                    (.branch 22
                                      (.leaf [(24, 33), (34, 44), (0, 25), (31, 38), (12, 39), (14, 50)])
                                      (.branch 25
                                        (.leaf [(14, 39), (12, 38), (40, 33), (24, 49), (34, 44)])
                                        (.branch 33
                                          (.leaf [(0, 31), (44, 34), (12, 38), (39, 14)])
                                          (.branch 38
                                            (.leaf [(14, 39), (24, 49), (34, 44)])
                                            (.leaf [(0, 31), (12, 39), (14, 50), (24, 49), (34, 44)])))))))))))))))))))
        (.branch 39
          (.branch 18
            (.branch 9
              (.leaf [(31, 0), (50, 28), (15, 42), (22, 40), (24, 17), (29, 26), (33, 48)])
              (.branch 17
                (.branch 0
                  (.leaf [(15, 36), (19, 50), (28, 21)])
                  (.leaf [(15, 36), (35, 28), (50, 19), (26, 33), (21, 31)]))
                (.branch 19
                  (.leaf [(0, 35), (22, 48), (38, 15), (21, 28), (29, 36), (24, 33)])
                  (.branch 28
                    (.leaf [(22, 48), (42, 15), (36, 24), (33, 26), (0, 31)])
                    (.branch 33
                      (.leaf [(29, 36), (50, 38), (15, 42), (31, 0)])
                      (.branch 15
                        (.leaf [(21, 31), (22, 48), (24, 35), (0, 26)])
                        (.branch 35
                          (.leaf [(21, 31), (22, 40), (36, 29)])
                          (.leaf [(24, 36), (29, 26), (0, 31), (21, 42), (38, 50), (40, 22)]))))))))
            (.branch 17
              (.branch 9
                (.leaf [(11, 37), (28, 50), (25, 0), (31, 47), (33, 26), (41, 15), (45, 22)])
                (.branch 49
                  (.branch 0
                    (.leaf [(11, 36), (19, 50)])
                    (.leaf [(11, 36), (25, 50), (28, 35), (45, 19), (31, 47)]))
                  (.branch 0
                    (.branch 11
                      (.leaf [(15, 41), (19, 50), (28, 21)])
                      (.leaf [(19, 50), (28, 21), (30, 37), (34, 41), (15, 36)]))
                    (.branch 19
                      (.branch 11
                        (.leaf [(15, 41), (33, 21), (28, 35)])
                        (.leaf [(25, 37), (33, 21), (28, 35), (34, 41), (15, 36)]))
                      (.branch 21
                        (.branch 11
                          (.leaf [(15, 41), (25, 50)])
                          (.leaf [(30, 37), (25, 50), (34, 41), (15, 36)]))
                        (.leaf [(22, 45), (26, 33), (30, 37), (25, 50), (28, 35), (31, 47), (11, 34), (36, 15)]))))))
              (.branch 19
                (.branch 36
                  (.leaf [(22, 49), (30, 37), (25, 0), (33, 21), (28, 35), (34, 41)])
                  (.branch 49
                    (.leaf [(11, 38), (25, 0), (43, 33), (28, 29), (35, 48)])
                    (.branch 48
                      (.leaf [(0, 43), (21, 28), (30, 37), (11, 34), (38, 15)])
                      (.branch 0
                        (.leaf [(30, 37), (11, 34), (38, 15), (21, 28), (29, 47), (24, 33)])
                        (.branch 11
                          (.leaf [(15, 41), (22, 43), (21, 33), (24, 35), (28, 29)])
                          (.leaf [(22, 43), (25, 37), (34, 41), (15, 38), (21, 33), (24, 35), (28, 29)]))))))
                (.branch 15
                  (.branch 0
                    (.leaf [(22, 48), (11, 34), (37, 30), (9, 21), (33, 24), (28, 29)])
                    (.branch 21
                      (.leaf [(26, 29), (30, 37), (11, 34), (22, 43), (24, 35), (25, 48)])
                      (.branch 47
                        (.leaf [(25, 37), (11, 34), (26, 33), (28, 35), (9, 30)])
                        (.branch 33
                          (.leaf [(22, 45), (29, 28), (35, 9), (30, 37), (11, 34)])
                          (.leaf [(26, 29), (11, 34), (9, 30), (37, 25), (24, 45), (22, 43), (48, 35), (28, 50)])))))
                  (.branch 21
                    (.branch 11
                      (.branch 0
                        (.leaf [(22, 48), (24, 47)])
                        (.leaf [(26, 29), (22, 43), (24, 35), (25, 48), (47, 50)]))
                      (.branch 47
                        (.leaf [(22, 43), (30, 37), (25, 0), (26, 38), (41, 34)])
                        (.branch 0
                          (.leaf [(24, 36), (30, 37), (38, 50), (40, 22), (41, 34)])
                          (.leaf [(30, 37), (40, 22), (41, 34), (24, 35), (25, 48), (26, 29), (36, 43), (38, 50)]))))
                    (.branch 0
                      (.branch 11
                        (.leaf [(9, 30), (44, 28), (29, 47), (22, 48), (33, 24)])
                        (.branch 47
                          (.leaf [(22, 49), (28, 44), (36, 9), (30, 37), (34, 41)])
                          (.branch 9
                            (.leaf [(29, 28), (44, 37), (24, 49), (22, 40), (33, 48)])
                            (.leaf [(30, 37), (38, 50), (41, 34), (44, 28), (29, 36), (24, 49), (22, 40), (33, 48)]))))
                      (.branch 11
                        (.branch 24
                          (.leaf [(9, 30), (26, 29), (44, 28), (22, 43), (48, 25)])
                          (.branch 48
                            (.leaf [(9, 30), (43, 50), (44, 28), (45, 29)])
                            (.branch 28
                              (.leaf [(9, 30), (31, 47), (45, 22), (43, 33)])
                              (.branch 22
                                (.leaf [(25, 50), (30, 9), (31, 47), (29, 26)])
                                (.leaf [(25, 50), (30, 9), (31, 47), (43, 33), (45, 29), (26, 49)])))))
                        (.branch 24
                          (.branch 28
                            (.leaf [(26, 38), (41, 34), (9, 30), (37, 25), (43, 22)])
                            (.leaf [(29, 26), (31, 38), (40, 22), (41, 34), (9, 30), (43, 50), (44, 37), (25, 48)]))
                          (.branch 48
                            (.leaf [(31, 38), (40, 28), (41, 34), (9, 30), (43, 50), (44, 37), (45, 29), (26, 49)])
                            (.branch 9
                              (.branch 22
                                (.leaf [(31, 47), (33, 26), (29, 28), (44, 37)])
                                (.leaf [(31, 47), (45, 29), (25, 37), (44, 28), (40, 33), (26, 49), (43, 50)]))
                              (.branch 28
                                (.leaf [(25, 37), (36, 43), (33, 26), (41, 34), (47, 31), (38, 45), (22, 49)])
                                (.branch 22
                                  (.leaf [(30, 37), (25, 50), (33, 26), (35, 42), (36, 29), (38, 31), (41, 34)])
                                  (.branch 26
                                    (.leaf [(30, 37), (25, 50), (31, 47), (35, 42), (36, 43), (41, 34)])
                                    (.branch 37
                                      (.leaf [(34, 41), (35, 42), (31, 38), (45, 29), (36, 43)])
                                      (.branch 47
                                        (.leaf [(33, 43), (35, 42), (38, 45), (41, 34)])
                                        (.leaf [(25, 50), (31, 38), (35, 42), (40, 33), (41, 34), (43, 36), (29, 45)]))))))))))))))))
          (.branch 9
            (.branch 17
              (.branch 18
                (.leaf [(12, 37), (15, 27), (22, 51), (28, 50), (23, 0), (26, 33)])
                (.branch 0
                  (.leaf [(28, 50), (33, 8), (47, 12), (41, 15), (11, 37), (49, 22)])
                  (.branch 49
                    (.leaf [(11, 51), (13, 25), (27, 50), (33, 8), (31, 47), (12, 41)])
                    (.branch 50
                      (.leaf [(31, 8), (15, 41), (12, 37), (11, 51), (22, 45)])
                      (.branch 51
                        (.leaf [(23, 41), (27, 15), (33, 8), (31, 47), (12, 37)])
                        (.leaf [(13, 25), (22, 45), (26, 33), (27, 15), (8, 31), (47, 12), (37, 11), (23, 41)]))))))
              (.branch 18
                (.branch 26
                  (.branch 15
                    (.leaf [(12, 37), (22, 48), (23, 50)])
                    (.leaf [(12, 37), (42, 13), (46, 28), (40, 22), (23, 48), (27, 50)]))
                  (.branch 40
                    (.leaf [(12, 37), (14, 50), (24, 51), (29, 23), (31, 0), (27, 48)])
                    (.branch 23
                      (.leaf [(12, 37), (13, 42), (22, 51), (24, 33), (27, 15), (28, 46)])
                      (.leaf [(12, 37), (13, 42), (14, 50), (29, 28), (31, 0), (46, 15), (27, 48), (22, 51), (24, 33)]))))
                (.branch 15
                  (.branch 0
                    (.leaf [(11, 37), (12, 47), (14, 50), (28, 29), (22, 48), (33, 24)])
                    (.branch 47
                      (.leaf [(13, 25), (23, 11), (37, 14), (45, 22), (43, 33)])
                      (.branch 25
                        (.leaf [(11, 23), (12, 43), (14, 26), (22, 45), (24, 33)])
                        (.branch 22
                          (.leaf [(12, 37), (11, 23), (24, 33), (14, 26), (29, 28)])
                          (.branch 23
                            (.leaf [(45, 24), (51, 26), (14, 37), (12, 43)])
                            (.leaf [(48, 33), (11, 37), (12, 43), (14, 50), (28, 29), (26, 51), (24, 45)]))))))
                  (.branch 23
                    (.branch 33
                      (.leaf [(14, 37), (12, 47), (28, 46), (42, 13), (25, 51), (22, 45)])
                      (.branch 22
                        (.leaf [(8, 31), (24, 47), (12, 37), (14, 26), (28, 46), (25, 13)])
                        (.branch 25
                          (.leaf [(8, 31), (14, 26), (28, 40), (43, 12), (45, 24)])
                          (.leaf [(8, 31), (42, 13), (43, 12), (37, 14), (26, 51), (45, 24), (46, 28), (40, 47)]))))
                    (.branch 25
                      (.branch 29
                        (.branch 22
                          (.leaf [(11, 42), (12, 41), (24, 33)])
                          (.leaf [(14, 41), (12, 43), (42, 11), (40, 33), (24, 49)]))
                        (.branch 33
                          (.leaf [(11, 42), (14, 41), (12, 47), (28, 44), (45, 22)])
                          (.branch 22
                            (.leaf [(8, 31), (11, 42), (24, 47), (12, 41), (14, 26)])
                            (.leaf [(8, 31), (42, 11), (43, 12), (41, 14), (26, 49), (44, 28), (40, 47), (24, 45)]))))
                      (.branch 47
                        (.branch 26
                          (.branch 11
                            (.leaf [(28, 44), (43, 22)])
                            (.leaf [(13, 42), (37, 44), (28, 46), (43, 22)]))
                          (.branch 11
                            (.leaf [(8, 33), (14, 41), (27, 0), (28, 44), (43, 22)])
                            (.leaf [(8, 33), (13, 42), (27, 0), (41, 14), (43, 22), (46, 28), (49, 37), (44, 51)])))
                        (.branch 22
                          (.branch 14
                            (.leaf [(13, 42), (11, 46), (24, 33), (27, 0), (31, 8), (29, 28)])
                            (.leaf [(13, 42), (24, 33), (41, 12), (8, 31), (0, 26), (27, 50), (29, 28), (44, 37), (11, 46)]))
                          (.branch 26
                            (.leaf [(8, 31), (24, 45), (41, 12), (43, 50), (27, 48), (13, 42), (37, 44), (11, 40), (28, 46)])
                            (.branch 11
                              (.branch 0
                                (.leaf [(12, 41), (14, 50), (44, 28), (29, 8), (48, 33)])
                                (.leaf [(31, 8), (44, 28), (29, 45), (49, 24), (12, 41), (14, 50), (27, 48), (33, 43)]))
                              (.branch 28
                                (.leaf [(13, 42), (51, 24), (45, 0), (27, 48), (31, 8), (33, 43), (49, 37), (12, 41)])
                                (.branch 33
                                  (.leaf [(13, 42), (29, 45), (31, 0), (27, 50), (49, 37), (12, 41), (44, 51)])
                                  (.branch 0
                                    (.branch 37
                                      (.leaf [(8, 29), (24, 51), (40, 13)])
                                      (.leaf [(8, 29), (12, 41), (14, 50), (40, 13), (44, 51), (24, 49)]))
                                    (.branch 37
                                      (.leaf [(31, 8), (29, 45), (24, 51), (40, 13), (43, 50), (27, 48)])
                                      (.branch 24
                                        (.branch 50
                                          (.leaf [(12, 41), (29, 8), (40, 13)])
                                          (.leaf [(14, 41), (12, 43), (27, 48), (29, 8), (40, 13)]))
                                        (.branch 50
                                          (.leaf [(12, 41), (31, 8), (29, 45), (40, 13), (44, 51)])
                                          (.leaf [(14, 41), (12, 43), (27, 48), (31, 8), (29, 45), (40, 13), (44, 51)]))))))))))))))))
            (.branch 11
              (.branch 0
                (.branch 17
                  (.branch 12
                    (.leaf [(13, 30), (16, 28), (22, 49), (15, 8)])
                    (.branch 15
                      (.leaf [(13, 30), (16, 28), (19, 50), (21, 33)])
                      (.leaf [(8, 33), (13, 30), (19, 50), (22, 49), (21, 28), (16, 41)])))
                  (.branch 21
                    (.leaf [(13, 30), (16, 41), (22, 48), (24, 47), (29, 8), (15, 44), (19, 50)])
                    (.branch 47
                      (.leaf [(13, 30), (14, 41), (16, 28), (19, 44), (22, 49), (15, 8)])
                      (.branch 15
                        (.leaf [(12, 19), (13, 30), (14, 50), (16, 28), (22, 48), (24, 33)])
                        (.branch 28
                          (.leaf [(8, 33), (13, 30), (14, 41), (12, 19), (24, 49)])
                          (.branch 19
                            (.leaf [(13, 30), (14, 41), (29, 8), (22, 48), (33, 24)])
                            (.branch 33
                              (.leaf [(12, 41), (13, 30), (14, 50), (22, 49)])
                              (.leaf [(8, 29), (12, 41), (13, 30), (14, 50), (24, 49), (22, 48)]))))))))
                (.branch 21
                  (.branch 48
                    (.branch 15
                      (.leaf [(13, 30), (29, 26), (16, 43), (19, 50)])
                      (.leaf [(8, 29), (10, 41), (13, 30), (44, 19), (26, 16), (43, 50)]))
                    (.branch 50
                      (.leaf [(13, 30), (22, 10), (16, 26), (41, 15), (44, 17), (24, 35), (8, 29)])
                      (.branch 15
                        (.leaf [(19, 26), (16, 43), (22, 10), (30, 13), (25, 32), (35, 24), (17, 29)])
                        (.branch 17
                          (.leaf [(8, 35), (19, 26), (16, 41), (22, 10), (30, 13), (25, 32)])
                          (.branch 10
                            (.leaf [(24, 35), (8, 29), (30, 13), (25, 32), (43, 16), (26, 19)])
                            (.leaf [(22, 43), (30, 13), (25, 32), (41, 16), (44, 19), (26, 29), (8, 35), (24, 47)]))))))
                  (.branch 47
                    (.branch 15
                      (.leaf [(30, 13), (25, 32), (17, 14), (35, 28), (19, 26), (33, 43), (16, 45)])
                      (.branch 16
                        (.leaf [(19, 44), (17, 14), (22, 49), (30, 13), (25, 32), (33, 8)])
                        (.branch 14
                          (.leaf [(8, 33), (28, 44), (19, 45), (30, 13), (25, 32), (43, 22)])
                          (.branch 19
                            (.leaf [(17, 43), (22, 49), (28, 35), (8, 33), (30, 13), (25, 32)])
                            (.branch 22
                              (.leaf [(17, 44), (26, 33), (8, 35), (30, 13), (25, 32)])
                              (.branch 33
                                (.leaf [(17, 44), (28, 35), (30, 13), (25, 32)])
                                (.leaf [(8, 35), (26, 49), (28, 44), (17, 43), (30, 13), (25, 32)])))))))
                    (.branch 16
                      (.branch 48
                        (.leaf [(12, 19), (13, 30), (14, 50), (24, 49), (29, 8), (15, 44)])
                        (.branch 8
                          (.leaf [(10, 22), (12, 19), (27, 50), (14, 17), (24, 49), (30, 13), (25, 32)])
                          (.branch 17
                            (.leaf [(30, 13), (32, 25), (33, 10), (22, 49), (15, 27), (35, 12)])
                            (.branch 50
                              (.leaf [(12, 35), (13, 30), (44, 15), (10, 22), (33, 24)])
                              (.branch 15
                                (.leaf [(14, 35), (12, 19), (22, 10), (24, 33), (30, 13)])
                                (.branch 24
                                  (.leaf [(10, 22), (12, 19), (30, 13), (25, 32)])
                                  (.leaf [(14, 35), (12, 19), (30, 13), (25, 32), (33, 10), (22, 49)])))))))
                      (.branch 17
                        (.branch 19
                          (.leaf [(27, 15), (28, 35), (8, 33), (30, 13), (25, 32), (41, 10)])
                          (.branch 8
                            (.leaf [(12, 41), (10, 22), (26, 49), (27, 50), (30, 13), (25, 32)])
                            (.branch 10
                              (.leaf [(12, 35), (26, 49), (15, 27), (28, 50), (30, 13), (25, 32)])
                              (.leaf [(30, 13), (32, 25), (33, 26), (45, 22), (49, 15), (27, 50), (28, 35), (12, 41)]))))
                        (.branch 19
                          (.branch 33
                            (.leaf [(22, 49), (27, 15), (29, 28), (30, 13), (25, 32)])
                            (.leaf [(30, 13), (32, 25), (43, 22), (10, 41), (14, 35), (24, 49), (28, 29), (8, 15), (27, 48)]))
                          (.branch 33
                            (.branch 15
                              (.leaf [(12, 35), (14, 50), (22, 45), (28, 29), (30, 13)])
                              (.leaf [(27, 50), (30, 13), (25, 32), (44, 28), (29, 45), (22, 49), (12, 35), (14, 41)]))
                            (.branch 35
                              (.leaf [(30, 13), (32, 25), (44, 15), (27, 50), (41, 10), (43, 22), (45, 29), (26, 49)])
                              (.branch 15
                                (.branch 22
                                  (.leaf [(30, 13), (32, 25), (14, 26), (29, 28)])
                                  (.branch 25
                                    (.leaf [(12, 43), (14, 26), (24, 45)])
                                    (.branch 29
                                      (.leaf [(12, 43), (13, 30), (14, 50)])
                                      (.leaf [(12, 43), (13, 30), (24, 45), (26, 14), (28, 50)]))))
                                (.branch 22
                                  (.leaf [(12, 41), (27, 50), (14, 26), (30, 13), (25, 32), (31, 8), (29, 28)])
                                  (.branch 50
                                    (.branch 29
                                      (.leaf [(10, 41), (13, 30), (24, 49)])
                                      (.leaf [(8, 31), (10, 41), (13, 30), (26, 49), (24, 45)]))
                                    (.leaf [(10, 41), (12, 43), (14, 26), (27, 48), (30, 13), (25, 32), (31, 8), (44, 28), (29, 45), (24, 49)]))))))))))))
              (.branch 15
                (.branch 0
                  (.branch 47
                    (.leaf [(17, 14), (22, 51), (33, 21), (28, 16), (34, 13), (30, 37)])
                    (.branch 21
                      (.leaf [(16, 37), (18, 30), (13, 34), (19, 50), (22, 48), (24, 17)])
                      (.branch 17
                        (.leaf [(18, 30), (13, 34), (22, 51), (12, 19), (37, 16), (28, 50)])
                        (.branch 30
                          (.leaf [(12, 19), (14, 50), (16, 28), (22, 48), (24, 33)])
                          (.branch 28
                            (.leaf [(13, 34), (14, 37), (12, 19), (22, 48), (33, 24)])
                            (.branch 37
                              (.leaf [(13, 34), (19, 50), (22, 48), (33, 24)])
                              (.branch 19
                                (.branch 22
                                  (.leaf [(13, 34), (24, 33)])
                                  (.leaf [(13, 34), (48, 33), (24, 51)]))
                                (.branch 22
                                  (.leaf [(13, 34), (14, 50), (24, 33)])
                                  (.leaf [(13, 34), (14, 50), (48, 33), (24, 51)])))))))))
                  (.branch 47
                    (.branch 14
                      (.leaf [(19, 45), (23, 30), (28, 16), (32, 25), (13, 34), (33, 43)])
                      (.branch 16
                        (.leaf [(22, 51), (21, 33), (23, 30), (32, 25), (13, 34)])
                        (.branch 51
                          (.leaf [(13, 34), (17, 43), (19, 45), (28, 35)])
                          (.leaf [(17, 43), (22, 45), (19, 26), (23, 30), (32, 25), (13, 34), (33, 21), (28, 35)]))))
                    (.branch 21
                      (.branch 25
                        (.leaf [(10, 22), (19, 26), (16, 43), (30, 23), (29, 17)])
                        (.branch 43
                          (.leaf [(10, 37), (19, 26), (24, 35), (29, 23), (30, 13)])
                          (.branch 23
                            (.leaf [(13, 34), (17, 24), (19, 26), (16, 37), (10, 22)])
                            (.leaf [(18, 30), (13, 34), (50, 19), (10, 22), (37, 16), (26, 29), (17, 24), (35, 48)]))))
                      (.branch 25
                        (.branch 16
                          (.leaf [(19, 12), (22, 10), (30, 23), (29, 17), (14, 35)])
                          (.branch 29
                            (.leaf [(14, 35), (24, 33), (10, 22), (31, 19)])
                            (.leaf [(23, 30), (28, 35), (31, 19), (12, 43), (10, 22), (45, 24), (17, 14), (26, 33)])))
                        (.branch 43
                          (.branch 26
                            (.leaf [(10, 37), (28, 35), (24, 45), (34, 13), (30, 23)])
                            (.leaf [(10, 37), (14, 35), (28, 29), (31, 19), (34, 13), (45, 24), (48, 23), (30, 51)]))
                          (.branch 26
                            (.branch 30
                              (.leaf [(10, 22), (12, 35), (28, 50), (45, 24), (17, 48)])
                              (.branch 35
                                (.leaf [(13, 34), (18, 45), (22, 10), (23, 50)])
                                (.leaf [(12, 37), (10, 22), (13, 34), (18, 45), (24, 17), (28, 50), (23, 48)])))
                            (.branch 45
                              (.branch 14
                                (.leaf [(10, 33), (34, 13), (48, 23), (30, 51)])
                                (.leaf [(17, 48), (33, 10), (34, 13), (51, 30), (23, 50), (28, 35), (12, 37)]))
                              (.branch 30
                                (.branch 35
                                  (.leaf [(16, 31), (17, 29), (19, 50)])
                                  (.leaf [(12, 19), (31, 16), (10, 22), (14, 50), (28, 29), (17, 24), (33, 48)]))
                                (.branch 35
                                  (.leaf [(13, 34), (17, 29), (23, 50), (19, 31), (16, 37), (33, 10), (22, 51)])
                                  (.branch 17
                                    (.leaf [(13, 34), (23, 50), (28, 16), (31, 19), (12, 37), (33, 10), (22, 51)])
                                    (.branch 37
                                      (.leaf [(13, 34), (31, 19), (22, 51), (24, 33), (48, 23), (29, 28)])
                                      (.branch 50
                                        (.leaf [(13, 34), (16, 31), (10, 22), (48, 33), (24, 51)])
                                        (.branch 22
                                          (.leaf [(12, 19), (13, 34), (23, 29), (24, 33), (28, 16)])
                                          (.leaf [(10, 33), (12, 19), (13, 34), (24, 51), (31, 16), (28, 29), (23, 48)]))))))))))))))
                (.branch 17
                  (.branch 0
                    (.branch 12
                      (.leaf [(16, 28), (33, 8), (36, 13), (34, 49), (18, 30), (22, 51)])
                      (.branch 18
                        (.leaf [(19, 50), (22, 51), (33, 21), (28, 16), (34, 13)])
                        (.branch 21
                          (.leaf [(8, 34), (19, 50), (36, 13), (30, 37), (16, 41)])
                          (.branch 34
                            (.leaf [(19, 50), (22, 51), (28, 16), (30, 37)])
                            (.branch 16
                              (.leaf [(8, 33), (19, 50), (36, 13), (30, 51)])
                              (.branch 30
                                (.leaf [(8, 33), (19, 50), (22, 49)])
                                (.leaf [(8, 33), (13, 36), (19, 50), (37, 49), (22, 51)])))))))
                    (.branch 18
                      (.branch 21
                        (.leaf [(22, 10), (23, 50), (19, 26), (16, 37), (27, 34), (13, 36)])
                        (.branch 16
                          (.leaf [(23, 50), (19, 12), (27, 34), (13, 36), (33, 10), (22, 51)])
                          (.branch 19
                            (.leaf [(27, 34), (13, 36), (28, 35), (33, 10), (22, 51)])
                            (.branch 10
                              (.leaf [(12, 35), (23, 50), (26, 51), (27, 34), (13, 36)])
                              (.leaf [(22, 51), (23, 50), (26, 33), (27, 34), (13, 36), (28, 35), (12, 37)])))))
                      (.branch 21
                        (.branch 50
                          (.leaf [(22, 10), (26, 16), (35, 8), (36, 13), (30, 37)])
                          (.branch 10
                            (.leaf [(16, 26), (23, 30), (27, 34), (8, 35), (32, 25)])
                            (.branch 13
                              (.leaf [(8, 35), (19, 26), (23, 41), (16, 37)])
                              (.branch 16
                                (.leaf [(23, 30), (25, 32), (27, 34), (8, 35)])
                                (.leaf [(19, 26), (27, 34), (8, 35), (32, 25), (37, 30), (23, 41)])))))
                        (.branch 16
                          (.branch 50
                            (.leaf [(12, 35), (36, 13), (30, 51), (8, 33), (10, 22)])
                            (.branch 13
                              (.leaf [(19, 12), (23, 49), (35, 8), (33, 10), (22, 51)])
                              (.branch 8
                                (.leaf [(19, 12), (32, 25), (47, 10), (22, 49), (23, 30)])
                                (.branch 10
                                  (.leaf [(19, 12), (27, 34), (32, 25), (49, 23)])
                                  (.branch 12
                                    (.leaf [(27, 34), (32, 25), (22, 49)])
                                    (.branch 49
                                      (.leaf [(30, 51), (25, 32)])
                                      (.leaf [(22, 51), (23, 30), (25, 32), (27, 34)])))))))
                          (.branch 50
                            (.branch 8
                              (.leaf [(36, 13), (45, 22), (10, 41), (12, 37), (30, 51)])
                              (.branch 10
                                (.leaf [(12, 35), (36, 13), (30, 51), (26, 49)])
                                (.leaf [(33, 26), (35, 12), (36, 13), (41, 34), (45, 22), (49, 37), (30, 51)])))
                            (.branch 10
                              (.branch 13
                                (.leaf [(23, 49), (28, 35), (8, 31), (12, 19), (26, 51)])
                                (.branch 19
                                  (.leaf [(27, 34), (8, 35), (32, 25), (49, 23)])
                                  (.branch 8
                                    (.branch 51
                                      (.leaf [(23, 49)])
                                      (.leaf [(25, 32), (26, 49), (23, 30)]))
                                    (.branch 49
                                      (.leaf [(12, 35), (30, 51), (25, 32)])
                                      (.leaf [(12, 35), (23, 30), (26, 51), (25, 32), (27, 34)])))))
                              (.branch 12
                                (.leaf [(27, 34), (31, 8), (32, 25), (33, 26), (36, 13), (45, 22), (49, 23), (30, 51)])
                                (.branch 34
                                  (.leaf [(23, 30), (28, 35), (32, 25), (33, 26), (47, 31), (19, 45), (22, 51)])
                                  (.branch 25
                                    (.branch 8
                                      (.branch 23
                                        (.leaf [(22, 45)])
                                        (.branch 19
                                          (.leaf [(22, 49)])
                                          (.leaf [(26, 49), (22, 45)])))
                                      (.leaf [(28, 35), (30, 23), (33, 26), (47, 31), (19, 45), (22, 49)]))
                                    (.branch 26
                                      (.leaf [(22, 45), (28, 35), (8, 31), (36, 13), (37, 30), (23, 41)])
                                      (.branch 30
                                        (.leaf [(28, 35), (33, 8), (47, 31), (19, 45), (22, 49)])
                                        (.leaf [(13, 36), (28, 35), (33, 8), (37, 49), (23, 41), (47, 31), (19, 45), (22, 51)]))))))))))))
                  (.branch 0
                    (.branch 21
                      (.branch 47
                        (.branch 13
                          (.leaf [(41, 16), (37, 44)])
                          (.branch 34
                            (.leaf [(16, 37), (19, 46)])
                            (.branch 37
                              (.leaf [(19, 46)])
                              (.leaf [(16, 41), (30, 46), (19, 44)]))))
                        (.branch 13
                          (.branch 18
                            (.leaf [(16, 37), (22, 48), (46, 19)])
                            (.leaf [(8, 29), (22, 48), (41, 16), (37, 44), (46, 19)]))
                          (.branch 18
                            (.leaf [(16, 37), (24, 36), (32, 40), (22, 48), (38, 50), (19, 46)])
                            (.leaf [(24, 36), (29, 8), (32, 40), (22, 48), (38, 50), (16, 41), (34, 44), (19, 46), (30, 37)]))))
                      (.branch 40
                        (.branch 37
                          (.leaf [(38, 50), (48, 36), (24, 51), (29, 8), (18, 41)])
                          (.branch 18
                            (.leaf [(12, 38), (16, 42), (29, 36), (14, 50), (24, 51)])
                            (.leaf [(42, 16), (46, 30), (48, 36), (29, 8), (12, 38), (50, 14), (41, 34), (44, 51), (24, 49)])))
                        (.branch 18
                          (.branch 36
                            (.branch 19
                              (.leaf [(22, 51), (28, 16)])
                              (.leaf [(22, 51), (42, 16), (37, 12), (38, 50), (28, 46)]))
                            (.branch 19
                              (.branch 13
                                (.leaf [(14, 37), (16, 28), (22, 48), (33, 24)])
                                (.branch 16
                                  (.branch 22
                                    (.leaf [(24, 33)])
                                    (.leaf [(48, 33), (24, 51)]))
                                  (.leaf [(14, 37), (28, 29), (22, 48), (33, 24)])))
                              (.branch 28
                                (.leaf [(14, 37), (12, 38), (34, 13), (22, 48), (33, 24)])
                                (.branch 13
                                  (.branch 37
                                    (.leaf [(22, 48), (33, 24)])
                                    (.branch 22
                                      (.leaf [(14, 50), (24, 33)])
                                      (.leaf [(14, 50), (48, 33), (24, 51)])))
                                  (.branch 37
                                    (.branch 22
                                      (.leaf [(24, 33), (38, 50)])
                                      (.leaf [(38, 50), (48, 33), (24, 51)]))
                                    (.branch 22
                                      (.leaf [(12, 38), (14, 50), (16, 42), (24, 33)])
                                      (.leaf [(12, 38), (14, 50), (16, 42), (48, 33), (24, 51)])))))))
                          (.branch 37
                            (.branch 13
                              (.leaf [(8, 29), (19, 46), (28, 50), (22, 51), (24, 33), (47, 48)])
                              (.branch 24
                                (.leaf [(22, 48), (38, 50), (41, 34), (8, 29), (28, 46)])
                                (.leaf [(38, 50), (41, 34), (42, 19), (46, 28), (51, 22), (8, 33), (29, 36), (47, 48)])))
                            (.branch 13
                              (.branch 28
                                (.leaf [(8, 33), (14, 41), (19, 12), (47, 48), (22, 49)])
                                (.branch 47
                                  (.leaf [(8, 33), (14, 41), (46, 19), (44, 51)])
                                  (.branch 19
                                    (.leaf [(14, 41), (29, 8), (33, 48), (22, 49)])
                                    (.branch 22
                                      (.leaf [(12, 41), (14, 50), (24, 33), (8, 29)])
                                      (.leaf [(12, 41), (14, 50), (29, 8), (44, 51), (48, 33), (24, 49)])))))
                              (.branch 19
                                (.branch 24
                                  (.leaf [(14, 41), (16, 28), (22, 48), (29, 8)])
                                  (.branch 29
                                    (.leaf [(14, 41), (30, 51), (33, 48), (22, 49)])
                                    (.leaf [(28, 16), (30, 51), (47, 48), (22, 49), (33, 8), (34, 41), (14, 36)])))
                                (.branch 24
                                  (.leaf [(22, 48), (30, 46), (42, 16), (8, 29), (12, 38), (14, 41), (34, 44), (28, 50)])
                                  (.branch 28
                                    (.leaf [(30, 51), (38, 12), (47, 48), (22, 49), (33, 8), (34, 41), (14, 36)])
                                    (.branch 34
                                      (.leaf [(16, 42), (33, 48), (22, 51), (30, 46), (12, 38), (14, 36), (29, 47)])
                                      (.branch 47
                                        (.leaf [(8, 33), (36, 14), (41, 16), (44, 51), (22, 49), (30, 46)])
                                        (.leaf [(42, 16), (44, 51), (30, 46), (49, 22), (8, 29), (33, 48), (36, 14), (41, 12), (38, 50)])))))))))))
                    (.branch 18
                      (.branch 19
                        (.branch 48
                          (.leaf [(10, 37), (14, 21), (16, 28), (24, 51), (34, 13)])
                          (.branch 14
                            (.leaf [(16, 28), (23, 29), (27, 34), (13, 38), (10, 22), (33, 24)])
                            (.branch 24
                              (.leaf [(21, 28), (16, 37), (10, 22), (23, 29), (27, 34)])
                              (.branch 28
                                (.leaf [(27, 34), (33, 10), (22, 51), (36, 13)])
                                (.branch 10
                                  (.leaf [(21, 51), (23, 29), (27, 34), (36, 13)])
                                  (.leaf [(16, 37), (22, 51), (21, 33), (23, 29), (27, 34), (36, 13)]))))))
                        (.branch 21
                          (.branch 48
                            (.leaf [(10, 37), (16, 26), (32, 40), (34, 13), (38, 50)])
                            (.branch 13
                              (.leaf [(22, 10), (24, 35), (27, 50), (23, 29), (26, 16)])
                              (.leaf [(32, 40), (22, 10), (34, 27), (35, 24), (36, 29), (23, 50), (37, 16), (26, 38)])))
                          (.branch 26
                            (.branch 35
                              (.leaf [(23, 50), (27, 34), (32, 40), (13, 36), (22, 10)])
                              (.branch 13
                                (.leaf [(12, 37), (10, 22), (46, 28), (23, 48), (27, 50)])
                                (.leaf [(12, 37), (24, 36), (32, 40), (34, 27), (42, 10), (22, 48), (23, 50), (28, 46)])))
                            (.branch 28
                              (.branch 48
                                (.leaf [(14, 37), (10, 42), (12, 38), (13, 34)])
                                (.branch 10
                                  (.leaf [(12, 38), (14, 36), (13, 34), (24, 51)])
                                  (.leaf [(22, 51), (27, 34), (31, 38), (12, 37), (14, 36), (13, 42), (24, 33)])))
                              (.branch 48
                                (.branch 13
                                  (.leaf [(10, 37), (14, 50), (16, 31), (24, 51)])
                                  (.branch 37
                                    (.leaf [(24, 51), (31, 38), (32, 40)])
                                    (.leaf [(10, 42), (12, 38), (14, 50), (16, 31), (24, 51), (32, 40)])))
                                (.branch 13
                                  (.branch 37
                                    (.leaf [(22, 51), (27, 50), (23, 29), (33, 24)])
                                    (.branch 24
                                      (.leaf [(10, 22), (14, 50), (16, 31), (23, 29)])
                                      (.leaf [(12, 35), (14, 50), (16, 31), (23, 29), (33, 10), (22, 51)])))
                                  (.branch 10
                                    (.leaf [(16, 31), (32, 40), (34, 27), (51, 24), (12, 35), (38, 50), (14, 36), (23, 29)])
                                    (.branch 14
                                      (.leaf [(12, 38), (23, 29), (27, 34), (31, 16), (32, 40), (22, 51), (24, 33)])
                                      (.branch 24
                                        (.leaf [(22, 40), (29, 23), (34, 27), (42, 16), (31, 38), (12, 37)])
                                        (.branch 12
                                          (.leaf [(31, 16), (32, 40), (22, 51), (34, 27), (36, 29), (23, 50)])
                                          (.leaf [(32, 40), (22, 51), (34, 27), (35, 42), (36, 29), (23, 50), (37, 16), (31, 38)])))))))))))
                      (.branch 19
                        (.branch 48
                          (.branch 37
                            (.leaf [(24, 51), (21, 28), (29, 8), (38, 13)])
                            (.leaf [(10, 41), (14, 21), (38, 13), (30, 51), (24, 49), (34, 8), (29, 28), (16, 43)]))
                          (.branch 24
                            (.branch 37
                              (.leaf [(21, 28), (22, 43), (27, 34), (8, 29), (13, 38)])
                              (.leaf [(27, 34), (8, 29), (32, 25), (38, 13), (30, 23), (10, 22), (43, 16), (28, 21), (14, 41)]))
                            (.branch 37
                              (.branch 29
                                (.leaf [(27, 34), (13, 38), (21, 33), (43, 22)])
                                (.branch 34
                                  (.leaf [(35, 28), (36, 43), (22, 51), (21, 33)])
                                  (.branch 21
                                    (.leaf [(8, 35), (22, 43), (23, 41), (36, 13)])
                                    (.leaf [(23, 41), (28, 35), (8, 33), (38, 13), (36, 43), (22, 51)]))))
                              (.branch 13
                                (.branch 21
                                  (.leaf [(35, 8), (16, 43), (22, 10), (41, 23)])
                                  (.branch 10
                                    (.leaf [(14, 35), (8, 29), (23, 49), (28, 16)])
                                    (.leaf [(47, 29), (51, 22), (49, 23), (8, 33), (43, 16), (28, 35), (14, 41)])))
                                (.branch 21
                                  (.leaf [(25, 32), (27, 34), (30, 23), (35, 8), (16, 41), (10, 22), (43, 36), (29, 47)])
                                  (.branch 29
                                    (.leaf [(27, 34), (30, 51), (25, 32), (35, 14), (49, 22), (10, 33), (41, 16)])
                                    (.branch 41
                                      (.leaf [(28, 35), (8, 33), (30, 51), (25, 32), (36, 43), (22, 49)])
                                      (.branch 22
                                        (.leaf [(16, 28), (23, 30), (25, 32), (27, 34), (33, 8), (35, 14)])
                                        (.leaf [(27, 34), (32, 25), (47, 10), (49, 23), (30, 51), (8, 33), (14, 35), (28, 16), (36, 43)])))))))))
                        (.branch 21
                          (.branch 48
                            (.branch 13
                              (.leaf [(8, 29), (26, 16), (41, 10), (37, 44), (43, 50)])
                              (.leaf [(32, 40), (46, 30), (8, 29), (10, 37), (44, 34), (41, 16), (26, 38), (43, 50)]))
                            (.branch 13
                              (.branch 10
                                (.leaf [(24, 35), (8, 29), (26, 16), (27, 50), (23, 44)])
                                (.branch 16
                                  (.leaf [(27, 50), (44, 23), (8, 29), (35, 24)])
                                  (.leaf [(22, 43), (26, 29), (8, 35), (24, 47), (27, 50), (37, 44), (23, 41)])))
                              (.branch 50
                                (.leaf [(32, 40), (22, 10), (46, 30), (24, 35), (36, 29), (8, 34), (26, 16), (37, 44)])
                                (.branch 29
                                  (.leaf [(24, 35), (27, 34), (44, 37), (30, 46), (25, 32), (40, 22), (10, 41), (16, 43)])
                                  (.branch 37
                                    (.leaf [(23, 41), (26, 38), (27, 34), (8, 35), (32, 40), (22, 43), (36, 24)])
                                    (.branch 34
                                      (.leaf [(23, 30), (35, 24), (36, 43), (16, 26), (46, 25), (32, 40), (22, 10)])
                                      (.branch 10
                                        (.leaf [(8, 35), (24, 36), (38, 26), (16, 43), (40, 32), (25, 46), (30, 23)])
                                        (.leaf [(8, 35), (38, 26), (44, 23), (30, 46), (25, 32), (41, 16), (22, 40), (43, 36), (24, 47)]))))))))
                          (.branch 16
                            (.branch 48
                              (.leaf [(12, 38), (14, 50), (29, 8), (32, 40), (46, 30), (13, 34), (44, 51), (24, 49)])
                              (.branch 13
                                (.branch 24
                                  (.leaf [(8, 29), (10, 22), (14, 50), (23, 44)])
                                  (.branch 23
                                    (.leaf [(14, 35), (8, 33), (12, 47), (10, 22)])
                                    (.leaf [(27, 50), (14, 35), (12, 47), (29, 8), (33, 10), (44, 51), (22, 49)])))
                                (.branch 24
                                  (.leaf [(10, 22), (12, 38), (14, 50), (27, 34), (8, 29), (40, 32), (25, 46), (30, 23)])
                                  (.branch 50
                                    (.leaf [(12, 35), (32, 40), (36, 29), (46, 30), (8, 33), (10, 22), (49, 34)])
                                    (.branch 8
                                      (.leaf [(14, 36), (38, 12), (10, 47), (32, 40), (22, 49), (23, 44), (25, 46), (30, 51)])
                                      (.branch 22
                                        (.leaf [(27, 34), (32, 25), (38, 12), (35, 14), (36, 29), (44, 23), (30, 46)])
                                        (.leaf [(27, 34), (38, 12), (35, 14), (36, 29), (49, 23), (44, 51), (30, 46), (25, 32), (10, 33), (40, 47)])))))))
                            (.branch 47
                              (.branch 13
                                (.branch 14
                                  (.leaf [(8, 33), (43, 22), (46, 28), (49, 23), (44, 51)])
                                  (.branch 22
                                    (.leaf [(26, 33), (8, 35), (37, 44), (23, 41)])
                                    (.branch 44
                                      (.leaf [(35, 8), (43, 33), (26, 49)])
                                      (.leaf [(37, 49), (23, 41), (43, 33), (8, 35), (26, 51), (28, 46)]))))
                                (.branch 14
                                  (.branch 22
                                    (.leaf [(27, 34), (8, 33), (32, 25), (23, 30), (44, 28)])
                                    (.branch 34
                                      (.leaf [(23, 30), (28, 46), (32, 25), (33, 43)])
                                      (.branch 23
                                        (.leaf [(8, 33), (28, 46), (32, 25), (38, 45)])
                                        (.branch 25
                                          (.leaf [(8, 33), (28, 44), (38, 45)])
                                          (.branch 28
                                            (.leaf [(8, 33), (30, 51), (38, 45)])
                                            (.leaf [(8, 33), (38, 45), (44, 51), (30, 46)]))))))
                                  (.branch 34
                                    (.leaf [(23, 30), (32, 25), (36, 43), (33, 26), (38, 45), (22, 51), (42, 35), (28, 46)])
                                    (.branch 51
                                      (.leaf [(36, 43), (33, 8), (37, 49), (23, 41), (38, 45), (42, 35), (28, 46)])
                                      (.branch 23
                                        (.leaf [(32, 25), (36, 43), (22, 45), (38, 26), (33, 8), (42, 35), (28, 46)])
                                        (.branch 37
                                          (.leaf [(36, 43), (22, 45), (38, 26), (33, 8), (42, 35), (28, 46)])
                                          (.branch 22
                                            (.leaf [(30, 46), (25, 32), (38, 26), (33, 8), (42, 35), (28, 44)])
                                            (.leaf [(30, 46), (25, 32), (36, 43), (42, 35), (8, 33), (28, 44), (45, 38), (26, 49)]))))))))
                              (.branch 13
                                (.branch 22
                                  (.branch 14
                                    (.leaf [(24, 33), (31, 8), (46, 28), (29, 23)])
                                    (.leaf [(27, 50), (31, 8), (46, 28), (24, 33), (26, 29), (35, 12), (37, 44), (23, 41)]))
                                  (.branch 23
                                    (.branch 33
                                      (.leaf [(46, 28), (12, 35), (14, 37)])
                                      (.leaf [(10, 37), (31, 8), (43, 12), (45, 24), (46, 28), (35, 14), (26, 51)]))
                                    (.branch 33
                                      (.leaf [(27, 50), (45, 29), (46, 28), (49, 37), (44, 51), (12, 35), (14, 41)])
                                      (.branch 35
                                        (.branch 26
                                          (.leaf [(27, 50), (41, 10), (37, 44)])
                                          (.leaf [(27, 50), (29, 45), (41, 10), (49, 37), (44, 51)]))
                                        (.branch 37
                                          (.leaf [(31, 8), (43, 50), (27, 48), (46, 28), (24, 45), (29, 26)])
                                          (.branch 26
                                            (.leaf [(8, 31), (10, 41), (12, 43), (24, 45), (44, 28), (48, 27)])
                                            (.leaf [(10, 41), (12, 43), (14, 50), (27, 48), (31, 8), (46, 28), (29, 45), (44, 51), (24, 49)])))))))
                                (.branch 22
                                  (.branch 14
                                    (.leaf [(12, 38), (24, 33), (27, 34), (31, 8), (32, 25), (29, 23), (30, 46), (28, 44)])
                                    (.branch 8
                                      (.leaf [(24, 36), (26, 38), (27, 50), (32, 25), (12, 41), (23, 30), (37, 44), (28, 46)])
                                      (.branch 23
                                        (.leaf [(27, 34), (31, 38), (26, 33), (32, 25), (36, 24), (37, 12), (42, 35)])
                                        (.branch 28
                                          (.leaf [(27, 34), (30, 37), (25, 32), (31, 38), (12, 41), (26, 33)])
                                          (.branch 12
                                            (.leaf [(30, 46), (32, 25), (44, 34), (27, 50), (24, 33), (26, 29)])
                                            (.leaf [(31, 38), (32, 25), (41, 34), (27, 50), (42, 35), (44, 37), (30, 46), (24, 33), (26, 29)]))))))
                                  (.branch 23
                                    (.branch 33
                                      (.leaf [(27, 34), (31, 38), (32, 25), (36, 14), (37, 12), (42, 35), (28, 46)])
                                      (.branch 35
                                        (.leaf [(10, 37), (27, 34), (31, 38), (26, 51), (36, 43), (40, 32)])
                                        (.branch 25
                                          (.leaf [(10, 42), (27, 34), (8, 31), (28, 40), (12, 43), (14, 26), (36, 24)])
                                          (.leaf [(27, 34), (8, 31), (32, 40), (28, 46), (42, 10), (37, 12), (43, 36), (14, 26), (38, 45), (24, 51)]))))
                                    (.branch 33
                                      (.branch 37
                                        (.leaf [(31, 38), (36, 29), (41, 34), (27, 50), (42, 35), (28, 46)])
                                        (.branch 28
                                          (.leaf [(27, 34), (30, 51), (25, 32), (31, 38), (12, 41), (14, 36)])
                                          (.leaf [(31, 38), (32, 25), (42, 35), (12, 41), (45, 29), (36, 14), (46, 30), (49, 34), (27, 50), (44, 51)])))
                                      (.branch 35
                                        (.branch 25
                                          (.leaf [(10, 41), (27, 34), (31, 38), (43, 36), (45, 29), (26, 49)])
                                          (.leaf [(31, 38), (32, 40), (45, 29), (36, 43), (46, 30), (50, 27), (10, 41), (26, 51), (34, 44), (37, 49)]))
                                        (.branch 37
                                          (.branch 29
                                            (.leaf [(24, 51), (31, 38), (32, 40), (41, 34), (43, 50)])
                                            (.leaf [(32, 40), (41, 34), (8, 31), (46, 28), (26, 51), (24, 45), (38, 50), (27, 48), (36, 43)]))
                                          (.branch 50
                                            (.leaf [(12, 41), (10, 42), (31, 8), (32, 40), (46, 30), (48, 36), (29, 45), (24, 49), (26, 51), (34, 44)])
                                            (.branch 26
                                              (.leaf [(30, 46), (31, 8), (42, 10), (45, 24), (12, 41), (43, 36), (25, 32), (40, 28), (44, 34), (27, 48)])
                                              (.branch 34
                                                (.leaf [(10, 42), (14, 36), (31, 38), (12, 43), (48, 25), (32, 40), (24, 45), (29, 28), (46, 30)])
                                                (.branch 36
                                                  (.leaf [(8, 31), (42, 10), (41, 12), (38, 45), (30, 46), (25, 32), (40, 28), (44, 51)])
                                                  (.branch 25
                                                    (.branch 12
                                                      (.leaf [(10, 42), (31, 8), (40, 28), (29, 45), (24, 49)])
                                                      (.branch 28
                                                        (.leaf [(8, 31), (14, 41), (10, 42), (38, 45)])
                                                        (.branch 45
                                                          (.leaf [(8, 31), (14, 41), (10, 42)])
                                                          (.leaf [(14, 41), (10, 42), (24, 49), (29, 8), (31, 38)]))))
                                                    (.leaf [(14, 41), (10, 42), (27, 48), (32, 40), (43, 12), (49, 24), (8, 31), (38, 45), (29, 28), (44, 51), (30, 46)]))))))))))))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checkedRootSSSSS : treeOK treeRootSSSSS ([0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 12 = true := by rfl

private def treeRootSSSS : Tree := .branch 5 treeRootSSSST treeRootSSSSS
private theorem checkedRootSSSS : treeOK treeRootSSSS ([0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 12 = true := by
  exact joinChecks 5 treeRootSSSST treeRootSSSSS ([0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 12
    (by rfl) checkedRootSSSST checkedRootSSSSS

private def treeRootSSS : Tree := .branch 4 treeRootSSST treeRootSSSS
private theorem checkedRootSSS : treeOK treeRootSSS ([0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 12 = true := by
  exact joinChecks 4 treeRootSSST treeRootSSSS ([0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 12
    (by rfl) checkedRootSSST checkedRootSSSS

private def treeRootSS : Tree := .branch 3 treeRootSST treeRootSSS
private theorem checkedRootSS : treeOK treeRootSS ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 12 = true := by
  exact joinChecks 3 treeRootSST treeRootSSS ([0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 12
    (by rfl) checkedRootSST checkedRootSSS

private def treeRootS : Tree := .branch 2 treeRootST treeRootSS
private theorem checkedRootS : treeOK treeRootS ([0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 12 = true := by
  exact joinChecks 2 treeRootST treeRootSS ([0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]) 12
    (by rfl) checkedRootST checkedRootSS

private def treeRoot : Tree := .branch 1 treeRootT treeRootS
private theorem checkedRoot : treeOK treeRoot (List.range 52) 12 = true := by
  exact joinChecks 1 treeRootT treeRootS (List.range 52) 12
    (by rfl) checkedRootT checkedRootS

private def Independent (S : Finset Nat) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, edge a b = false

private def InPool (S : Finset Nat) (pool : List Nat) : Prop :=
  ∀ a ∈ S, a ∈ pool

private theorem independent_subset {S T : Finset Nat}
    (h : Independent S) (hst : T ⊆ S) : Independent T :=
  fun a ha b hb => h a (hst ha) b (hst hb)

private theorem erase_pool {S : Finset Nat} {pool : List Nat}
    (h : InPool S pool) (v : Nat) : InPool (S.erase v) (pool.erase v) := by
  intro w hw
  obtain ⟨hne, hwS⟩ := Finset.mem_erase.mp hw
  exact (List.mem_erase_of_ne hne).mpr (h w hwS)

private theorem avoid_pool {S : Finset Nat} {pool : List Nat} {v : Nat}
    (h : InPool S pool) (hv : v ∉ S) : InPool S (pool.erase v) := by
  simpa only [Finset.erase_eq_of_notMem hv] using erase_pool h v

private theorem pair_cost {S : Finset Nat} {a b : Nat}
    (hS : Independent S) (hab : edge a b = true) :
    S.card ≤ ((S.erase a).erase b).card + 1 := by
  by_cases ha : a ∈ S
  · have hb : b ∉ S := by
      intro hb
      rw [hS a ha b hb] at hab
      contradiction
    have hb' : b ∉ S.erase a := fun h => hb (Finset.mem_of_mem_erase h)
    rw [Finset.erase_eq_of_notMem hb', Finset.card_erase_add_one ha] <;> exact le_rfl
  · rw [Finset.erase_eq_of_notMem ha]
    by_cases hb : b ∈ S
    · rw [Finset.card_erase_add_one hb] <;> exact le_rfl
    · rw [Finset.erase_eq_of_notMem hb]
      omega

private theorem matching_bound (matching : List (Nat × Nat)) :
    ∀ (pool : List Nat) (need : Nat) (S : Finset Nat),
      matchOK matching pool need = true → InPool S pool → Independent S →
      S.card < need := by
  induction matching with
  | nil =>
      intro pool need S hok hPool _
      have hlt : pool.length < need := by
        simpa only [matchOK, decide_eq_true_eq] using hok
      have hsub : S ⊆ pool.toFinset :=
        fun a ha => List.mem_toFinset.mpr (hPool a ha)
      exact (Finset.card_le_card hsub).trans_lt ((List.toFinset_card_le pool).trans_lt hlt)
  | cons p rest ih =>
      obtain ⟨a, b⟩ := p
      intro pool need S hok hPool hS
      simp only [matchOK, pairOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨_, hab, hpos⟩, hrest⟩ := hok
      have hsub : (S.erase a).erase b ⊆ S :=
        (Finset.erase_subset b (S.erase a)).trans (Finset.erase_subset a S)
      have hsmall := ih _ _ _ hrest (erase_pool (erase_pool hPool a) b)
        (independent_subset hS hsub)
      have hcost := pair_cost hS hab
      omega

private theorem tree_bound (tree : Tree) :
    ∀ (pool : List Nat) (need : Nat) (S : Finset Nat),
      treeOK tree pool need = true → InPool S pool → Independent S →
      S.card < need := by
  induction tree with
  | leaf pairs => exact matching_bound pairs
  | branch v take skip ihTake ihSkip =>
      intro pool need S hok hPool hS
      simp only [treeOK, pivotOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨_, hpos⟩, htake, hskip⟩ := hok
      by_cases hv : v ∈ S
      · have hKept : InPool (S.erase v) (kept v pool) := by
          intro w hw
          apply List.mem_filter.mpr
          exact ⟨erase_pool hPool v w hw, by simp [hS v hv w (Finset.mem_of_mem_erase hw)]⟩
        have hb := ihTake _ _ _ htake hKept
          (independent_subset hS (Finset.erase_subset v S))
        have hc := Finset.card_erase_add_one hv
        omega
      · exact ihSkip _ _ _ hskip (avoid_pool hPool hv) hS

private theorem matrix_properties {a : Nat} (ha : a < 52) :
    edge a a = false ∧ ∀ b < 52, edge a b = edge b a := by
  have h := matrix_checked
  simp only [matrixOK, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨hdiag, hsym⟩ := h a (List.mem_range.mpr ha)
  exact ⟨hdiag, fun b hb => hsym b (List.mem_range.mpr hb)⟩

private theorem no_triangle {a b c : Nat} (ha : a < 52) (hb : b < 52)
    (hab : edge a b = true) (hac : edge a c = true) (hbc : edge b c = true) : False := by
  have h := triangle_checked
  simp only [triangleOK, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  rcases h a (List.mem_range.mpr ha) b (List.mem_range.mpr hb) with hfalse | hzero
  · rw [hab] at hfalse
    contradiction
  · change (rows.getD a 0).testBit c = true at hac
    change (rows.getD b 0).testBit c = true at hbc
    have hbit : (rows.getD a 0 &&& rows.getD b 0).testBit c = true := by
      rw [Nat.testBit_and, hac, hbc] <;> rfl
    rw [hzero] at hbit
    simp at hbit

private def restrictedGraph (n : Nat) (hn : n ≤ 52) : SimpleGraph (Fin n) where
  Adj x y := edge x.val y.val = true
  symm := ⟨fun x y h =>
    ((matrix_properties (x.isLt.trans_le hn)).2 y.val (y.isLt.trans_le hn)).symm.trans h⟩
  loopless := ⟨fun x h => by
    have hdiag := (matrix_properties (x.isLt.trans_le hn)).1
    change edge x.val x.val = true at h
    rw [hdiag] at h
    contradiction⟩

private theorem restricted_triangle_free (n : Nat) (hn : n ≤ 52) :
    (restrictedGraph n hn).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, _, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  exact no_triangle (a.isLt.trans_le hn) (b.isLt.trans_le hn) hab hac hbc

private theorem restricted_independent_bound (n : Nat) (hn : n ≤ 52)
    {k : Nat} {S : Finset (Fin n)} (hS : (restrictedGraph n hn).IsNIndepSet k S) :
    k < 12 := by
  let T := S.image Fin.val
  have hPool : InPool T (List.range 52) := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
    exact List.mem_range.mpr (x.isLt.trans_le hn)
  have hT : Independent T := by
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    by_cases hxy : x = y
    · subst y
      exact (matrix_properties (x.isLt.trans_le hn)).1
    · have hno := hS.isIndepSet hx hy hxy
      cases he : edge x.val y.val
      · rfl
      · exact (hno he).elim
  have hcard : T.card = k :=
    (Finset.card_image_of_injective S Fin.val_injective).trans hS.card_eq
  rw [← hcard]
  exact tree_bound treeRoot _ _ _ checkedRoot hPool hT

private theorem H_le_eleven (n : Nat) (hn : n ≤ 52) : Erdos151.H n ≤ 11 := by
  unfold Erdos151.H
  apply csSup_le
  · refine ⟨0, ?_⟩
    intro G _
    exact ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩
  · intro k hk
    obtain ⟨S, hS⟩ := hk (restrictedGraph n hn) (restricted_triangle_free n hn)
    have hlt := restricted_independent_bound n hn hS
    omega

end Ramsey151Witness


open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood
def Good {n : ℕ} (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool) : Prop :=
  ∀ t : Finset (Fin n), G.IsNClique 3 t →
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
    ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false

theorem double_common {n : ℕ} (C : SimpleGraph (Fin n))
    (bad : ¬ ∃ c, Good C c)
    (del : ∀ e ∈ C.edgeSet, ∃ c, Good (C.deleteEdges {e}) c)
    (a b : Fin n) (hab : C.Adj a b) :
    ∃ w z : Fin n, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b := by
  classical
  obtain ⟨c,hc⟩ := del s(a,b) hab
  by_contra hno
  let d (e : Sym2 (Fin n)) := if e = s(a,b) then
    if hw : ∃ w, C.Adj w a ∧ C.Adj w b then !(c s(a, Classical.choose hw)) else false else c e
  apply bad
  refine ⟨d, fun t ht => ?_⟩
  by_cases h : a ∈ t ∧ b ∈ t
  · have hne : ¬ t ⊆ {a,b} := by
      intro hs
      have hle := card_le_card hs
      rw [ht.2,card_pair hab.ne] at hle
      omega
    obtain ⟨w,hw,hw'⟩ := not_subset.mp hne
    have hwa : w ≠ a := fun h => hw' (by simp [h])
    have hwb : w ≠ b := fun h => hw' (by simp [h])
    have hcw : C.Adj w a ∧ C.Adj w b := ⟨ht.1 hw h.1 hwa, ht.1 hw h.2 hwb⟩
    have hex : ∃ w, C.Adj w a ∧ C.Adj w b := ⟨w,hcw⟩
    have heq : Classical.choose hex = w := by
      by_contra hn
      exact hno ⟨_,_,hn,(Classical.choose_spec hex).1,(Classical.choose_spec hex).2,hcw⟩
    have haw : s(a,w) ≠ s(a,b) := by
      intro hh
      rcases Sym2.eq_iff.mp hh with hh | hh
      · exact hwb hh.2
      · exact hab.ne hh.1
    have h1 : d s(a,w) = c s(a,w) := by simp [d,haw]
    have h2 : d s(a,b) = !(c s(a,w)) := by simp [d,hex,heq]
    cases hcol : c s(a,w) with
    | false => exact ⟨⟨a,h.1,b,h.2,hab.ne,by simp [h2,hcol]⟩,⟨a,h.1,w,hw,hwa.symm,by simp [h1,hcol]⟩⟩
    | true => exact ⟨⟨a,h.1,w,hw,hwa.symm,by simp [h1,hcol]⟩,⟨a,h.1,b,h.2,hab.ne,by simp [h2,hcol]⟩⟩
  · have hdif {x y : Fin n} (hx : x ∈ t) (hy : y ∈ t) : s(x,y) ≠ s(a,b) := by
      intro hh
      rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h ⟨hx,hy⟩
      · exact h ⟨hy,hx⟩
    have hs : (C.deleteEdges {s(a,b)}).IsNClique 3 t := by
      refine ⟨fun x hx y hy hxy => SimpleGraph.deleteEdges_adj.mpr ⟨ht.1 hx hy hxy,?_⟩,ht.2⟩
      exact hdif hx hy
    obtain ⟨⟨i,hi,j,hj,hij,hij'⟩,⟨k,hk,l,hl,hkl,hkl'⟩⟩ := hc t hs
    exact ⟨⟨i,hi,j,hj,hij,by simpa [d,hdif hi hj] using hij'⟩,
      ⟨k,hk,l,hl,hkl,by simpa [d,hdif hk hl] using hkl'⟩⟩
end FullNeighborhood



namespace Clique151Pivot
open Finset SimpleGraph
open scoped Classical

def Bare {V : Type*} (G : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

def Good {V : Type*} (G : SimpleGraph V) (U : Finset V) : Prop :=
  (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
   ∀ a ∈ U, ∀ b ∈ U, ¬ Bare G a b

noncomputable def pivot {V : Type*} (G : SimpleGraph V) (S : Finset V) (x s : V) : Prop := by
  classical exact G.Adj x s ∧ Good G (insert x (S.erase s))

noncomputable def cost {V : Type*} (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ := by
  classical exact (S.filter (G.Adj x)).card + (S.filter (Bare G x)).card

end Clique151Pivot

open Finset SimpleGraph
open scoped Classical
namespace Clique151Pivot
-- The following three helper lemmas are from the upstream K4-free reduction
-- Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H1.R1.H3.R1.
private lemma free_of_neighbor_subset {V : Type*} {G : SimpleGraph V} {v : V} {S : Finset V}
    (hS : ∀ u ∈ S, G.Adj v u) :
    ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ S := by
  classical
  intro K hK hKS
  have hcl : G.IsClique (↑(insert v K) : Set V) := by
    rw [coe_insert]
    exact hK.1.1.insert (fun u hu _ => hS u (hKS hu))
  have hv : v ∈ K := hK.1.2 hcl (subset_insert v K) (mem_insert_self v K)
  exact G.irrefl (hS v (hKS hv))

private lemma not_four_clique {V : Type*} {G : SimpleGraph V} (hG : G.CliqueFree 4)
    {v a b c : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  classical
  apply hG {v, a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hva
    · exact hvb
    · exact hvc
    · exact hva.symm
    · exact (hxy rfl).elim
    · exact hab
    · exact hac
    · exact hvb.symm
    · exact hab.symm
    · exact (hxy rfl).elim
    · exact hbc
    · exact hvc.symm
    · exact hac.symm
    · exact hbc.symm
    · exact (hxy rfl).elim
  · have hv1 : v ∉ ({a, b, c} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hva.ne, hvb.ne, hvc.ne⟩
    have ha1 : a ∉ ({b, c} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab.ne, hac.ne⟩
    rw [card_insert_of_notMem hv1, card_insert_of_notMem ha1, card_pair hbc.ne]

private lemma free_iff_no_tri_no_lone {V : Type*} {G : SimpleGraph V}
    (hG : G.CliqueFree 4) (S : Finset V) :
    (∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ S) ↔
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) := by
  classical
  constructor
  · intro hfree
    refine ⟨?_, ?_⟩
    · intro a ha b hb c hc ⟨hab, hac, hbc⟩
      have h3 : G.IsNClique 3 {a, b, c} :=
        is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩
      have hmax : Maximal (fun t : Finset V => G.IsClique (t : Set V)) {a, b, c} := by
        refine ⟨h3.1, ?_⟩
        intro t ht hsub x hx
        by_contra hx3
        have ha' : a ∈ t := hsub (by simp)
        have hb' : b ∈ t := hsub (by simp)
        have hc' : c ∈ t := hsub (by simp)
        have hxa : x ≠ a := fun h => hx3 (by simp [h])
        have hxb : x ≠ b := fun h => hx3 (by simp [h])
        have hxc : x ≠ c := fun h => hx3 (by simp [h])
        exact not_four_clique hG (ht hx ha' hxa) (ht hx hb' hxb) (ht hx hc' hxc) hab hac hbc
      apply hfree {a, b, c} ⟨hmax, by rw [h3.2]; omega⟩
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · intro a ha b hb hab
      by_contra! hlone
      have h2 : G.IsClique (({a, b} : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact hab
        · exact hab.symm
        · exact (hxy rfl).elim
      have hmax : Maximal (fun t : Finset V => G.IsClique (t : Set V)) {a, b} := by
        refine ⟨h2, ?_⟩
        intro t ht hsub x hx
        by_contra hx2
        have hxa : x ≠ a := fun h => hx2 (by simp [h])
        have hxb : x ≠ b := fun h => hx2 (by simp [h])
        have ha' : a ∈ t := hsub (by simp)
        have hb' : b ∈ t := hsub (by simp)
        exact hlone x (ht hx ha' hxa) (ht hx hb' hxb)
      apply hfree {a, b} ⟨hmax, by rw [card_pair hab.ne]⟩
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  · rintro ⟨htri, hlone⟩ K hK hKS
    by_cases h3 : 3 ≤ K.card
    · obtain ⟨t, htK, ht3⟩ := exists_subset_card_eq h3
      have hcl : G.IsNClique 3 t :=
        ⟨fun x hx y hy hxy => hK.1.1 (htK hx) (htK hy) hxy, ht3⟩
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp hcl
      exact htri a (hKS (htK (by simp))) b (hKS (htK (by simp))) c (hKS (htK (by simp)))
        ⟨hab, hac, hbc⟩
    · have h2 : K.card = 2 := by have := hK.2; omega
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
      have hadj : G.Adj a b := hK.1.1 (by simp) (by simp) hab
      obtain ⟨z, hza, hzb⟩ := hlone a (hKS (by simp)) b (hKS (by simp)) hadj
      have hcl : G.IsClique (↑(insert z ({a, b} : Finset V)) : Set V) := by
        rw [coe_insert]
        apply hK.1.1.insert
        intro u hu _
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl
        · exact hza
        · exact hzb
      have hz : z ∈ ({a, b} : Finset V) :=
        hK.1.2 hcl (subset_insert z ({a, b} : Finset V)) (mem_insert_self z ({a, b} : Finset V))
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact G.irrefl hza
      · exact G.irrefl hzb

lemma good_iff_free {V : Type*} {G : SimpleGraph V} (hg : G.CliqueFree 4) (U : Finset V) :
    Good G U ↔ ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ U := by
  classical
  rw [free_iff_no_tri_no_lone hg]
  simp only [Good, Bare, not_and, not_not]

lemma good_neighborhood {n : ℕ} (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4)
    (v : Fin n) : Good G (G.neighborFinset v) :=
  (good_iff_free hg _).mpr (free_of_neighbor_subset (fun w ha => (G.mem_neighborFinset v w).mp ha))
end Clique151Pivot

open Finset SimpleGraph
open scoped Classical
namespace Clique151Pivot

private lemma bare_symm {V : Type*} {G : SimpleGraph V} {a b : V}
    (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm, fun ⟨z, hz1, hz2⟩ => h.2 ⟨z, hz2, hz1⟩⟩

private lemma good_insert_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) (R : Finset V) (x : V) :
    Good G (insert x R) ↔ Good G R ∧ (∀ a ∈ R, ¬ Bare G x a) ∧
      (∀ a ∈ R, ∀ b ∈ R, G.Adj x a → G.Adj x b → ¬ G.Adj a b) := by
  constructor
  · rintro ⟨ht,hb⟩
    have hs := subset_insert x R
    exact ⟨⟨fun a ha b hB c hc => ht a (hs ha) b (hs hB) c (hs hc),
      fun a ha b hB => hb a (hs ha) b (hs hB)⟩,
      fun a ha => hb x (mem_insert_self ..) a (hs ha),
      fun a ha b hB hxa hxb hab => ht x (mem_insert_self ..) a (hs ha) b (hs hB) ⟨hxa,hxb,hab⟩⟩
  · rintro ⟨⟨ht,hb⟩,hn,hi⟩
    constructor
    · intro a ha b hB c hc ⟨hab,hac,hbc⟩
      rcases mem_insert.mp ha with rfl|hAin <;> rcases mem_insert.mp hB with rfl|hBin <;>
        rcases mem_insert.mp hc with rfl|hCin
      all_goals first
        | exact hab.ne rfl
        | exact hac.ne rfl
        | exact hbc.ne rfl
        | exact hi _ hBin _ hCin hab hac hbc
        | exact hi _ hAin _ hCin hab.symm hbc hac
        | exact hi _ hAin _ hBin hac.symm hbc.symm hab
        | exact ht _ hAin _ hBin _ hCin ⟨hab,hac,hbc⟩
    · intro a ha b hB h
      rcases mem_insert.mp ha with rfl|hAin <;> rcases mem_insert.mp hB with rfl|hBin
      · exact h.1.ne rfl
      · exact hn _ hBin h
      · exact hn _ hAin (bare_symm h)
      · exact hb _ hAin _ hBin h

private lemma good_pair {V : Type*} [DecidableEq V] (G : SimpleGraph V) (R : Finset V) (x y : V)
    (hx : Good G (insert x R)) (hy : Good G (insert y R))
    (hb : ¬Bare G x y) (ht : ∀ z ∈ R, G.Adj x y → G.Adj x z → ¬ G.Adj y z) :
    Good G (insert x (insert y R)) := by
  obtain ⟨_, hn, hi⟩ := (good_insert_iff ..).mp hx
  refine (good_insert_iff ..).mpr ⟨hy,?_,?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl|hAin
    · exact hb
    · exact hn _ hAin
  · intro a ha b hb' hxa hxb hab
    rcases mem_insert.mp ha with rfl|hAin <;> rcases mem_insert.mp hb' with rfl|hb'
    · exact hab.ne rfl
    · exact ht _ hb' hxa hxb hab
    · exact ht _ hAin hxb hxa hab.symm
    · exact hi _ hAin _ hb' hxa hxb hab

private lemma not_pair {V : Type*} [DecidableEq V] (G : SimpleGraph V) {S X : Finset V}
    (hd : Disjoint S X) (hm : ∀ U, Good G U → U.card ≤ S.card)
    {x y s : V} (hx : x∈X) (hy : y∈X) (hne : x≠y) (hs : s∈S) :
    ¬Good G (insert x (insert y (S.erase s))) := by
  intro hg
  have h1 : x ∉ S.erase s := fun h => disjoint_left.mp hd (mem_of_mem_erase h) hx
  have h2 : y ∉ S.erase s := fun h => disjoint_left.mp hd (mem_of_mem_erase h) hy
  have h := hm _ hg
  rw [card_insert_of_notMem (by simpa [hne] using h1),card_insert_of_notMem h2,card_erase_of_mem hs] at h
  omega

lemma co_pivot_adj {V : Type*} (G : SimpleGraph V) {S X : Finset V}
    (hd : Disjoint S X) (hm : ∀ U, Good G U → U.card ≤ S.card)
    {x y s : V} (hx : x∈X) (hy : y∈X) (hne : x≠y) (hs : s∈S)
    (px : pivot G S x s) (py : pivot G S y s) : G.Adj x y := by
  classical
  by_contra h
  exact not_pair G hd hm hx hy hne hs
    (good_pair G _ x y px.2 py.2 (fun hb => h hb.1) (fun _ _ ha => (h ha).elim))

lemma co_pivot_link {V : Type*} (G : SimpleGraph V) {S X : Finset V}
    (hd : Disjoint S X) (hm : ∀ U, Good G U → U.card ≤ S.card)
    {x y s : V} (hx : x∈X) (hy : y∈X) (hne : x≠y) (hs : s∈S)
    (px : pivot G S x s) (py : pivot G S y s) :
    ∃ z ∈ S.erase s, G.Adj x z ∧ G.Adj y z := by
  classical
  by_contra! h
  exact not_pair G hd hm hx hy hne hs (good_pair G _ x y px.2 py.2
    (fun hb => hb.2 ⟨s, px.1.symm, py.1.symm⟩) (fun z hz _ => h z hz))

lemma fiber_cap {V : Type*} (G : SimpleGraph V) (hg : G.CliqueFree 4) {S X : Finset V}
    (hd : Disjoint S X) (hm : ∀ U, Good G U → U.card ≤ S.card)
    {s : V} (hs : s∈S) : (X.filter (pivot G S · s)).card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨T,hsub,hT⟩ := exists_subset_card_eq (show 3 ≤ _ from h)
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hT
  have ha := mem_filter.mp (hsub (show a ∈ ({a,b,c} : Finset V) by simp))
  have hb := mem_filter.mp (hsub (show b ∈ ({a,b,c} : Finset V) by simp))
  have hc := mem_filter.mp (hsub (show c ∈ ({a,b,c} : Finset V) by simp))
  exact not_four_clique hg ha.2.1.symm hb.2.1.symm hc.2.1.symm
    (co_pivot_adj G hd hm ha.1 hb.1 hab hs ha.2 hb.2)
    (co_pivot_adj G hd hm ha.1 hc.1 hac hs ha.2 hc.2)
    (co_pivot_adj G hd hm hb.1 hc.1 hbc hs hb.2 hc.2)


lemma fiber_exclusive {V : Type*} (G : SimpleGraph V) (hg : G.CliqueFree 4) {S X : Finset V}
    (hS : Good G S) (hd : Disjoint S X) (hm : ∀ U, Good G U → U.card ≤ S.card)
    {x s : V} (hx : x∈X) (hc : cost G S x = 2) (hs : s∈S)
    (px : pivot G S x s) : (X.filter (pivot G S · s)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  suffices h : ∀ y ∈ X.filter (pivot G S · s), y = x by
    exact fun a ha b hb => (h a ha).trans (h b hb).symm
  intro y hy
  by_contra hne
  obtain ⟨hy,py⟩ := mem_filter.mp hy
  have hxy := co_pivot_adj G hd hm hx hy (Ne.symm hne) hs px py
  obtain ⟨z,hz,hxz,hyz⟩ := co_pivot_link G hd hm hx hy (Ne.symm hne) hs px py
  have hzs := ne_of_mem_erase hz
  have hzn := mem_of_mem_erase hz
  have hno : ¬ G.Adj s z := fun hsz => not_four_clique hg hxy px.1 hxz py.1 hyz hsz
  let T := S.filter (G.Adj x)
  have hsub : ({s,z} : Finset V) ⊆ T := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact mem_filter.mpr ⟨hs,px.1⟩
    · exact mem_filter.mpr ⟨hzn,hxz⟩
  have h2 := card_le_card hsub
  rw [card_pair (Ne.symm hzs)] at h2
  change T.card + (S.filter (Bare G x)).card = 2 at hc
  have hcT : T = {s,z} := (eq_of_subset_of_card_le hsub (by rw [card_pair (Ne.symm hzs)]; omega)).symm
  have hb0 : S.filter (Bare G x) = ∅ := card_eq_zero.mp (by omega)
  have hgood : Good G (insert x S) := by
    apply (good_insert_iff ..).mpr
    refine ⟨hS,?_,?_⟩
    · intro a ha hba
      have hmem : a ∈ S.filter (Bare G x) := mem_filter.mpr ⟨ha,hba⟩
      simpa [hb0] using hmem
    · intro a ha b hb hxa hxb hab
      have haT : a ∈ T := mem_filter.mpr ⟨ha,hxa⟩
      have hbT : b ∈ T := mem_filter.mpr ⟨hb,hxb⟩
      rw [hcT] at haT hbT
      simp only [mem_insert,mem_singleton] at haT hbT
      rcases haT with rfl|rfl <;> rcases hbT with rfl|rfl
      all_goals first | exact hab.ne rfl | exact hno hab | exact hno hab.symm
  have h := hm _ hgood
  rw [card_insert_of_notMem (fun hxS => disjoint_left.mp hd hxS hx)] at h
  omega

end Clique151Pivot


namespace Clique151Pivot
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {x : V}

private theorem low_bare_symm {a b : V} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm, fun ⟨z, hzb, hza⟩ => h.2 ⟨z,hza,hzb⟩⟩

private theorem low_good_insert (hS : Good G S)
    (hB : ∀ a ∈ S, ¬ Bare G x a)
    (hT : ∀ a ∈ S, ∀ b ∈ S, G.Adj x a → G.Adj x b → ¬ G.Adj a b) :
    Good G (insert x S) := by
  classical
  constructor
  · intro a ha b hb c hc ⟨hab,hac,hbc⟩
    rcases mem_insert.mp ha with rfl|haS
    · rcases mem_insert.mp hb with rfl|hbS
      · exact G.irrefl hab
      rcases mem_insert.mp hc with rfl|hcS
      · exact G.irrefl hac
      exact hT _ hbS _ hcS hab hac hbc
    rcases mem_insert.mp hb with rfl|hbS
    · rcases mem_insert.mp hc with rfl|hcS
      · exact G.irrefl hbc
      exact hT _ haS _ hcS hab.symm hbc hac
    rcases mem_insert.mp hc with rfl|hcS
    · exact hT _ haS _ hbS hac.symm hbc.symm hab
    exact hS.1 _ haS _ hbS _ hcS ⟨hab,hac,hbc⟩
  · intro a ha b hb h
    rcases mem_insert.mp ha with rfl|haS
    · rcases mem_insert.mp hb with rfl|hbS
      · exact G.irrefl h.1
      exact hB _ hbS h
    rcases mem_insert.mp hb with rfl|hbS
    · exact hB _ haS (low_bare_symm h)
    exact hS.2 _ haS _ hbS h

private theorem low_pivot (hS : Good G S) {s : V} (hadj : G.Adj x s)
    (hB : ∀ a ∈ S, Bare G x a → a = s)
    (hT : ∀ a ∈ S, ∀ b ∈ S, G.Adj x a → G.Adj x b → G.Adj a b → a = s ∨ b = s) :
    pivot G S x s := by
  classical
  refine ⟨hadj, low_good_insert ?_ ?_ ?_⟩
  · exact ⟨fun _ ha _ hb _ hc => hS.1 _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb) _ (mem_of_mem_erase hc),
      fun _ ha _ hb => hS.2 _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb)⟩
  · exact fun a ha hh => (mem_erase.mp ha).1 (hB _ (mem_of_mem_erase ha) hh)
  · intro a ha b hb hxa hxb hab
    exact (hT _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb) hxa hxb hab).elim (mem_erase.mp ha).1 (mem_erase.mp hb).1

theorem low_and_cover (hS : Good G S) (hfail : ¬ Good G (insert x S)) :
    2 ≤ cost G S x ∧ (cost G S x ≤ 3 → ∃ s ∈ S, pivot G S x s) := by
  classical
  let N := S.filter (G.Adj x)
  let B := S.filter (Bare G x)
  have nmem {a} : a ∈ N ↔ a ∈ S ∧ G.Adj x a := mem_filter
  have bmem {a} : a ∈ B ↔ a ∈ S ∧ Bare G x a := mem_filter
  have sub : B ⊆ N := fun a ha => nmem.mpr ⟨(bmem.mp ha).1,(bmem.mp ha).2.1⟩
  have subcard := card_le_card sub
  change 2 ≤ N.card+B.card ∧ (_ → _)
  change 2 ≤ N.card+B.card ∧ (N.card+B.card ≤ 3 → _)
  by_cases hB : B.Nonempty
  · obtain ⟨s,hs⟩ := hB
    have hpos := card_pos.mpr (show B.Nonempty from ⟨s,hs⟩)
    refine ⟨by omega, fun hh => ?_⟩
    have buniq := card_le_one.mp (show B.card ≤ 1 by omega)
    refine ⟨s,(bmem.mp hs).1, low_pivot hS (bmem.mp hs).2.1 (fun a ha hb => buniq _ (bmem.mpr ⟨ha,hb⟩) _ hs) ?_⟩
    have hsz := card_erase_of_mem (sub hs)
    have uniq := card_le_one.mp (show (N.erase s).card ≤ 1 by omega)
    intro a ha b hb hxa hxb hab
    by_contra! hn
    exact hab.ne (uniq _ (mem_erase.mpr ⟨hn.1,nmem.mpr ⟨ha,hxa⟩⟩) _
      (mem_erase.mpr ⟨hn.2,nmem.mpr ⟨hb,hxb⟩⟩))
  · have nb : ∀ a ∈ S, ¬ Bare G x a := fun a ha hb => hB ⟨a,bmem.mpr ⟨ha,hb⟩⟩
    have ex : ∃ a ∈ N, ∃ b ∈ N, G.Adj a b := by
      by_contra! h
      exact hfail (low_good_insert hS nb fun a ha b hb hxa hxb => h a (nmem.mpr ⟨ha,hxa⟩) b (nmem.mpr ⟨hb,hxb⟩))
    obtain ⟨a,ha,b,hb,hab⟩ := ex
    have hcard : 1 < N.card := one_lt_card.mpr ⟨a,ha,b,hb,hab.ne⟩
    refine ⟨by omega, fun hh => ?_⟩
    have aS := (nmem.mp ha).1
    have bS := (nmem.mp hb).1
    have mk {s : V} (hs : s ∈ N)
        (h : ∀ i ∈ N, ∀ j ∈ N, G.Adj i j → i = s ∨ j = s) : ∃ z ∈ S, pivot G S x z :=
      ⟨s,(nmem.mp hs).1, low_pivot hS (nmem.mp hs).2 (fun i hi hh => (nb i hi hh).elim)
         (fun i hi j hj hxi hxj hij => h i (nmem.mpr ⟨hi,hxi⟩) j (nmem.mpr ⟨hj,hxj⟩) hij)⟩
    by_cases good : ∀ i ∈ N, ∀ j ∈ N, G.Adj i j → i = a ∨ j = a
    · exact mk ha good
    push Not at good
    obtain ⟨i,hi,j,hj,hij,hia,hja⟩ := good
    by_cases hit : ∀ u ∈ N, ∀ w ∈ N, G.Adj u w → u=b ∨ w=b
    · exact mk hb hit
    push Not at hit
    obtain ⟨u,hu,w,hw,huw,hub,hwb⟩ := hit
    have iz : ∃ c ∈ N, c ≠ a ∧ c ≠ b ∧ G.Adj b c := by
      have ac := card_erase_of_mem ha
      have bc := card_erase_of_mem (mem_erase.mpr ⟨hab.ne.symm,hb⟩ : b ∈ N.erase a)
      have unq := card_le_one.mp (show ((N.erase a).erase b).card ≤ 1 by omega)
      by_cases h : i=b
      · subst i; exact ⟨j,hj,hja,hij.ne.symm,hij⟩
      · have h' : j=b := by
          by_contra hn
          exact hij.ne (unq _ (mem_erase.mpr ⟨h,mem_erase.mpr ⟨hia,hi⟩⟩) _
            (mem_erase.mpr ⟨hn,mem_erase.mpr ⟨hja,hj⟩⟩))
        subst j; exact ⟨i,hi,hia,h,hij.symm⟩
    obtain ⟨c,hc,hca,hcb,hbc⟩ := iz
    have eq3 : N = {a,b,c} := by
      refine (eq_of_subset_of_card_le (s := {a,b,c}) (t := N) ?_ ?_).symm
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl|rfl|rfl
        · exact ha
        · exact hb
        · exact hc
      · simpa [hab.ne,hca.symm,hcb.symm] using (show N.card ≤ 3 by omega)
    have hu' : u=a ∨ u=c := by simpa [eq3,hub] using hu
    have hw' : w=a ∨ w=c := by simpa [eq3,hwb] using hw
    have hac : G.Adj a c := by
      rcases hu' with rfl|rfl <;> rcases hw' with rfl|rfl
      · exact (G.irrefl huw).elim
      · exact huw
      · exact huw.symm
      · exact (G.irrefl huw).elim
    exact (hS.1 a aS b bS c (nmem.mp hc).1 ⟨hab,hac,hbc⟩).elim

end Clique151Pivot


open Finset
open scoped Classical
namespace Erdos151Pivot

/-- Every outsider costs at least two. An outsider costing less than four is
supported by a pivot. A pivot supports at most two outsiders, and if one of
them costs two, it is the pivot's only outsider. -/
theorem pivot_count {V : Type*} [DecidableEq V] (S X : Finset V) (cost : V → ℕ)
    (can : V → V → Prop) [DecidableRel can]
    (low : ∀ x ∈ X, 2 ≤ cost x)
    (cover : ∀ x ∈ X, cost x ≤ 3 → ∃ s ∈ S, can x s)
    (capacity : ∀ s ∈ S, (X.filter fun x => can x s).card ≤ 2)
    (exclusive : ∀ x ∈ X, cost x = 2 → ∀ s ∈ S, can x s →
      (X.filter fun y => can y s).card ≤ 1) :
    4 * X.card ≤ 2 * S.card + ∑ x ∈ X, cost x := by
  classical
  let w (x : V) := 4 - cost x
  have row (x) (hx : x ∈ X) : w x ≤ ∑ s ∈ S, if can x s then w x else 0 := by
    by_cases h : cost x ≤ 3
    · obtain ⟨s, hs, hu⟩ := cover x hx h
      have z := Finset.single_le_sum (f := fun s => if can x s then w x else 0)
        (fun a (_ : a ∈ S) => Nat.zero_le _) hs
      simpa [hu] using z
    · dsimp [w]; omega
  have col (s) (hs : s ∈ S) : (∑ x ∈ X, if can x s then w x else 0) ≤ 2 := by
    rw [← Finset.sum_filter]
    let F := X.filter fun x => can x s
    by_cases h : ∃ x ∈ F, cost x = 2
    · obtain ⟨x,hx,hc⟩ := h
      have xmem := Finset.mem_filter.mp hx
      have cap := exclusive x xmem.1 hc s hs xmem.2
      have eq : F = {x} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx)
        (by simpa [F] using cap)).symm
      change (∑ y ∈ F, w y) ≤ _
      simp [eq,w,hc]
    · push Not at h
      have lim : ∀ x ∈ F, w x ≤ 1 := by
        intro x hx
        have l := low x (Finset.mem_filter.mp hx).1
        have k := h x hx
        dsimp [w]; omega
      change (∑ x ∈ F, w x) ≤ _
      calc
        _ ≤ ∑ _x ∈ F, 1 := Finset.sum_le_sum lim
        _ ≤ 2 := by simpa [F] using capacity s hs
  have hw : (∑ x ∈ X, w x) ≤ 2 * S.card := by
    calc
      _ ≤ ∑ x ∈ X, ∑ s ∈ S, if can x s then w x else 0 := Finset.sum_le_sum row
      _ = ∑ s ∈ S, ∑ x ∈ X, if can x s then w x else 0 := Finset.sum_comm
      _ ≤ ∑ _s ∈ S, 2 := Finset.sum_le_sum col
      _ = _ := by simp [Nat.mul_comm]
  have total : (∑ _x ∈ X, 4) ≤ ∑ x ∈ X, (w x + cost x) := by
    apply Finset.sum_le_sum; intro x _; dsimp [w]; omega
  simp only [Finset.sum_add_distrib,Finset.sum_const, Nat.nsmul_eq_mul] at total
  omega
end Erdos151Pivot


open Finset SimpleGraph
open scoped Classical
namespace Clique151Pivot
theorem neighborhood_cost_lower_general {n d : ℕ} (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ d)
    (v : Fin n) (hv : G.degree v = d) :
    let S := G.neighborFinset v
    let X := (insert v S)ᶜ
    4 * X.card ≤ 2 * d + ∑ x ∈ X, ((S.filter (G.Adj x)).card +
      (S.filter (fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s)).card) := by
  classical
  let S := G.neighborFinset v
  let X := (insert v S)ᶜ
  have hc : S.card = d := by simpa [S] using hv
  have hs_neighborhood := good_neighborhood G hg v
  have hd : Disjoint S X := by
    apply Finset.disjoint_left.mpr
    intro a ha hX
    exact mem_compl.mp hX (mem_insert_of_mem ha)
  have hm : ∀ U, Good G U → U.card ≤ S.card := by
    intro U hU
    rw [hc]
    exact hno U ((good_iff_free hg U).mp hU)
  have hlow (x : Fin n) (h : x ∈ X) :
      2 ≤ cost G S x ∧ (cost G S x ≤ 3 → ∃ s ∈ S, pivot G S x s) := by
    apply low_and_cover hs_neighborhood
    intro hh
    have hu := hm _ hh
    have hn : x ∉ S := fun hs => Finset.disjoint_left.mp hd hs h
    have large (U : Finset (Fin n)) (hU : ∀ a, a ∈ U ↔ a = x ∨ a ∈ S) : S.card < U.card := by
      have eqU : U = insert x S := by ext a; exact (hU a).trans mem_insert.symm
      rw [eqU,card_insert_of_notMem hn]
      omega
    exact (not_lt_of_ge hu) (large _ (fun a => @Finset.mem_insert (Fin n) (fun u w => Classical.propDecidable (u = w)) S a x))
  have h := Erdos151Pivot.pivot_count S X (cost G S) (pivot G S)
    (fun x h => (hlow x h).1)
    (fun x h => (hlow x h).2)
    (fun s hs => fiber_cap G hg hd hm hs)
    (fun x hx h s hs p => fiber_exclusive G hg hs_neighborhood hd hm hx h hs p)
  have hcost (x : Fin n) : cost G S x =
      (S.filter (G.Adj x)).card + (S.filter (fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s)).card := by
    unfold cost
    apply congrArg₂ (· + ·) <;> apply congrArg Finset.card <;> ext s <;> simp only [Finset.mem_filter,Bare]
  rw [hc] at h
  simpa only [hcost] using h

theorem neighborhood_cost_lower {n : ℕ} (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (hv : G.degree v = 11) :
    let S := G.neighborFinset v
    let X := (insert v S)ᶜ
    4 * X.card ≤ 22 + ∑ x ∈ X, ((S.filter (G.Adj x)).card +
      (S.filter (fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s)).card) :=
  neighborhood_cost_lower_general G hg hno v hv
end Clique151Pivot


open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood

theorem cost_upper_loss {n : ℕ} (G C : SimpleGraph (Fin n)) (hCG : C ≤ G)
    (hdeg : ∀ u, G.degree u ≤ 11)
    (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
    (v : Fin n) (hd : G.degree v = 11) :
    let S := G.neighborFinset v
    let X := (insert v S)ᶜ
    (∑ x ∈ X, ((S.filter (G.Adj x)).card +
      (S.filter fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s).card)) +
      (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7 * C.degree v + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 11)).card ≤ 220 := by
  classical
  let S := G.neighborFinset v
  let X := (insert v S)ᶜ
  let T := C.neighborFinset v
  let B (a b : Fin n) := G.Adj a b ∧ ¬ ∃ z, G.Adj z a ∧ G.Adj z b
  change (∑ x ∈ X, ((S.filter (G.Adj x)).card + (S.filter (B x)).card)) +
    (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7 * C.degree v + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 11)).card ≤ 220
  have hbcomm (a b : Fin n) : B a b ↔ B b a := by
    constructor <;> rintro ⟨h,h'⟩ <;> exact ⟨h.symm,fun ⟨z,h₁,h₂⟩ => h' ⟨z,h₂,h₁⟩⟩
  have htranspose (f : Fin n → Fin n → Prop) [DecidableRel f] (hs : ∀ x y, f x y ↔ f y x) :
      (∑ x ∈ X, (S.filter (f x)).card) = ∑ s ∈ S, (X.filter (f s)).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => by simp [hs x s]
  rw [sum_add_distrib,htranspose G.Adj (G.adj_comm),htranspose B hbcomm,←sum_add_distrib,←sum_add_distrib]
  let f (u : Fin n) := (X.filter (G.Adj u)).card + (X.filter (B u)).card + (S.filter (G.Adj u)).card
  change (∑ u ∈ S, f u) + 7 * C.degree v + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 11)).card ≤ 220
  have hs : S.card = 11 := (G.card_neighborFinset_eq_degree v).trans hd
  have ht : T.card = C.degree v := C.card_neighborFinset_eq_degree v
  have hTS : T ⊆ S := fun _ hu => (G.mem_neighborFinset _ _).mpr (hCG ((C.mem_neighborFinset _ _).mp hu))
  have hvX : v ∉ X := fun h => (mem_compl.mp h) (mem_insert_self _ _)
  have hnX (w : Fin n) (hw : w ∈ S) : w ∉ X := fun h => (mem_compl.mp h) (mem_insert_of_mem hw)
  have hmax (u : Fin n) (hu : u ∈ S) :
      (X.filter (G.Adj u)).card + (S.filter (G.Adj u)).card + 1 ≤ G.degree u := by
    let U := (X.filter (G.Adj u)) ∪ (S.filter (G.Adj u))
    have hsub : insert v U ⊆ G.neighborFinset u := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hu).symm
      · rcases mem_union.mp hx with hx | hx <;>
          exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2
    have hvS : v ∉ S := by simp [S]
    have hvU : v ∉ U := by
      intro h
      rcases mem_union.mp h with h | h
      · exact hvX (mem_filter.mp h).1
      · exact hvS (mem_filter.mp h).1
    have hdj : Disjoint (X.filter (G.Adj u)) (S.filter (G.Adj u)) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      exact hnX a (mem_filter.mp hb).1 (mem_filter.mp ha).1
    have h := card_le_card hsub
    rw [card_insert_of_notMem hvU,show U.card = _ from card_union_of_disjoint hdj,
        G.card_neighborFinset_eq_degree] at h
    have := hdeg u
    omega
  have h20 (u : Fin n) (hu : u ∈ S) : f u ≤ 20 := by
    have hsub : X.filter (B u) ⊆ X.filter (G.Adj u) :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
    have := card_le_card hsub
    have := hmax u hu
    have := hdeg u
    dsimp [f]
    omega
  have h13 (u : Fin n) (hu : u ∈ T) : f u + (if G.degree u < 11 then 2 else 0) ≤ 13 := by
    have hvu := (C.mem_neighborFinset _ _).mp hu
    have hdis : Disjoint (C.neighborFinset u) (X.filter (B u)) := by
      apply Finset.disjoint_left.mpr
      intro x hxu hx
      obtain ⟨z,_,_,hz₁,hz₂,_,_⟩ := htri u x ((C.mem_neighborFinset _ _).mp hxu)
      exact (mem_filter.mp hx).2.2 ⟨z,hCG hz₁,hCG hz₂⟩
    have hsub' : C.neighborFinset u ∪ X.filter (B u) ⊆ G.neighborFinset u := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · exact (G.mem_neighborFinset _ _).mpr (hCG ((C.mem_neighborFinset _ _).mp h))
      · exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2.1
    have hcount' := card_le_card hsub'
    rw [card_union_of_disjoint hdis,C.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at hcount'
    have hpos : 0 < C.degree u := (C.degree_pos_iff_exists_adj u).mpr ⟨v,hvu.symm⟩
    have := hcore u hpos
    have := hdeg u
    have := hmax u (hTS hu)
    dsimp [f]
    split_ifs <;> omega
  rw [←sum_sdiff hTS]
  have h1 := sum_le_sum (fun u (hu : u ∈ T) => h13 u hu)
  have h2 := sum_le_sum (fun u (hu : u ∈ S \ T) => h20 u (mem_sdiff.mp hu).1)
  have twocount : (∑ u ∈ T, if G.degree u < 11 then 2 else 0) =
      2 * (T.filter fun u => G.degree u < 11).card := by
    rw [←Finset.sum_filter]
    simp [Nat.mul_comm]
  rw [sum_add_distrib,twocount] at h1
  have htc := card_le_card hTS
  simp [hs,ht,card_sdiff_of_subset hTS] at h1 h2 htc
  change _ + _ + _ + 2 * (T.filter fun u => G.degree u < 11).card ≤ 220
  omega
end FullNeighborhood



open Finset SimpleGraph
open scoped Classical

namespace FullNeighborhood

theorem weak_core_profile {n : ℕ} (hn : 53 ≤ n)
    (G C : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) (hCG : C ≤ G)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (hdeg : ∀ u, G.degree u ≤ 11)
    (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
    (v : Fin n) (hd : G.degree v = 11) (hv : 0 < C.degree v) :
    let r := ((C.neighborFinset v).filter (fun u => G.degree u < 11)).card
    C.degree v = 8 ∧
      (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) + 2*r ≤ 22 ∧ r ≤ 3 := by
  classical
  let S := G.neighborFinset v
  let T := C.neighborFinset v
  let X := (insert v S)ᶜ
  have hST : T ⊆ S := fun _ ha =>
    (G.mem_neighborFinset _ _).mpr (hCG ((C.mem_neighborFinset _ _).mp ha))
  have hint : (∑ u ∈ T, (T.filter (C.Adj u)).card) ≤ ∑ u ∈ S, (S.filter (G.Adj u)).card := by
    calc
      _ ≤ ∑ u ∈ T, (S.filter (G.Adj u)).card :=
        sum_le_sum fun u _ => card_le_card (fun _ h =>
          mem_filter.mpr ⟨hST (mem_filter.mp h).1, hCG (mem_filter.mp h).2⟩)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hST (fun _ _ _ => Nat.zero_le _)
  have hmin (u : Fin n) (hu : u ∈ T) : 2 ≤ (T.filter (C.Adj u)).card := by
    obtain ⟨w,z,hwz,hwv,hwu,hzv,hzu⟩ := htri v u ((C.mem_neighborFinset _ _).mp hu)
    have hw : w ∈ T.filter (C.Adj u) :=
      mem_filter.mpr ⟨(C.mem_neighborFinset _ _).mpr hwv.symm,hwu.symm⟩
    have hz : z ∈ T.filter (C.Adj u) :=
      mem_filter.mpr ⟨(C.mem_neighborFinset _ _).mpr hzv.symm,hzu.symm⟩
    exact (Finset.one_lt_card.mpr ⟨w,hw,z,hz,hwz⟩)
  have hmin' : 2 * C.degree v ≤ ∑ u ∈ T, (T.filter (C.Adj u)).card := by
    calc
      2 * C.degree v = ∑ _ ∈ T, 2 := by simp [T,Nat.mul_comm]
      _ ≤ _ := sum_le_sum hmin
  have hcard : X.card = n-12 := by
    simp [X,card_compl,S,hd]
    omega
  have hl := Clique151Pivot.neighborhood_cost_lower G hg hno v hd
  have hh := cost_upper_loss G C hCG hdeg hcore htri v hd
  let total := ∑ x ∈ X, ((S.filter (G.Adj x)).card +
      (S.filter fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s).card)
  let r := (T.filter (fun u => G.degree u < 11)).card
  change 4*X.card ≤ 22+total at hl
  rw [hcard] at hl
  change total + (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7*C.degree v + 2*r ≤ 220 at hh
  have hc := hcore v hv
  have h8 : C.degree v = 8 := by omega
  change C.degree v = 8 ∧ (∑ u ∈ T, (T.filter (C.Adj u)).card) + 2*r ≤ 22 ∧ r ≤ 3
  exact ⟨h8, by omega, by omega⟩

end FullNeighborhood

open Finset
open scoped BigOperators Classical
noncomputable section
private lemma localRank_both_signs {E : Type*} (s : Finset E) (z : E → ℚ)
    (htot : ∑ i ∈ s, z i = 0) (hnz : ∃ i ∈ s, z i ≠ 0) :
    (∃ i ∈ s, 0 < z i) ∧ ∃ j ∈ s, z j < 0 := by
  obtain ⟨i, hi, hne⟩ := hnz
  constructor
  · by_contra! hle
    have hneg : ∑ j ∈ s, -z j = 0 := by simp [htot]
    have h0 := (sum_eq_zero_iff_of_nonneg (fun j hj => neg_nonneg.mpr (hle j hj))).mp hneg i hi
    exact hne (neg_eq_zero.mp h0)
  · by_contra! hge
    exact hne ((sum_eq_zero_iff_of_nonneg hge).mp htot i hi)

theorem OMA.restricted_row_density {E T : Type*} [Fintype E] [Fintype T] (row : T → Finset E)
    (hram : ¬ ∃ c : E → Bool, ∀ t, (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (hmin : ∀ e : E, ∃ c : E → Bool, ∀ t, e ∉ row t →
      (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (S : Finset E) : S.card ≤ (univ.filter (fun t => ¬ Disjoint (row t) S)).card := by
  classical
  let U := univ.filter (fun t => ¬ Disjoint (row t) S)
  let weight (f : S → ℚ) (i : E) := if h : i ∈ S then f ⟨i,h⟩ else 0
  let A : (S → ℚ) →ₗ[ℚ] (U → ℚ) :=
    { toFun := fun f t => ∑ i ∈ row t, weight f i
      map_add' := by
        intro f g
        ext t
        change (∑ i ∈ row t, weight (f + g) i) = (∑ i ∈ row t, weight f i) + ∑ i ∈ row t, weight g i
        rw [← Finset.sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        by_cases h : i ∈ S <;> simp [weight,h]
      map_smul' := by
        intro r f
        ext t
        change (∑ i ∈ row t, weight (r • f) i) = r * ∑ i ∈ row t, weight f i
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro i hi
        by_cases h : i ∈ S <;> simp [weight,h] }
  have htriv : ∀ z, A z = 0 → z = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨e, he⟩ : ∃ e, z e ≠ 0 := by
      by_contra! hall
      exact hne (funext hall)
    have he' : weight z e ≠ 0 := by simpa [weight,e.property] using he
    obtain ⟨c, hc⟩ := hmin e
    let c' (i : E) : Bool := if weight z i = 0 then c i else decide (0 < weight z i)
    apply hram
    refine ⟨c', fun t => ?_⟩
    by_cases h0 : ∀ i ∈ row t, weight z i = 0
    · obtain ⟨⟨i, hi, hci⟩, ⟨j, hj, hcj⟩⟩ := hc t (fun h => he' (h0 e h))
      exact ⟨⟨i, hi, by simp [c', h0 i hi, hci]⟩, ⟨j, hj, by simp [c', h0 j hj, hcj]⟩⟩
    · push Not at h0
      obtain ⟨i,hi,hzi⟩ := h0
      have his : i ∈ S := by by_contra hn; simp [weight,hn] at hzi
      have ht : t ∈ U := mem_filter.mpr ⟨mem_univ _, fun h => disjoint_left.mp h hi his⟩
      have hsum : ∑ x ∈ row t, weight z x = 0 := congrFun hz ⟨t,ht⟩
      obtain ⟨⟨i, hi, hpos⟩, ⟨j, hj, hneg⟩⟩ := localRank_both_signs (row t) (weight z) hsum ⟨i,hi,hzi⟩
      exact ⟨⟨i, hi, by simp [c', hpos.ne', hpos]⟩, ⟨j, hj, by simp [c', hneg.ne, hneg.not_gt]⟩⟩
  have hinj : Function.Injective A := fun x y hxy =>
    sub_eq_zero.mp (htriv (x - y) (by simp [map_sub, hxy]))
  simpa only [Module.finrank_pi, Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hinj


open Finset SimpleGraph
open scoped Classical
noncomputable section

def OMA.TriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)


namespace Clique151Rank
variable {n : ℕ} (C : SimpleGraph (Fin n))
abbrev CE := {e : Sym2 (Fin n) // e ∈ C.edgeFinset}
abbrev CT := {t : Finset (Fin n) // t ∈ C.cliqueFinset 3}
def pairs (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) := t.sym2.filter (fun e => ¬ e.IsDiag)
def row (t : CT C) : Finset (CE C) := (pairs t.val).subtype (· ∈ C.edgeFinset)
lemma hmem_pairs {t : Finset (Fin n)} {a b : Fin n} :
    s(a, b) ∈ pairs t ↔ a ∈ t ∧ b ∈ t ∧ a ≠ b := by simp [pairs, and_assoc]
lemma hpairs_edge (t : CT C) {e : Sym2 (Fin n)} (he : e ∈ pairs t.val) : e ∈ C.edgeFinset := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨ha, hb, hab⟩ := hmem_pairs.mp he
    have ht3 : C.IsNClique 3 t.val := (C.mem_cliqueFinset_iff).mp t.property
    exact C.mem_edgeFinset.mpr (ht3.1 ha hb hab)
lemma harrow (h : ¬ OMA.TriangleEdgeColorable C) :
    ¬ ∃ c : CE C → Bool, ∀ t : CT C,
       (∃ i ∈ row C t, c i = true) ∧ ∃ j ∈ row C t, c j = false := by
  classical
  rintro ⟨c, hc⟩
  apply h
  refine ⟨fun e => if h : e ∈ C.edgeFinset then c ⟨e, h⟩ else false, fun t ht => ?_⟩
  let t' : CT C := ⟨t, C.mem_cliqueFinset_iff.mpr ht⟩
  obtain ⟨⟨⟨e, he⟩, her, hce⟩, ⟨⟨f, hf⟩, hfr, hcf⟩⟩ := hc t'
  have hep : e ∈ pairs t := Finset.mem_subtype.mp her
  have hfp : f ∈ pairs t := Finset.mem_subtype.mp hfr
  constructor
  · induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨ha, hb, hab⟩ := hmem_pairs.mp hep
      exact ⟨a, ha, b, hb, hab, by simpa [he] using hce⟩
  · induction f using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨ha, hb, hab⟩ := hmem_pairs.mp hfp
      exact ⟨a, ha, b, hb, hab, by simpa [hf] using hcf⟩
lemma deletion (hdelE : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e})) :
    ∀ e : CE C, ∃ c : CE C → Bool, ∀ t : CT C, e ∉ row C t →
      (∃ i ∈ row C t, c i = true) ∧ ∃ j ∈ row C t, c j = false := by
  classical
  intro e
  obtain ⟨c, hc⟩ := hdelE e.val (C.mem_edgeFinset.mp e.property)
  refine ⟨fun x => c x.val, fun t hnot => ?_⟩
  have ht3 : C.IsNClique 3 t.val := C.mem_cliqueFinset_iff.mp t.property
  have hsurv : (C.deleteEdges {e.val}).IsNClique 3 t.val := by
    refine ⟨?_, ht3.2⟩
    intro a ha b hb hab
    refine SimpleGraph.deleteEdges_adj.mpr ⟨ht3.1 ha hb hab, ?_⟩
    intro heq
    change s(a, b) = e.val at heq
    apply hnot
    refine Finset.mem_subtype.mpr ?_
    rw [← heq]
    exact hmem_pairs.mpr ⟨ha, hb, hab⟩
  obtain ⟨⟨a, ha, b, hb, hab, htrue⟩, ⟨a', ha', b', hb', hab', hfalse⟩⟩ := hc t.val hsurv
  have hp1 : s(a, b) ∈ pairs t.val := hmem_pairs.mpr ⟨ha, hb, hab⟩
  have hp2 : s(a', b') ∈ pairs t.val := hmem_pairs.mpr ⟨ha', hb', hab'⟩
  exact ⟨⟨⟨s(a, b), hpairs_edge C t hp1⟩, Finset.mem_subtype.mpr hp1, htrue⟩,
         ⟨⟨s(a', b'), hpairs_edge C t hp2⟩, Finset.mem_subtype.mpr hp2, hfalse⟩⟩

def selected (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)
def selSub (A : Finset (Fin n)) : Finset (CE C) := (selected C A).subtype (· ∈ C.edgeFinset)
lemma selCard (A : Finset (Fin n)) : (selSub C A).card = (selected C A).card := by
  classical
  have hs : ∀ e ∈ selected C A, e ∈ C.edgeFinset := fun _ he => (mem_filter.mp he).1
  calc
    (selSub C A).card = ((selected C A).filter (· ∈ C.edgeFinset)).card := card_subtype _ _
    _ = _ := congrArg Finset.card (filter_eq_self.mpr hs)

def trHit (A : Finset (Fin n)) := (C.cliqueFinset 3).filter (fun t => ¬ Disjoint t A)
lemma mapHitFrom (A : Finset (Fin n)) (u : CT C) (hn : ¬ Disjoint (row C u) (selSub C A)) : u.val ∈ trHit C A := by
  classical
  obtain ⟨e,her,hes⟩ := Finset.not_disjoint_iff.mp hn
  have he0 : e.val ∈ selected C A := mem_subtype.mp hes
  have hx : ∃ a ∈ A, a ∈ e.val := (mem_filter.mp he0).2
  obtain ⟨a,haA,hae⟩ := hx
  have hep : e.val ∈ pairs u.val := mem_subtype.mp her
  have hep' : e.val ∈ u.val.sym2 := (mem_filter.mp hep).1
  have hat : a ∈ u.val := Finset.mem_sym2_iff.mp hep' a hae
  exact Finset.mem_filter.mpr ⟨u.property, fun hd => disjoint_left.mp hd hat haA⟩

end Clique151Rank

theorem OMA.restricted_row_density_mapped {E T Z : Type*} [Fintype E] [Fintype T]
    (row : T → Finset E)
    (hram : ¬ ∃ c : E → Bool, ∀ t, (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (hmin : ∀ e : E, ∃ c : E → Bool, ∀ t, e ∉ row t →
       (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (S : Finset E) (V : Finset Z) (f : T → Z) (hf : Function.Injective f)
    (hm : ∀ t, ¬ Disjoint (row t) S → f t ∈ V) : S.card ≤ V.card := by
  classical
  apply (OMA.restricted_row_density row hram hmin S).trans
  apply Finset.card_le_card_of_injOn f
  · intro t ht
    exact hm t (Finset.mem_filter.mp ht).2
  · exact hf.injOn

open Clique151Rank

theorem OMA.ramsey_core_incident_triangle_count {n : ℕ} (C : SimpleGraph (Fin n))
    (hramC : ¬ OMA.TriangleEdgeColorable C)
    (hdelE : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (A : Finset (Fin n)) :
    (selected C A).card ≤ (trHit C A).card := by
  classical
  apply (selCard C A).symm.le.trans
  exact @OMA.restricted_row_density_mapped (CE C) (CT C) (Finset (Fin n))
    (Finset.Subtype.fintype C.edgeFinset) (Finset.Subtype.fintype (C.cliqueFinset 3))
    (row C) (harrow C hramC) (deletion C hdelE) (selSub C A) (trHit C A)
    Subtype.val Subtype.val_injective (mapHitFrom C A)



open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace Clique151Rank

def endsIn {n : ℕ} (A : Finset (Fin n)) (e : Sym2 (Fin n)) :=
  A.filter (fun a => a ∈ e)
def crossEdges {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  (selected C A).filter (fun e => (endsIn A e).card = 1)
def triangleType {n : ℕ} (A t : Finset (Fin n)) :=
  A.filter (fun a => a ∈ t)
def typeTwo {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  (trHit C A).filter (fun t => (triangleType A t).card = 2)

private lemma card_plus_deficit {T : Type*} (D : Finset T) (f : T → ℕ) (k : ℕ)
    (h : ∀ t ∈ D, f t = k ∨ f t = k+1) :
    (∑ t ∈ D, f t) + (D.filter (fun t => f t = k)).card = (k+1)*D.card := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    have hm := h i (mem_insert_self _ _)
    have hh : ∀ t ∈ D, f t = k ∨ f t = k+1 := fun t ht => h t (mem_insert_of_mem ht)
    have hsum := ih hh
    have hni : i ∉ D.filter (fun t => f t = k) := fun ht => hi (mem_filter.mp ht).1
    rcases hm with hm|hm <;> simp [Finset.filter_insert, hi,hm,hni,Nat.mul_add] <;> omega

private lemma sum_incidence {V T : Type*} (A : Finset V) (D : Finset T)
    (r : V → T → Prop) [∀ v t, Decidable (r v t)] :
    (∑ a ∈ A, (D.filter (r a)).card) = ∑ t ∈ D, (A.filter (fun a => r a t)).card :=
  sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r

theorem selected_edge_identity {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    (∑ a ∈ A, C.degree a) + (crossEdges C A).card = 2*(selected C A).card := by
  classical
  have hv (a : Fin n) (ha : a ∈ A) :
      C.degree a = ((selected C A).filter (fun e => a ∈ e)).card := by
    rw [← C.card_incidenceFinset_eq_degree, C.incidenceFinset_eq_filter]
    apply congrArg Finset.card
    ext e
    simp only [selected,mem_filter]
    constructor
    · intro ⟨he, hae⟩
      exact ⟨⟨he, a, ha, hae⟩, hae⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [sum_congr rfl hv, sum_incidence A (selected C A) (fun a e => a ∈ e)]
  apply card_plus_deficit (selected C A) (fun e => (endsIn A e).card) 1
  intro e he
  obtain ⟨he',⟨a,ha,hae⟩⟩ := mem_filter.mp he
  have pos : 0 < (endsIn A e).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hae⟩⟩
  have sub : endsIn A e ⊆ e.toFinset := fun _ h => Sym2.mem_toFinset.mpr (mem_filter.mp h).2
  have hb := card_le_card sub
  rw [Sym2.card_toFinset_of_not_isDiag e (C.not_isDiag_of_mem_edgeFinset he')] at hb
  omega

theorem selected_triangle_identity {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (atleastTwo : ∀ t ∈ trHit C A, 2 ≤ (triangleType A t).card) :
    (∑ a ∈ A, ((C.cliqueFinset 3).filter (fun t => a ∈ t)).card) + (typeTwo C A).card
      = 3*(trHit C A).card := by
  classical
  have hv (a : Fin n) (ha : a ∈ A) :
      ((C.cliqueFinset 3).filter (fun t => a ∈ t)).card =
        ((trHit C A).filter (fun t => a ∈ t)).card := by
    apply congrArg Finset.card
    ext t
    simp only [trHit, mem_filter]
    constructor
    · intro ⟨ht,hat⟩
      exact ⟨⟨ht, fun hd => disjoint_left.mp hd hat ha⟩,hat⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [sum_congr rfl hv, sum_incidence A (trHit C A) (fun a t => a ∈ t)]
  apply card_plus_deficit (trHit C A) (fun t => (triangleType A t).card) 2
  intro t ht
  have hlow := atleastTwo t ht
  have hcard := (C.mem_cliqueFinset_iff.mp (mem_filter.mp ht).1).2
  have hsub : triangleType A t ⊆ t := fun _ h => (mem_filter.mp h).2
  have hb := card_le_card hsub
  omega

end Clique151Rank


open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace Clique151Rank
variable {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))

private lemma ends_of_edge {a b : Fin n} (ha : a ∈ A) (hab : a ≠ b) :
    (endsIn A s(a,b)).card = if b ∈ A then 2 else 1 := by
  classical
  by_cases hb : b ∈ A
  · have heq : endsIn A s(a,b) = {a,b} := by
      ext v
      simp only [endsIn,mem_filter,Sym2.mem_iff,mem_insert,mem_singleton]
      exact ⟨And.right,fun h => ⟨h.elim (fun h => h ▸ ha) (fun h => h ▸ hb),h⟩⟩
    simp [heq,hb,hab]
  · have heq : endsIn A s(a,b) = {a} := by
      ext v
      simp only [endsIn,mem_filter,Sym2.mem_iff,mem_singleton]
      exact ⟨fun h => h.2.resolve_right (fun eq => hb (eq ▸ h.1)),
        fun eq => ⟨eq ▸ ha,Or.inl eq⟩⟩
    simp [heq,hb]

private lemma vertex_cross_card (a : Fin n) (ha : a ∈ A) :
    ((C.neighborFinset a).filter (· ∉ A)).card =
      ((crossEdges C A).filter (fun e => a ∈ e)).card := by
  classical
  let embed : Fin n ↪ Sym2 (Fin n) := ⟨fun b => s(a,b),fun _ _ h => Sym2.congr_right.mp h⟩
  have eqs : ((C.neighborFinset a).filter (· ∉ A)).map embed =
      (crossEdges C A).filter (fun e => a ∈ e) := by
    ext e
    constructor
    · intro hm
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hm
      obtain ⟨hnb,hba⟩ := mem_filter.mp hb
      have hab := (C.mem_neighborFinset a b).mp hnb
      have ham : a ∈ s(a,b) := Sym2.mem_iff.mpr (Or.inl rfl)
      have hs : s(a,b) ∈ selected C A := mem_filter.mpr ⟨C.mem_edgeFinset.mpr hab,a,ha,ham⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs,by change (endsIn A s(a,b)).card = 1; rw [ends_of_edge A ha hab.ne, if_neg hba]⟩,ham⟩
    · intro h
      obtain ⟨hcross,hae⟩ := mem_filter.mp h
      obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp hae
      obtain ⟨hsel,hcard⟩ := mem_filter.mp hcross
      have hab : C.Adj a b := C.mem_edgeFinset.mp (mem_filter.mp hsel).1
      have hb : b ∉ A := by intro hbin; simp [ends_of_edge A ha hab.ne,hbin] at hcard
      exact mem_map.mpr ⟨b,mem_filter.mpr ⟨(C.mem_neighborFinset a b).mpr hab,hb⟩,rfl⟩
  exact (card_map _).symm.trans (congrArg Finset.card eqs)

theorem crossing_sum_identity :
    (∑ a ∈ A, ((C.neighborFinset a).filter (· ∉ A)).card) = (crossEdges C A).card := by
  classical
  calc
    _ = ∑ a ∈ A, ((crossEdges C A).filter (fun e => a ∈ e)).card :=
      sum_congr rfl (vertex_cross_card C A)
    _ = ∑ e ∈ crossEdges C A, (endsIn A e).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (a : Fin n) (e : Sym2 (Fin n)) => a ∈ e)
    _ = ∑ _e ∈ crossEdges C A, 1 := sum_congr rfl (fun _ he => (mem_filter.mp he).2)
    _ = _ := by simp

end Clique151Rank


open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace Clique151Rank

/-- Through a vertex in A, a triangle with two vertices outside A is
determined by the pair of its neighbors outside A. -/
theorem local_low_pairs {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (a : Fin n) (ha : a ∈ A) :
    (((C.cliqueFinset 3).filter (fun t => a ∈ t)).filter
      (fun t => (t.filter (· ∉ A)).card = 2)).card ≤
    ((C.neighborFinset a).filter (· ∉ A)).card.choose 2 := by
  classical
  rw [← Finset.card_powersetCard]
  apply Finset.card_le_card_of_injOn (fun t => t.erase a)
  · intro t h
    obtain ⟨ht,hcount⟩ := Finset.mem_filter.mp h
    obtain ⟨htri,hat⟩ := Finset.mem_filter.mp ht
    obtain ⟨hcl,hcard⟩ := C.mem_cliqueFinset_iff.mp htri
    have htwo : (t.erase a).card = 2 := by
      rw [Finset.card_erase_of_mem hat,hcard]
    have hsub : t.filter (· ∉ A) ⊆ t.erase a := by
      intro x hx
      obtain ⟨hxt,hxA⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_erase.mpr ⟨fun he => hxA (he ▸ ha),hxt⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    refine Finset.mem_powersetCard.mpr ⟨?_,htwo⟩
    intro x hx
    obtain ⟨hxa,hxt⟩ := Finset.mem_erase.mp hx
    have hxf : x ∈ t.filter (· ∉ A) := by rw [heq]; exact hx
    have hxA := (Finset.mem_filter.mp hxf).2
    exact Finset.mem_filter.mpr ⟨(C.mem_neighborFinset _ _).mpr (hcl hat hxt hxa.symm),hxA⟩
  · intro t ht u hu htu
    apply Finset.erase_injOn' a _ _ htu
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2

end Clique151Rank

open Finset SimpleGraph
open scoped Classical

namespace Clique151Rank

theorem high_spokes_bound {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (a : Fin n) (ha : a ∈ A) (hc : C.degree a = 8)
    (htri : ∀ u, C.Adj a u → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w u ∧ C.Adj z a ∧ C.Adj z u) :
    let T := (C.cliqueFinset 3).filter (fun t => a ∈ t)
    let r := ((C.neighborFinset a).filter (fun u => u ∉ A)).card
    (∑ t ∈ T, (t.filter (fun u => u ∉ A)).card) + 2*(8-r) ≤ 2*T.card := by
  classical
  let T := (C.cliqueFinset 3).filter (fun t => a ∈ t)
  let H := (C.neighborFinset a).filter (fun u => u ∈ A)
  let r := ((C.neighborFinset a).filter (fun u => u ∉ A)).card
  have hcH : H.card + r = 8 := by
    simpa [H, r, hc] using
      (card_filter_add_card_filter_not (s := C.neighborFinset a) (fun u => u ∈ A))
  have hs (u : Fin n) (hu : u ∈ H) : 2 ≤ (T.filter (fun t => u ∈ t)).card := by
    have h : C.Adj a u := (C.mem_neighborFinset _ _).mp (mem_filter.mp hu).1
    obtain ⟨w,z,hwz,hw1,hw2,hz1,hz2⟩ := htri u h
    have he (x : Fin n) (hx1 : C.Adj x a) (hx2 : C.Adj x u) :
        ({a,u,x} : Finset (Fin n)) ∈ T.filter (fun t => u ∈ t) := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨C.mem_cliqueFinset_iff.mpr ?_,by simp⟩,by simp⟩
      exact C.is3Clique_triple_iff.mpr ⟨h,hx1.symm,hx2.symm⟩
    refine one_lt_card.mpr ⟨_,he w hw1 hw2,_,he z hz1 hz2,?_⟩
    intro heq
    have hh : w ∈ ({a,u,z} : Finset (Fin n)) := heq ▸ (by simp : w ∈ ({a,u,w} : Finset (Fin n)))
    simpa [hw1.ne,hw2.ne,hwz] using hh
  have heach (t : Finset (Fin n)) (ht : t ∈ T) :
      (t.filter (fun u => u ∉ A)).card + (H.filter (fun u => u ∈ t)).card = 2 := by
    have hat := (mem_filter.mp ht).2
    have hct := C.mem_cliqueFinset_iff.mp (mem_filter.mp ht).1
    have hlow : t.filter (fun u => u ∉ A) = (t.erase a).filter (fun u => u ∉ A) := by
      ext u
      simp only [mem_filter,mem_erase]
      constructor
      · rintro ⟨hut,huA⟩
        exact ⟨⟨fun he => huA (he ▸ ha),hut⟩,huA⟩
      · exact fun h => ⟨h.1.2,h.2⟩
    have hhigh : H.filter (fun u => u ∈ t) = (t.erase a).filter (fun u => u ∈ A) := by
      ext u
      simp only [H,mem_filter,mem_erase,C.mem_neighborFinset]
      constructor
      · exact fun ⟨⟨hau,huA⟩,hut⟩ => ⟨⟨hau.ne.symm,hut⟩,huA⟩
      · exact fun ⟨⟨hua,hut⟩,huA⟩ => ⟨⟨hct.1 hat hut hua.symm,huA⟩,hut⟩
    rw [hlow,hhigh,Nat.add_comm,card_filter_add_card_filter_not,card_erase_of_mem hat,hct.2]
  have hdouble : (∑ u ∈ H, (T.filter (fun t => u ∈ t)).card) =
      ∑ t ∈ T, (H.filter (fun u => u ∈ t)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (u : Fin n) (t : Finset (Fin n)) => u ∈ t)
  have hsum := sum_le_sum hs
  rw [hdouble] at hsum
  simp only [sum_const,smul_eq_mul] at hsum
  have heq := sum_congr rfl heach
  rw [sum_add_distrib] at heq
  simp only [sum_const, smul_eq_mul] at heq
  change (∑ t ∈ T, (t.filter (fun u => u ∉ A)).card) + 2*(8-r) ≤ 2*T.card
  omega

end Clique151Rank

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Clique151Rank

def triangleWeight {n : ℕ} (A t : Finset (Fin n)) : ℕ :=
  2 + (t.filter (· ∉ A)).card + (if (t.filter (· ∉ A)).card = 2 then 2 else 0)

theorem local_weight_sum {n : ℕ} (A : Finset (Fin n)) (T : Finset (Finset (Fin n))) :
    (∑ t ∈ T, triangleWeight A t) =
      2*T.card + (∑ t ∈ T, (t.filter (· ∉ A)).card) +
      2*(T.filter (fun t => (t.filter (· ∉ A)).card = 2)).card := by
  classical
  simp only [triangleWeight,sum_add_distrib]
  rw [←sum_filter]
  simp [Nat.mul_comm]

theorem global_weight_sum {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    (∑ a ∈ A, ∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), triangleWeight A t) =
      6*(trHit C A).card := by
  classical
  have heq (a : Fin n) (ha : a ∈ A) : (C.cliqueFinset 3).filter (fun t => a ∈ t) =
      (trHit C A).filter (fun t => a ∈ t) := by
    ext t
    simp only [trHit,mem_filter]
    exact ⟨fun h => ⟨⟨h.1, fun hd => disjoint_left.mp hd h.2 ha⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  have dbl : (∑ a ∈ A, ∑ t ∈ (trHit C A).filter (fun t => a ∈ t), triangleWeight A t) =
       ∑ t ∈ trHit C A, ∑ a ∈ (A.filter (fun a => a ∈ t)), triangleWeight A t :=
    sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow (fun (a : Fin n) (t : Finset (Fin n)) => a ∈ t)
      (fun _ t => triangleWeight A t)
  calc
    _ = _ := sum_congr rfl (fun a ha => by rw [heq a ha])
    _ = _ := dbl
    _ = ∑ _t ∈ trHit C A, 6 := by
      apply sum_congr rfl
      intro t ht
      have hc := (C.mem_cliqueFinset_iff.mp (mem_filter.mp ht).1).2
      obtain ⟨a,hat,haa⟩ := not_disjoint_iff.mp (mem_filter.mp ht).2
      have haPos : 0 < (A.filter (fun x => x ∈ t)).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨haa,hat⟩⟩
      have ksum := card_filter_add_card_filter_not (s:=t) (fun b => b ∈ A)
      have commute : t.filter (· ∈ A) = A.filter (· ∈ t) := by ext; simp [and_comm]
      rw [commute,hc] at ksum
      have kcases : (t.filter (· ∉ A)).card = 0 ∨ (t.filter (· ∉ A)).card = 1 ∨ (t.filter (· ∉ A)).card = 2 := by omega
      rcases kcases with hk|hk|hk
      · have hi : (A.filter (· ∈ t)).card = 3 := by omega
        simp [triangleWeight,hk,hi]
      · have hi : (A.filter (· ∈ t)).card = 2 := by omega
        simp [triangleWeight,hk,hi]
      · have hi : (A.filter (· ∈ t)).card = 1 := by omega
        simp [triangleWeight,hk,hi]
    _ = _ := by simp [Nat.mul_comm]

theorem local_weight_numeric {e r g h : ℕ}
    (total : e+r ≤ 11) (minimum : 8 ≤ e) (high : g+2*(8-r) ≤ 2*e)
    (pairs : h ≤ r.choose 2) (emptyLow : r=0 → g=0) : 2*e+g+2*h+1 ≤ 24+3*r := by
  have rr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases rr with rfl|rfl|rfl|rfl <;> norm_num [Nat.choose] at pairs emptyLow <;> omega

theorem weighted_rank_conflict {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hram : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (hne : A.Nonempty) (deg : ∀ a ∈ A, C.degree a = 8)
    (localBound : ∀ a ∈ A, (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), triangleWeight A t) + 1
      ≤ 24+3*((C.neighborFinset a).filter (· ∉ A)).card) : False := by
  classical
  have pos := card_pos.mpr hne
  have ec := selected_edge_identity C A
  rw [sum_congr rfl deg] at ec
  have L := sum_le_sum localBound
  rw [sum_add_distrib,sum_add_distrib,global_weight_sum C A,←Finset.mul_sum,crossing_sum_identity C A] at L
  simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at L ec
  have rank := OMA.ramsey_core_incident_triangle_count C hram hdel A
  omega
end Clique151Rank


open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Clique151Rank

theorem weighted_core_contradiction {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hram : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (hne : A.Nonempty) (deg : ∀ a ∈ A, C.degree a = 8)
    (tri : ∀ a ∈ A, ((C.cliqueFinset 3).filter (fun t => a ∈ t)).card +
        ((C.neighborFinset a).filter (· ∉ A)).card ≤ 11)
    (two : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b) : False := by
  classical
  apply weighted_rank_conflict C A hram hdel hne deg
  intro a ha
  let T := (C.cliqueFinset 3).filter (fun t => a ∈ t)
  let B := (C.neighborFinset a).filter (· ∉ A)
  change (∑ t ∈ T, triangleWeight A t) + 1 ≤ 24+3*B.card
  rw [local_weight_sum]
  apply local_weight_numeric (tri a ha) _ (high_spokes_bound C A a ha (deg a ha) (two a))
    (local_low_pairs C A a ha)
  · intro hB
    change B.card = 0 at hB
    apply sum_eq_zero
    intro t ht
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro u hu hnot
    obtain ⟨htC,hat⟩ := mem_filter.mp ht
    have cl := C.mem_cliqueFinset_iff.mp htC
    have au : a ≠ u := fun heq => hnot (heq ▸ ha)
    have hmem : u ∈ B := mem_filter.mpr ⟨(C.mem_neighborFinset _ _).mpr (cl.1 hat hu au),hnot⟩
    exact Finset.notMem_empty u (card_eq_zero.mp hB ▸ hmem)
  · have mi := high_spokes_bound C univ a (mem_univ _) (deg a ha) (two a)
    dsimp only at mi
    simp only [mem_univ, not_true_eq_false, filter_false,card_empty,sum_const_zero,Nat.sub_zero,
      Nat.reduceMul,zero_add] at mi
    change 8 ≤ T.card
    change 16 ≤ 2*T.card at mi
    omega
end Clique151Rank


namespace FullNeighborhood.Case53Support

open Finset SimpleGraph
open scoped Classical

private def Link7Prop : Prop :=
  ∀ (k : ℕ) (L : SimpleGraph (Fin k)), k ≤ 7 → L.CliqueFree 3 →
    ∀ c : Fin k → Fin k → Bool, (∀ x y, c x y = c y x) →
      ∃ d : Fin k → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y)

private theorem link7_from_imported : Link7Prop := by
  intro k L hk htf c hc
  let cs : Sym2 (Fin k) → Bool := Sym2.lift ⟨c, hc⟩
  have hcard : Fintype.card (Fin k) ≤ 7 := by simpa using hk
  obtain ⟨col, hcol⟩ := Erdos151ThresholdTwelve.CoreDensity.small_link_extension L htf hcard cs
  refine ⟨col, ?_⟩
  intro x y hxy hbad
  exact hcol x y hxy ⟨hbad.1.symm, hbad.2.symm⟩

private lemma transversal_le_of_free {n k : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (hk : k ≤ S.card)
    (hfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ S) :
    G.cliqueTransversalNumber ≤ n - k := by
  classical
  have hT : G.IsCliqueTransversal Sᶜ := by
    intro K hK
    by_contra! h
    apply hfree K hK
    intro x hx
    exact not_not.mp (by simpa only [mem_compl] using h x hx)
  have hle : G.cliqueTransversalNumber ≤ Sᶜ.card := csInf_le' ⟨Sᶜ, hT, rfl⟩
  rw [card_compl, Fintype.card_fin] at hle
  exact hle.trans (Nat.sub_le_sub_left hk n)

private lemma free_of_subset {V : Type*} {G : SimpleGraph V} {S T : Finset V}
    (hST : S ⊆ T) (hT : ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ T) :
    ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ S :=
  fun K hK hKS => hT K hK (hKS.trans hST)

private lemma free_of_indep {V : Type*} {G : SimpleGraph V} {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) :
    ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ I := by
  intro K hK hKI
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hK.2
  exact hI (hKI ha) (hKI hb) hab (hK.1.1 ha hb hab)

private lemma free_of_neighbor_subset {V : Type*} {G : SimpleGraph V} {v : V} {S : Finset V}
    (hS : ∀ u ∈ S, G.Adj v u) :
    ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ S := by
  classical
  intro K hK hKS
  have hcl : G.IsClique (↑(insert v K) : Set V) := by
    rw [coe_insert]
    exact hK.1.1.insert (fun u hu _ => hS u (hKS hu))
  have hv : v ∈ K := hK.1.2 hcl (subset_insert v K) (mem_insert_self v K)
  exact G.irrefl (hS v (hKS hv))

private lemma not_four_clique {V : Type*} {G : SimpleGraph V} (hG : G.CliqueFree 4)
    {v a b c : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  classical
  apply hG {v, a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hva
    · exact hvb
    · exact hvc
    · exact hva.symm
    · exact (hxy rfl).elim
    · exact hab
    · exact hac
    · exact hvb.symm
    · exact hab.symm
    · exact (hxy rfl).elim
    · exact hbc
    · exact hvc.symm
    · exact hac.symm
    · exact hbc.symm
    · exact (hxy rfl).elim
  · have hv1 : v ∉ ({a, b, c} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hva.ne, hvb.ne, hvc.ne⟩
    have ha1 : a ∉ ({b, c} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab.ne, hac.ne⟩
    rw [card_insert_of_notMem hv1, card_insert_of_notMem ha1, card_pair hbc.ne]

private lemma free_iff_no_tri_no_lone {V : Type*} {G : SimpleGraph V}
    (hG : G.CliqueFree 4) (S : Finset V) :
    (∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ S) ↔
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) := by
  classical
  constructor
  · intro hfree
    refine ⟨?_, ?_⟩
    · intro a ha b hb c hc ⟨hab, hac, hbc⟩
      have h3 : G.IsNClique 3 {a, b, c} :=
        is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩
      have hmax : Maximal (fun t : Finset V => G.IsClique (t : Set V)) {a, b, c} := by
        refine ⟨h3.1, ?_⟩
        intro t ht hsub x hx
        by_contra hx3
        have ha' : a ∈ t := hsub (by simp)
        have hb' : b ∈ t := hsub (by simp)
        have hc' : c ∈ t := hsub (by simp)
        have hxa : x ≠ a := fun h => hx3 (by simp [h])
        have hxb : x ≠ b := fun h => hx3 (by simp [h])
        have hxc : x ≠ c := fun h => hx3 (by simp [h])
        exact not_four_clique hG (ht hx ha' hxa) (ht hx hb' hxb) (ht hx hc' hxc) hab hac hbc
      apply hfree {a, b, c} ⟨hmax, by rw [h3.2]; omega⟩
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · intro a ha b hb hab
      by_contra! hlone
      have h2 : G.IsClique (({a, b} : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact hab
        · exact hab.symm
        · exact (hxy rfl).elim
      have hmax : Maximal (fun t : Finset V => G.IsClique (t : Set V)) {a, b} := by
        refine ⟨h2, ?_⟩
        intro t ht hsub x hx
        by_contra hx2
        have hxa : x ≠ a := fun h => hx2 (by simp [h])
        have hxb : x ≠ b := fun h => hx2 (by simp [h])
        have ha' : a ∈ t := hsub (by simp)
        have hb' : b ∈ t := hsub (by simp)
        exact hlone x (ht hx ha' hxa) (ht hx hb' hxb)
      apply hfree {a, b} ⟨hmax, by rw [card_pair hab.ne]⟩
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  · rintro ⟨htri, hlone⟩ K hK hKS
    by_cases h3 : 3 ≤ K.card
    · obtain ⟨t, htK, ht3⟩ := exists_subset_card_eq h3
      have hcl : G.IsNClique 3 t :=
        ⟨fun x hx y hy hxy => hK.1.1 (htK hx) (htK hy) hxy, ht3⟩
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp hcl
      exact htri a (hKS (htK (by simp))) b (hKS (htK (by simp))) c (hKS (htK (by simp)))
        ⟨hab, hac, hbc⟩
    · have h2 : K.card = 2 := by have := hK.2; omega
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
      have hadj : G.Adj a b := hK.1.1 (by simp) (by simp) hab
      obtain ⟨z, hza, hzb⟩ := hlone a (hKS (by simp)) b (hKS (by simp)) hadj
      have hcl : G.IsClique (↑(insert z ({a, b} : Finset V)) : Set V) := by
        rw [coe_insert]
        apply hK.1.1.insert
        intro u hu _
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl
        · exact hza
        · exact hzb
      have hz : z ∈ ({a, b} : Finset V) :=
        hK.1.2 hcl (subset_insert z ({a, b} : Finset V)) (mem_insert_self z ({a, b} : Finset V))
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact G.irrefl hza
      · exact G.irrefl hzb

private lemma H_attained {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
    ∃ s, F.IsNIndepSet (Erdos151.H n) s := by
  let sizes : Set ℕ :=
    {k | ∀ Q : SimpleGraph (Fin n), Q.CliqueFree 3 → ∃ s, Q.IsNIndepSet k s}
  have hne : sizes.Nonempty := ⟨0, fun _ _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩⟩
  have hfin : sizes.Finite := (Set.finite_Iic n).subset fun k hk => by
    obtain ⟨s, hs⟩ := hk F hF
    simpa [hs.card_eq] using card_le_univ s
  exact hne.csSup_mem hfin F hF

private lemma bound_of_good_coloring {n : ℕ} (G : SimpleGraph (Fin n))
    (c : Sym2 (Fin n) → Bool)
    (hc : ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  let F : SimpleGraph (Fin n) := {
    Adj := fun x y => G.Adj x y ∧ (c s(x, y) = true ∨ ¬ ∃ z, G.Adj z x ∧ G.Adj z y)
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim
      (fun ht => Or.inl (by rwa [Sym2.eq_swap]))
      (fun hl => Or.inr (fun ⟨z, hzy, hzx⟩ => hl ⟨z, hzx, hzy⟩))⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hF : F.CliqueFree 3 := by
    intro t ht
    have htG : G.IsNClique 3 t := ⟨fun x hx y hy hxy => (ht.1 hx hy hxy).1, ht.2⟩
    obtain ⟨a, ha, b, hb, hab, hfalse⟩ := (hc t htG).2
    have hFab := ht.1 ha hb hab
    have htri : ∃ z, G.Adj z a ∧ G.Adj z b := by
      have hne : ¬ t ⊆ {a, b} := by
        intro hsub
        have := card_le_card hsub
        rw [ht.2, card_pair hab] at this
        omega
      obtain ⟨z, hz, hz2⟩ := not_subset.mp hne
      have hza : z ≠ a := fun h => hz2 (by simp [h])
      have hzb : z ≠ b := fun h => hz2 (by simp [h])
      exact ⟨z, (ht.1 hz ha hza).1, (ht.1 hz hb hzb).1⟩
    have htrue : c s(a, b) = true := hFab.2.resolve_right (fun h => h htri)
    rw [hfalse] at htrue
    exact Bool.false_ne_true htrue
  obtain ⟨I, hI⟩ := H_attained F hF
  apply transversal_le_of_free G I hI.card_eq.ge
  intro K hK hKI
  by_cases h3 : 3 ≤ K.card
  · obtain ⟨t, htK, ht3⟩ := exists_subset_card_eq h3
    have htG : G.IsNClique 3 t := ⟨fun x hx y hy hxy => hK.1.1 (htK hx) (htK hy) hxy, ht3⟩
    obtain ⟨a, ha, b, hb, hab, htrue⟩ := (hc t htG).1
    exact hI.isIndepSet (hKI (htK ha)) (hKI (htK hb)) hab ⟨htG.1 ha hb hab, Or.inl htrue⟩
  · have h2 : K.card = 2 := by have := hK.2; omega
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
    have hadj : G.Adj a b := hK.1.1 (by simp) (by simp) hab
    have hlone : ¬ ∃ z, G.Adj z a ∧ G.Adj z b := by
      rintro ⟨z, hza, hzb⟩
      have hcl : G.IsClique (↑(insert z ({a, b} : Finset (Fin n))) : Set (Fin n)) := by
        rw [coe_insert]
        apply hK.1.1.insert
        intro u hu _
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl
        · exact hza
        · exact hzb
      have hz : z ∈ ({a, b} : Finset (Fin n)) :=
        hK.1.2 hcl (subset_insert z ({a, b} : Finset (Fin n))) (mem_insert_self z ({a, b} : Finset (Fin n)))
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact G.irrefl hza
      · exact G.irrefl hzb
    exact hI.isIndepSet (hKI (by simp)) (hKI (by simp)) hab ⟨hadj, Or.inr hlone⟩

-- ============================================================================
-- Section 2: Minimal edge-Folkman core density and minimum degree >= 8
-- ============================================================================

private lemma has_both_signs {E : Type*} (s : Finset E) (z : E → ℚ)
    (htot : ∑ i ∈ s, z i = 0) (hnz : ∃ i ∈ s, z i ≠ 0) :
    (∃ i ∈ s, 0 < z i) ∧ ∃ j ∈ s, z j < 0 := by
  obtain ⟨i, hi, hne⟩ := hnz
  constructor
  · by_contra! hle
    have hneg : ∑ j ∈ s, -z j = 0 := by simp [htot]
    have h0 := (sum_eq_zero_iff_of_nonneg (fun j hj => neg_nonneg.mpr (hle j hj))).mp hneg i hi
    exact hne (neg_eq_zero.mp h0)
  · by_contra! hge
    exact hne ((sum_eq_zero_iff_of_nonneg hge).mp htot i hi)

private lemma hypergraph_density {E T : Type*} [Fintype E] [Fintype T] (row : T → Finset E)
    (hram : ¬ ∃ c : E → Bool, ∀ t, (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (hmin : ∀ e : E, ∃ c : E → Bool, ∀ t, e ∉ row t →
      (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false) :
    Fintype.card E ≤ Fintype.card T := by
  classical
  let A : (E → ℚ) →ₗ[ℚ] (T → ℚ) :=
    { toFun := fun f t => ∑ i ∈ row t, f i
      map_add' := by intros; ext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum] }
  have htriv : ∀ z, A z = 0 → z = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨e, he⟩ : ∃ e, z e ≠ 0 := by
      by_contra! hall
      exact hne (funext hall)
    obtain ⟨c, hc⟩ := hmin e
    let c' (i : E) : Bool := if z i = 0 then c i else decide (0 < z i)
    apply hram
    refine ⟨c', fun t => ?_⟩
    by_cases h0 : ∀ i ∈ row t, z i = 0
    · obtain ⟨⟨i, hi, hci⟩, ⟨j, hj, hcj⟩⟩ := hc t (fun h => he (h0 e h))
      exact ⟨⟨i, hi, by simp [c', h0 i hi, hci]⟩, ⟨j, hj, by simp [c', h0 j hj, hcj]⟩⟩
    · push Not at h0
      obtain ⟨⟨i, hi, hpos⟩, ⟨j, hj, hneg⟩⟩ := has_both_signs (row t) z (congrFun hz t) h0
      exact ⟨⟨i, hi, by simp [c', hpos.ne', hpos]⟩, ⟨j, hj, by simp [c', hneg.ne, hneg.not_gt]⟩⟩
  have hinj : Function.Injective A := fun x y hxy =>
    sub_eq_zero.mp (htriv (x - y) (by simp [map_sub, hxy]))
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj

private lemma core_with_two_triangles {n : ℕ} (hlink : Link7Prop) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (harrow : ¬ ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)) :
    ∃ C : SimpleGraph (Fin n), C ≤ G ∧
      (∃ u v, C.Adj u v) ∧
      (∀ a b, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b) ∧
      (∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b) ∧
      (C.edgeFinset.card ≤ (C.cliqueFinset 3).card) ∧
      (∀ v, 0 < C.degree v → 8 ≤ C.degree v) ∧
      (¬ OMA.TriangleEdgeColorable C) ∧
      (∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e})) := by
  classical
  let Good (D : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool) : Prop :=
    ∀ t : Finset (Fin n), D.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)
  let Arr (D : SimpleGraph (Fin n)) : Prop := ¬ ∃ c, Good D c
  obtain ⟨C, hCG, hmin⟩ := exists_minimal_le_of_wellFoundedLT Arr G harrow
  have hC4 : C.CliqueFree 4 := hG.anti hCG
  have hbelow : ∀ D < C, ∃ c, Good D c := by
    intro D hlt
    by_contra hnc
    exact hlt.not_ge (hmin.2 hnc hlt.le)
  have hedge : ∃ u v, C.Adj u v := by
    by_contra! hno
    apply hmin.1
    refine ⟨fun _ => false, fun t ht => ?_⟩
    obtain ⟨a, b, _, hab, _⟩ := is3Clique_iff.mp ht
    exact (hno a b hab).elim
  have hdelE : ∀ e ∈ C.edgeSet, ∃ c, Good (C.deleteEdges {e}) c := by
    intro e he
    apply hbelow (C.deleteEdges {e})
    refine lt_of_le_of_ne (C.deleteEdges_le _) ?_
    intro heq
    have hnot : e ∉ (C.deleteEdges {e}).edgeSet := by simp [SimpleGraph.edgeSet_deleteEdges]
    rw [heq] at hnot
    exact hnot he
  have htri : ∀ a b, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b := by
    intro a b hab
    obtain ⟨c, hc⟩ := hdelE s(a, b) hab
    by_contra! hno
    apply hmin.1
    refine ⟨c, fun t ht => hc t ⟨?_, ht.2⟩⟩
    intro x hx y hy hxy
    refine SimpleGraph.deleteEdges_adj.mpr ⟨ht.1 hx hy hxy, ?_⟩
    intro heq
    change s(x, y) = s(a, b) at heq
    have hne : ¬ t ⊆ {a, b} := by
      intro hsub
      have := card_le_card hsub
      rw [ht.2, card_pair hab.ne] at this
      omega
    obtain ⟨z, hz, hz2⟩ := not_subset.mp hne
    have hza : z ≠ a := fun h => hz2 (by simp [h])
    have hzb : z ≠ b := fun h => hz2 (by simp [h])
    have hmem : a ∈ t ∧ b ∈ t := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hx, hy⟩
      · exact ⟨hy, hx⟩
    exact hno z (ht.1 hz hmem.1 hza) (ht.1 hz hmem.2 hzb)
  have hdens : C.edgeFinset.card ≤ (C.cliqueFinset 3).card := by
    let E := {e : Sym2 (Fin n) // e ∈ C.edgeFinset}
    let T := {t : Finset (Fin n) // t ∈ C.cliqueFinset 3}
    let pairs (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) := t.sym2.filter (fun e => ¬ e.IsDiag)
    let row (t : T) : Finset E := (pairs t.val).subtype (· ∈ C.edgeFinset)
    have hmem_pairs : ∀ {t : Finset (Fin n)} {a b : Fin n},
        s(a, b) ∈ pairs t ↔ a ∈ t ∧ b ∈ t ∧ a ≠ b := by
      intro t a b; simp [pairs, and_assoc]
    have hpairs_edge : ∀ (t : T) {e : Sym2 (Fin n)}, e ∈ pairs t.val → e ∈ C.edgeFinset := by
      intro t e he
      induction e using Sym2.inductionOn with
      | _ a b =>
        obtain ⟨ha, hb, hab⟩ := hmem_pairs.mp he
        have ht3 : C.IsNClique 3 t.val := (C.mem_cliqueFinset_iff).mp t.property
        exact C.mem_edgeFinset.mpr (ht3.1 ha hb hab)
    have hram : ¬ ∃ c : E → Bool, ∀ t : T,
        (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false := by
      rintro ⟨c, hc⟩
      apply hmin.1
      refine ⟨fun e => if h : e ∈ C.edgeFinset then c ⟨e, h⟩ else false, fun t ht => ?_⟩
      let t' : T := ⟨t, C.mem_cliqueFinset_iff.mpr ht⟩
      obtain ⟨⟨⟨e, he⟩, her, hce⟩, ⟨⟨f, hf⟩, hfr, hcf⟩⟩ := hc t'
      have hep : e ∈ pairs t := Finset.mem_subtype.mp her
      have hfp : f ∈ pairs t := Finset.mem_subtype.mp hfr
      constructor
      · induction e using Sym2.inductionOn with
        | _ a b =>
          obtain ⟨ha, hb, hab⟩ := hmem_pairs.mp hep
          exact ⟨a, ha, b, hb, hab, by simpa [he] using hce⟩
      · induction f using Sym2.inductionOn with
        | _ a b =>
          obtain ⟨ha, hb, hab⟩ := hmem_pairs.mp hfp
          exact ⟨a, ha, b, hb, hab, by simpa [hf] using hcf⟩
    have hmine : ∀ e : E, ∃ c : E → Bool, ∀ t : T, e ∉ row t →
        (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false := by
      intro e
      obtain ⟨c, hc⟩ := hdelE e.val (C.mem_edgeFinset.mp e.property)
      refine ⟨fun x => c x.val, fun t hnot => ?_⟩
      have ht3 : C.IsNClique 3 t.val := C.mem_cliqueFinset_iff.mp t.property
      have hsurv : (C.deleteEdges {e.val}).IsNClique 3 t.val := by
        refine ⟨?_, ht3.2⟩
        intro a ha b hb hab
        refine SimpleGraph.deleteEdges_adj.mpr ⟨ht3.1 ha hb hab, ?_⟩
        intro heq
        change s(a, b) = e.val at heq
        apply hnot
        refine Finset.mem_subtype.mpr ?_
        rw [← heq]
        exact hmem_pairs.mpr ⟨ha, hb, hab⟩
      obtain ⟨⟨a, ha, b, hb, hab, htrue⟩, ⟨a', ha', b', hb', hab', hfalse⟩⟩ := hc t.val hsurv
      have hp1 : s(a, b) ∈ pairs t.val := hmem_pairs.mpr ⟨ha, hb, hab⟩
      have hp2 : s(a', b') ∈ pairs t.val := hmem_pairs.mpr ⟨ha', hb', hab'⟩
      exact ⟨⟨⟨s(a, b), hpairs_edge t hp1⟩, Finset.mem_subtype.mpr hp1, htrue⟩,
             ⟨⟨s(a', b'), hpairs_edge t hp2⟩, Finset.mem_subtype.mpr hp2, hfalse⟩⟩
    have hcard := hypergraph_density row hram hmine
    have hEcard : Fintype.card E = C.edgeFinset.card := Fintype.card_coe C.edgeFinset
    have hTcard : Fintype.card T = (C.cliqueFinset 3).card := Fintype.card_coe (C.cliqueFinset 3)
    omega
  have hdeg : ∀ v, 0 < C.degree v → 8 ≤ C.degree v := by
    intro v hv
    by_contra! hlt
    obtain ⟨u0, hu0⟩ := (C.degree_pos_iff_exists_adj v).mp hv
    obtain ⟨c, hc⟩ := hbelow (C.deleteIncidenceSet v) (by
      refine lt_of_le_of_ne (C.deleteIncidenceSet_le _) ?_
      intro heq
      have hbad : (C.deleteIncidenceSet v).Adj v u0 := by rwa [heq]
      exact (SimpleGraph.deleteIncidenceSet_adj.mp hbad).2.1 rfl)
    let N := C.neighborFinset v
    let k := N.card
    have hk : k ≤ 7 := by
      have : k = C.degree v := C.card_neighborFinset_eq_degree v
      omega
    let eqv : Fin k ≃ N := (Fintype.equivFinOfCardEq (Fintype.card_coe N)).symm
    let L : SimpleGraph (Fin k) := {
      Adj := fun i j => C.Adj (eqv i).val (eqv j).val
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => C.irrefl h⟩ }
    have hL3 : L.CliqueFree 3 := by
      intro t ht
      obtain ⟨i, j, l, hij, hil, hjl, rfl⟩ := is3Clique_iff.mp ht
      exact not_four_clique hC4
        ((C.mem_neighborFinset v _).mp (eqv i).property)
        ((C.mem_neighborFinset v _).mp (eqv j).property)
        ((C.mem_neighborFinset v _).mp (eqv l).property)
        hij hil hjl
    let colEdge (i j : Fin k) : Bool := c s((eqv i).val, (eqv j).val)
    have hsym : ∀ i j, colEdge i j = colEdge j i := fun i j => by simp [colEdge, Sym2.eq_swap]
    obtain ⟨d, hd⟩ := hlink k L hk hL3 colEdge hsym
    let colOf (x : Fin n) : Bool := if hx : x ∈ N then d (eqv.symm ⟨x, hx⟩) else false
    let c' : Sym2 (Fin n) → Bool := Sym2.lift ⟨fun x y =>
      if x = v then colOf y else if y = v then colOf x else c s(x, y), by
      intro x y
      by_cases hx : x = v <;> by_cases hy : y = v
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy, Sym2.eq_swap]⟩
    apply hmin.1
    refine ⟨c', fun t ht => ?_⟩
    by_cases hvt : v ∈ t
    · have hcard : (t.erase v).card = 2 := by rw [card_erase_of_mem hvt, ht.2]
      obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hcard
      have hav_ne : a ≠ v := (mem_erase.mp (by rw [heq]; simp)).1
      have hbv_ne : b ≠ v := (mem_erase.mp (by rw [heq]; simp)).1
      have htab : t = {v, a, b} := by rw [← insert_erase hvt, heq]
      subst htab
      have hva : C.Adj v a := ht.1 (by simp) (by simp) hav_ne.symm
      have hvb : C.Adj v b := ht.1 (by simp) (by simp) hbv_ne.symm
      have hab' : C.Adj a b := ht.1 (by simp) (by simp) hab
      have haN : a ∈ N := (C.mem_neighborFinset v a).mpr hva
      have hbN : b ∈ N := (C.mem_neighborFinset v b).mpr hvb
      let i := eqv.symm ⟨a, haN⟩
      let j := eqv.symm ⟨b, hbN⟩
      have heqvi : (eqv i).val = a := by simp [i]
      have heqvj : (eqv j).val = b := by simp [j]
      have hLij : L.Adj i j := by change C.Adj (eqv i).val (eqv j).val; rw [heqvi, heqvj]; exact hab'
      have hnot := hd i j hLij
      have hcva : c' s(v, a) = d i := by simp [c', colOf, haN, i]
      have hcvb : c' s(v, b) = d j := by simp [c', colOf, hbN, j]
      have hcab : c' s(a, b) = colEdge i j := by
        simp [c', hav_ne, hbv_ne, colEdge, heqvi, heqvj]
      cases h1 : d i <;> cases h2 : d j <;> cases h3 : colEdge i j
      · exact (hnot ⟨by rw [h1, h3], by rw [h2, h3]⟩).elim
      · exact ⟨⟨a, by simp, b, by simp, hab, by rw [hcab, h3]⟩,
               ⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩⟩
      · exact ⟨⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩,
               ⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩⟩
      · exact ⟨⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩,
               ⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩⟩
      · exact ⟨⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩,
               ⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩⟩
      · exact ⟨⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩,
               ⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩⟩
      · exact ⟨⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩,
               ⟨a, by simp, b, by simp, hab, by rw [hcab, h3]⟩⟩
      · exact (hnot ⟨by rw [h1, h3], by rw [h2, h3]⟩).elim
    · have hsurv : (C.deleteIncidenceSet v).IsNClique 3 t := by
        refine ⟨?_, ht.2⟩
        intro a ha b hb hab
        exact SimpleGraph.deleteIncidenceSet_adj.mpr
          ⟨ht.1 ha hb hab, fun h => hvt (h ▸ ha), fun h => hvt (h ▸ hb)⟩
      obtain ⟨⟨a, ha, b, hb, hab, htrue⟩, ⟨a', ha', b', hb', hab', hfalse⟩⟩ := hc t hsurv
      have hav : a ≠ v := fun h => hvt (h ▸ ha)
      have hbv : b ≠ v := fun h => hvt (h ▸ hb)
      have hav' : a' ≠ v := fun h => hvt (h ▸ ha')
      have hbv' : b' ≠ v := fun h => hvt (h ▸ hb')
      exact ⟨⟨a, ha, b, hb, hab, by simp [c', hav, hbv, htrue]⟩,
             ⟨a', ha', b', hb', hab', by simp [c', hav', hbv', hfalse]⟩⟩
  exact ⟨C, hCG, hedge, htri, FullNeighborhood.double_common C hmin.1 hdelE, hdens, hdeg, hmin.1, hdelE⟩

-- ============================================================================
-- Section 3: Exact Core-Averaged Safe-Outsider Identity
-- ============================================================================

private lemma link_eq_twice_tri {n : ℕ} (C : SimpleGraph (Fin n)) : ∀ v : Fin n,
      (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
        2 * ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card := by
    classical
    intro v
    let P := (C.neighborFinset v ×ˢ C.neighborFinset v).filter (fun p => C.Adj p.1 p.2)
    have hP : P.card = ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.card_filter]
    rw [← hP]
    let f : Fin n × Fin n → Finset (Fin n) := fun p => {v, p.1, p.2}
    have hmaps : ∀ p ∈ P, f p ∈ (C.cliqueFinset 3).filter (fun t => v ∈ t) := by
      intro ⟨a, b⟩ hp
      simp only [P, mem_filter, mem_product, C.mem_neighborFinset] at hp
      refine mem_filter.mpr ⟨C.mem_cliqueFinset_iff.mpr ?_, by simp [f]⟩
      exact is3Clique_triple_iff.mpr ⟨hp.1.1, hp.1.2, hp.2⟩
    have hfib : ∀ t ∈ (C.cliqueFinset 3).filter (fun t => v ∈ t),
        (P.filter (fun p => f p = t)).card = 2 := by
      intro t ht
      obtain ⟨ht3, hvt⟩ := mem_filter.mp ht
      have hcl := C.mem_cliqueFinset_iff.mp ht3
      have hcard : (t.erase v).card = 2 := by rw [card_erase_of_mem hvt, hcl.2]
      obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hcard
      have ht_eq : t = {v, a, b} := by rw [← insert_erase hvt, heq]
      have hva : C.Adj v a := hcl.1 hvt (by rw [ht_eq]; simp) (by
        intro h; have : a ∈ t.erase v := by rw [heq]; simp
        exact (mem_erase.mp this).1 h.symm)
      have hvb : C.Adj v b := hcl.1 hvt (by rw [ht_eq]; simp) (by
        intro h; have : b ∈ t.erase v := by rw [heq]; simp
        exact (mem_erase.mp this).1 h.symm)
      have hab' : C.Adj a b := hcl.1 (by rw [ht_eq]; simp) (by rw [ht_eq]; simp) hab
      have hset : P.filter (fun p => f p = t) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [P, f, mem_filter, mem_product, C.mem_neighborFinset, mem_insert, mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨hvx, hvy⟩, hxy⟩, hfeq⟩
          have hx : x ∈ ({a, b} : Finset (Fin n)) := by
            have hx1 : x ∈ t := by rw [← hfeq]; simp
            have hx2 : x ∈ t.erase v := mem_erase.mpr ⟨hvx.ne.symm, hx1⟩
            rwa [heq] at hx2
          have hy : y ∈ ({a, b} : Finset (Fin n)) := by
            have hy1 : y ∈ t := by rw [← hfeq]; simp
            have hy2 : y ∈ t.erase v := mem_erase.mpr ⟨hvy.ne.symm, hy1⟩
            rwa [heq] at hy2
          simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (C.irrefl hxy).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (C.irrefl hxy).elim
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨hva, hvb⟩, hab'⟩, ht_eq.symm⟩
          · refine ⟨⟨⟨hvb, hva⟩, hab'.symm⟩, ?_⟩
            rw [ht_eq]; ext z; simp [or_comm]
      rw [hset, card_pair]
      intro h
      exact hab (Prod.mk.inj h).1
    have hcnt := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hcnt, Finset.sum_congr rfl hfib]
    simp [mul_comm]

private lemma sum_link_eq_six_tri {n : ℕ} (C : SimpleGraph (Fin n)) :
    (∑ v : Fin n, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
      6 * (C.cliqueFinset 3).card := by
  classical
  have hstep := link_eq_twice_tri C
  simp_rw [hstep, ← Finset.mul_sum]
  have hsum3 : (∑ v : Fin n, ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card) =
      3 * (C.cliqueFinset 3).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have h3 : ∀ t ∈ C.cliqueFinset 3, (∑ v : Fin n, if v ∈ t then 1 else 0) = 3 := by
      intro t ht
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact (C.mem_cliqueFinset_iff.mp ht).2
    rw [Finset.sum_congr rfl h3]
    simp [mul_comm]
  rw [hsum3]
  omega


-- ============================================================================
-- Section 4: Elementary small Ramsey bounds & free sets on 6 and 9 vertices
-- ============================================================================

private lemma indep_two_of_K4_free {V : Type*} (G : SimpleGraph V) (hG : G.CliqueFree 4)
    (A : Finset V) (hA : 4 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 2 := by
  classical
  by_contra! hno
  obtain ⟨S, hSA, hS4⟩ := exists_subset_card_eq hA
  apply hG S
  refine ⟨?_, hS4⟩
  intro x hx y hy hxy
  by_contra hna
  apply hno {x, y}
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact hSA ‹_›
  · intro u hu v hv huv hadj
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact huv rfl
    · exact hna hadj
    · exact hna hadj.symm
    · exact huv rfl
  · exact card_pair hxy

private lemma indep_two_of_K3_free_on {V : Type*} (G : SimpleGraph V) (A : Finset V)
    (h3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hA : 3 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 2 := by
  classical
  obtain ⟨S, hSA, hS3⟩ := exists_subset_card_eq hA
  obtain ⟨a, S', haS', heqS, hS'2⟩ := Finset.card_eq_succ.mp hS3
  obtain ⟨b, c, hbc, rfl⟩ := card_eq_two.mp hS'2
  have haS : a ∈ A := hSA (by rw [← heqS]; simp)
  have hbS : b ∈ A := hSA (by rw [← heqS]; simp)
  have hcS : c ∈ A := hSA (by rw [← heqS]; simp)
  have hab_ne : a ≠ b := fun h => haS' (by simp [h])
  have hac_ne : a ≠ c := fun h => haS' (by simp [h])
  by_cases hab : G.Adj a b
  · by_cases hac : G.Adj a c
    · by_cases hbc' : G.Adj b c
      · exact (h3 a haS b hbS c hcS ⟨hab, hac, hbc'⟩).elim
      · refine ⟨{b, c}, fun x hx => ?_, fun u hu v hv huv hadj => ?_, card_pair hbc⟩
        · simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact huv rfl
          · exact hbc' hadj
          · exact hbc' hadj.symm
          · exact huv rfl
    · refine ⟨{a, c}, fun x hx => ?_, fun u hu v hv huv hadj => ?_, card_pair hac_ne⟩
      · simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact huv rfl
        · exact hac hadj
        · exact hac hadj.symm
        · exact huv rfl
  · refine ⟨{a, b}, fun x hx => ?_, fun u hu v hv huv hadj => ?_, card_pair hab_ne⟩
    · simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact huv rfl
      · exact hab hadj
      · exact hab hadj.symm
      · exact huv rfl

private lemma indep_three_of_K3_free_on {V : Type*} (G : SimpleGraph V) (A : Finset V)
    (h3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hA : 6 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 3 := by
  classical
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < A.card)
  let N := A.filter (G.Adj v)
  let M := (A.erase v).filter (fun u => ¬ G.Adj v u)
  have hpart : N.card + M.card = A.card - 1 := by
    have hdis : Disjoint N M := disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hunion : N ∪ M = A.erase v := by
      ext x
      simp only [N, M, mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨hx, hxv⟩ | ⟨⟨hxv, hx⟩, _⟩)
        · exact ⟨hxv.ne.symm, hx⟩
        · exact ⟨hxv, hx⟩
      · rintro ⟨hne, hx⟩
        by_cases h : G.Adj v x
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨⟨hne, hx⟩, h⟩
    rw [← card_union_of_disjoint hdis, hunion, card_erase_of_mem hv]
  by_cases hN : 3 ≤ N.card
  · obtain ⟨I, hIN, hI3⟩ := exists_subset_card_eq hN
    refine ⟨I, hIN.trans (filter_subset _ _), ?_, hI3⟩
    intro x hx y hy hxy hadj
    have hx' := mem_filter.mp (hIN hx)
    have hy' := mem_filter.mp (hIN hy)
    exact h3 v hv x hx'.1 y hy'.1 ⟨hx'.2, hy'.2, hadj⟩
  · have hM : 3 ≤ M.card := by omega
    have hM3 : ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) :=
      fun a ha b hb c hc => h3 a (erase_subset v A (filter_subset _ _ ha))
        b (erase_subset v A (filter_subset _ _ hb)) c (erase_subset v A (filter_subset _ _ hc))
    obtain ⟨J, hJM, hJi, hJ2⟩ := indep_two_of_K3_free_on G M hM3 hM
    have hvJ : v ∉ J := fun h => (mem_erase.mp (mem_filter.mp (hJM h)).1).1 rfl
    refine ⟨insert v J, insert_subset_iff.mpr ⟨hv, hJM.trans ((filter_subset _ _).trans (erase_subset _ _))⟩,
      ?_, by rw [card_insert_of_notMem hvJ, hJ2]⟩
    intro x hx y hy hxy hadj
    simp only [coe_insert, Set.mem_insert_iff] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact hxy rfl
    · exact (mem_filter.mp (hJM hy)).2 hadj
    · exact (mem_filter.mp (hJM hx)).2 hadj.symm
    · exact hJi hx hy hxy hadj

private lemma indep_four_of_K3_free_on {V : Type*} (G : SimpleGraph V) (A : Finset V)
    (h3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hA : 9 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 4 := by
  classical
  obtain ⟨S, hSA, hS9⟩ := exists_subset_card_eq hA
  have hS3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) :=
    fun a ha b hb c hc => h3 a (hSA ha) b (hSA hb) c (hSA hc)
  by_cases h4 : ∃ v ∈ S, 4 ≤ (S.filter (G.Adj v)).card
  · obtain ⟨v, hv, hdv⟩ := h4
    obtain ⟨I, hIN, hI4⟩ := exists_subset_card_eq hdv
    refine ⟨I, hIN.trans ((filter_subset _ _).trans hSA), ?_, hI4⟩
    intro x hx y hy hxy hadj
    have hx' := mem_filter.mp (hIN hx)
    have hy' := mem_filter.mp (hIN hy)
    exact hS3 v hv x hx'.1 y hy'.1 ⟨hx'.2, hy'.2, hadj⟩
  · push Not at h4
    have hex : ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 2 := by
      by_contra! hge3
      have hall3 : ∀ v ∈ S, (S.filter (G.Adj v)).card = 3 := fun v hv => by
        have := h4 v hv; have := hge3 v hv; omega
      have hsum : (∑ v ∈ S, (S.filter (G.Adj v)).card) = 27 := by
        rw [sum_congr rfl hall3]; simp [hS9]
      let E := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
      have hEcard : E.card = ∑ v ∈ S, (S.filter (G.Adj v)).card := by
        rw [card_filter, sum_product]
        exact sum_congr rfl fun v _ => by rw [card_filter]
      have heven : Even E.card := by
        let H := G.induce (S : Set V)
        have hEq : E.card = ∑ v : S, H.degree v := by
          rw [hEcard]
          rw [← Finset.sum_attach S (fun v => (S.filter (G.Adj v)).card)]
          apply sum_congr rfl
          intro v _
          rw [← H.card_neighborFinset_eq_degree v]
          refine Finset.card_bij (fun x hx => ⟨x, (mem_filter.mp hx).1⟩) ?_ ?_ ?_
          · intro x hx; exact (H.mem_neighborFinset v ⟨x, (mem_filter.mp hx).1⟩).mpr (mem_filter.mp hx).2
          · intro x1 _ x2 _ h; exact congrArg Subtype.val h
          · intro y hy
            exact ⟨y.val, mem_filter.mpr ⟨y.property, (H.mem_neighborFinset v y).mp hy⟩, rfl⟩
        have hdegSum : ∑ v : S, H.degree v = 2 * H.edgeFinset.card :=
          SimpleGraph.sum_degrees_eq_twice_card_edges H
        rw [hEq, hdegSum]
        exact ⟨H.edgeFinset.card, by ring⟩
      rw [hEcard, hsum] at heven
      obtain ⟨r, hr⟩ := heven
      omega
    obtain ⟨v, hv, hdv⟩ := hex
    let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
    have hMcard : 6 ≤ M.card := by
      have hdis : Disjoint (S.filter (G.Adj v)) M :=
        disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hunion : (S.filter (G.Adj v)) ∪ M = S.erase v := by
        ext x
        simp only [M, mem_union, mem_filter, mem_erase]
        constructor
        · rintro (⟨hx, hxv⟩ | ⟨⟨hne, hx⟩, _⟩)
          · exact ⟨hxv.ne.symm, hx⟩
          · exact ⟨hne, hx⟩
        · rintro ⟨hne, hx⟩
          by_cases h : G.Adj v x
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨⟨hne, hx⟩, h⟩
      have htot := card_union_of_disjoint hdis
      rw [hunion, card_erase_of_mem hv, hS9] at htot
      omega
    have hM3 : ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) :=
      fun a ha b hb c hc => hS3 a (erase_subset v S (filter_subset _ _ ha))
        b (erase_subset v S (filter_subset _ _ hb)) c (erase_subset v S (filter_subset _ _ hc))
    obtain ⟨J, hJM, hJi, hJ3⟩ := indep_three_of_K3_free_on G M hM3 hMcard
    have hvJ : v ∉ J := fun h => (mem_erase.mp (mem_filter.mp (hJM h)).1).1 rfl
    refine ⟨insert v J, insert_subset_iff.mpr ⟨hSA hv, hJM.trans ((filter_subset _ _).trans ((erase_subset _ _).trans hSA))⟩,
      ?_, by rw [card_insert_of_notMem hvJ, hJ3]⟩
    intro x hx y hy hxy hadj
    simp only [coe_insert, Set.mem_insert_iff] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact hxy rfl
    · exact (mem_filter.mp (hJM hy)).2 hadj
    · exact (mem_filter.mp (hJM hx)).2 hadj.symm
    · exact hJi hx hy hxy hadj

private lemma indep_three_of_K4_free {V : Type*} (G : SimpleGraph V) (hG : G.CliqueFree 4)
    (A : Finset V) (hA : 9 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 3 := by
  classical
  obtain ⟨S, hSA, hS9⟩ := exists_subset_card_eq hA
  by_cases h6 : ∃ v ∈ S, 6 ≤ (S.filter (G.Adj v)).card
  · obtain ⟨v, hv, hdv⟩ := h6
    let N := S.filter (G.Adj v)
    have hN3 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := fun a ha b hb c hc ⟨hab, hac, hbc⟩ =>
      not_four_clique hG (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2 hab hac hbc
    obtain ⟨I, hIN, hIi, hI3⟩ := indep_three_of_K3_free_on G N hN3 hdv
    exact ⟨I, hIN.trans ((filter_subset _ _).trans hSA), hIi, hI3⟩
  · push Not at h6
    have hex : ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 4 := by
      by_contra! hge5
      have hall5 : ∀ v ∈ S, (S.filter (G.Adj v)).card = 5 := fun v hv => by
        have := h6 v hv; have := hge5 v hv; omega
      have hsum : (∑ v ∈ S, (S.filter (G.Adj v)).card) = 45 := by
        rw [sum_congr rfl hall5]; simp [hS9]
      let H := G.induce (S : Set V)
      have hEq : (∑ v ∈ S, (S.filter (G.Adj v)).card) = ∑ v : S, H.degree v := by
        rw [← Finset.sum_attach S (fun v => (S.filter (G.Adj v)).card)]
        apply sum_congr rfl
        intro v _
        rw [← H.card_neighborFinset_eq_degree v]
        refine Finset.card_bij (fun x hx => ⟨x, (mem_filter.mp hx).1⟩) ?_ ?_ ?_
        · intro x hx; exact (H.mem_neighborFinset v ⟨x, (mem_filter.mp hx).1⟩).mpr (mem_filter.mp hx).2
        · intro x1 _ x2 _ h; exact congrArg Subtype.val h
        · intro y hy
          exact ⟨y.val, mem_filter.mpr ⟨y.property, (H.mem_neighborFinset v y).mp hy⟩, rfl⟩
      have hdegSum : ∑ v : S, H.degree v = 2 * H.edgeFinset.card :=
        SimpleGraph.sum_degrees_eq_twice_card_edges H
      rw [hEq, hdegSum] at hsum
      omega
    obtain ⟨v, hv, hdv⟩ := hex
    let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
    have hMcard : 4 ≤ M.card := by
      have hdis : Disjoint (S.filter (G.Adj v)) M :=
        disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hunion : (S.filter (G.Adj v)) ∪ M = S.erase v := by
        ext x
        simp only [M, mem_union, mem_filter, mem_erase]
        constructor
        · rintro (⟨hx, hxv⟩ | ⟨⟨hne, hx⟩, _⟩)
          · exact ⟨hxv.ne.symm, hx⟩
          · exact ⟨hne, hx⟩
        · rintro ⟨hne, hx⟩
          by_cases h : G.Adj v x
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨⟨hne, hx⟩, h⟩
      have htot := card_union_of_disjoint hdis
      rw [hunion, card_erase_of_mem hv, hS9] at htot
      omega
    obtain ⟨J, hJM, hJi, hJ2⟩ := indep_two_of_K4_free G hG M hMcard
    have hvJ : v ∉ J := fun h => (mem_erase.mp (mem_filter.mp (hJM h)).1).1 rfl
    refine ⟨insert v J, insert_subset_iff.mpr ⟨hSA hv, hJM.trans ((filter_subset _ _).trans ((erase_subset _ _).trans hSA))⟩,
      ?_, by rw [card_insert_of_notMem hvJ, hJ2]⟩
    intro x hx y hy hxy hadj
    simp only [coe_insert, Set.mem_insert_iff] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact hxy rfl
    · exact (mem_filter.mp (hJM hy)).2 hadj
    · exact (mem_filter.mp (hJM hx)).2 hadj.symm
    · exact hJi hx hy hxy hadj

private lemma indep_four_of_K4_free {V : Type*} (G : SimpleGraph V) (hG : G.CliqueFree 4)
    (A : Finset V) (hA : 18 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 4 := by
  classical
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < A.card)
  let N := A.filter (G.Adj v)
  let M := (A.erase v).filter (fun u => ¬ G.Adj v u)
  have hpart : N.card + M.card = A.card - 1 := by
    have hdis : Disjoint N M := disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hunion : N ∪ M = A.erase v := by
      ext x
      simp only [N, M, mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨hx, hxv⟩ | ⟨⟨hne, hx⟩, _⟩)
        · exact ⟨hxv.ne.symm, hx⟩
        · exact ⟨hne, hx⟩
      · rintro ⟨hne, hx⟩
        by_cases h : G.Adj v x
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨⟨hne, hx⟩, h⟩
    rw [← card_union_of_disjoint hdis, hunion, card_erase_of_mem hv]
  by_cases hN : 9 ≤ N.card
  · have hN3 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := fun a ha b hb c hc ⟨hab, hac, hbc⟩ =>
      not_four_clique hG (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2 hab hac hbc
    obtain ⟨I, hIN, hIi, hI4⟩ := indep_four_of_K3_free_on G N hN3 hN
    exact ⟨I, hIN.trans (filter_subset _ _), hIi, hI4⟩
  · have hM : 9 ≤ M.card := by omega
    obtain ⟨J, hJM, hJi, hJ3⟩ := indep_three_of_K4_free G hG M hM
    have hvJ : v ∉ J := fun h => (mem_erase.mp (mem_filter.mp (hJM h)).1).1 rfl
    refine ⟨insert v J, insert_subset_iff.mpr ⟨hv, hJM.trans ((filter_subset _ _).trans (erase_subset _ _))⟩,
      ?_, by rw [card_insert_of_notMem hvJ, hJ3]⟩
    intro x hx y hy hxy hadj
    simp only [coe_insert, Set.mem_insert_iff] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact hxy rfl
    · exact (mem_filter.mp (hJM hy)).2 hadj
    · exact (mem_filter.mp (hJM hx)).2 hadj.symm
    · exact hJi hx hy hxy hadj

private lemma free_three_of_six {V : Type*} (G : SimpleGraph V) (hG : G.CliqueFree 4)
    (W : Finset V) (hW : 6 ≤ W.card) :
    ∃ T ⊆ W, (∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ T) ∧ T.card = 3 := by
  classical
  by_cases htri : ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := htri
    have h3card : ({a, b, c} : Finset V).card = 3 := by
      have ha' : a ∉ ({b, c} : Finset V) := by
        simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab.ne, hac.ne⟩
      rw [card_insert_of_notMem ha', card_pair hbc.ne]
    have hrem : 0 < (W \ {a, b, c}).card := by
      have hsub : {a, b, c} ⊆ W := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      rw [card_sdiff_of_subset hsub, h3card]; omega
    obtain ⟨d, hd⟩ := card_pos.mp hrem
    obtain ⟨hdW, hd3⟩ := mem_sdiff.mp hd
    simp only [mem_insert, mem_singleton, not_or] at hd3
    obtain ⟨hda, hdb, hdc⟩ := hd3
    have hnotall : ¬ (G.Adj d a ∧ G.Adj d b ∧ G.Adj d c) := fun ⟨h1, h2, h3⟩ =>
      not_four_clique hG h1 h2 h3 hab hac hbc
    have hnotri3 : ∀ p q r : V, ¬ G.Adj p r →
        ∀ u ∈ ({p, q, r} : Finset V), ∀ v ∈ ({p, q, r} : Finset V), ∀ w ∈ ({p, q, r} : Finset V),
          ¬ (G.Adj u v ∧ G.Adj u w ∧ G.Adj v w) := by
      intro p q r hnpr u hu v hv w hw ⟨huv, huw, hvw⟩
      simp only [mem_insert, mem_singleton] at hu hv hw
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> first | exact G.irrefl huv | exact G.irrefl huw | exact G.irrefl hvw | exact hnpr huv | exact hnpr huv.symm | exact hnpr huw | exact hnpr huw.symm | exact hnpr hvw | exact hnpr hvw.symm
    have hmake : ∀ x y z : V, x ∈ W → y ∈ W → z ∈ W →
        G.Adj x y → G.Adj x z → G.Adj y z →
        d ≠ x → d ≠ y → d ≠ z → ¬ G.Adj d x →
        ∃ T ⊆ W, (∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ T) ∧ T.card = 3 := by
      intro x y z hx hy hz hxy hxz hyz hdx hdy hdz hndx
      by_cases hdy_adj : G.Adj d y
      · by_cases hdz_adj : G.Adj d z
        · refine ⟨{d, y, x}, ?_, (free_iff_no_tri_no_lone hG _).mpr ⟨hnotri3 d y x hndx, ?_⟩, ?_⟩
          · intro u hu; simp only [mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          · intro u hu v hv huv
            simp only [mem_insert, mem_singleton] at hu hv
            rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
            · exact (G.irrefl huv).elim
            · exact ⟨z, hdz_adj.symm, hyz.symm⟩
            · exact (hndx huv).elim
            · exact ⟨z, hyz.symm, hdz_adj.symm⟩
            · exact (G.irrefl huv).elim
            · exact ⟨z, hyz.symm, hxz.symm⟩
            · exact (hndx huv.symm).elim
            · exact ⟨z, hxz.symm, hyz.symm⟩
            · exact (G.irrefl huv).elim
          · have hd' : d ∉ ({y, x} : Finset V) := by
              simp only [mem_insert, mem_singleton, not_or]; exact ⟨hdy, hdx⟩
            rw [card_insert_of_notMem hd', card_pair hxy.ne.symm]
        · refine ⟨{d, z, x}, ?_, (free_iff_no_tri_no_lone hG _).mpr ⟨hnotri3 d z x hndx, ?_⟩, ?_⟩
          · intro u hu; simp only [mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          · intro u hu v hv huv
            simp only [mem_insert, mem_singleton] at hu hv
            rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
            · exact (G.irrefl huv).elim
            · exact (hdz_adj huv).elim
            · exact (hndx huv).elim
            · exact (hdz_adj huv.symm).elim
            · exact (G.irrefl huv).elim
            · exact ⟨y, hyz, hxy.symm⟩
            · exact (hndx huv.symm).elim
            · exact ⟨y, hxy.symm, hyz⟩
            · exact (G.irrefl huv).elim
          · have hd' : d ∉ ({z, x} : Finset V) := by
              simp only [mem_insert, mem_singleton, not_or]; exact ⟨hdz, hdx⟩
            rw [card_insert_of_notMem hd', card_pair hxz.ne.symm]
      · refine ⟨{d, y, x}, ?_, (free_iff_no_tri_no_lone hG _).mpr ⟨hnotri3 d y x hndx, ?_⟩, ?_⟩
        · intro u hu; simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption
        · intro u hu v hv huv
          simp only [mem_insert, mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact (G.irrefl huv).elim
          · exact (hdy_adj huv).elim
          · exact (hndx huv).elim
          · exact (hdy_adj huv.symm).elim
          · exact (G.irrefl huv).elim
          · exact ⟨z, hyz.symm, hxz.symm⟩
          · exact (hndx huv.symm).elim
          · exact ⟨z, hxz.symm, hyz.symm⟩
          · exact (G.irrefl huv).elim
        · have hd' : d ∉ ({y, x} : Finset V) := by
            simp only [mem_insert, mem_singleton, not_or]; exact ⟨hdy, hdx⟩
          rw [card_insert_of_notMem hd', card_pair hxy.ne.symm]
    by_cases h1 : G.Adj d a
    · by_cases h2 : G.Adj d b
      · exact hmake c a b hc ha hb hac.symm hbc.symm hab hdc hda hdb (fun h3 => hnotall ⟨h1, h2, h3⟩)
      · exact hmake b a c hb ha hc hab.symm hbc hac hdb hda hdc h2
    · exact hmake a b c ha hb hc hab hac hbc hda hdb hdc h1
  · push Not at htri
    obtain ⟨I, hIW, hIi, hI3⟩ := indep_three_of_K3_free_on G W (fun a ha b hb c hc ⟨h1, h2, h3⟩ => htri a ha b hb c hc h1 h2 h3) hW
    exact ⟨I, hIW, free_of_indep hIi, hI3⟩

private lemma free_four_of_nine {V : Type*} (G : SimpleGraph V) (hG : G.CliqueFree 4)
    (W : Finset V) (hW : 9 ≤ W.card) :
    ∃ T ⊆ W, (∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ T) ∧ T.card = 4 := by
  classical
  by_cases hdeg4 : ∃ v ∈ W, 4 ≤ (W.filter (G.Adj v)).card
  · obtain ⟨v, _, hdv⟩ := hdeg4
    obtain ⟨T, hTN, hT4⟩ := exists_subset_card_eq hdv
    exact ⟨T, hTN.trans (filter_subset _ _),
      free_of_neighbor_subset (fun u hu => (mem_filter.mp (hTN hu)).2), hT4⟩
  · push Not at hdeg4
    by_cases htri : ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c
    · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := htri
      let Na := W.filter (G.Adj a)
      let D := Na.erase c
      have hcNa : c ∈ Na := mem_filter.mpr ⟨hc, hac⟩
      have hNa_le : Na.card ≤ 3 := by dsimp only [Na]; have := hdeg4 a ha; omega
      have hD_le : D.card ≤ 2 := by dsimp only [D]; rw [card_erase_of_mem hcNa]; omega
      let W' := W \ insert a D
      have hW'card : 6 ≤ W'.card := by
        dsimp only [W']
        have h1 : (insert a D).card ≤ 3 := (card_insert_le a D).trans (by omega)
        have h2 := card_sdiff_add_card_inter W (insert a D)
        have h3 : (W ∩ insert a D).card ≤ (insert a D).card := card_le_card inter_subset_right
        omega
      obtain ⟨T', hT'W', hT'free, hT'3⟩ := free_three_of_six G hG W' hW'card
      have haT' : a ∉ T' := fun h => (mem_sdiff.mp (hT'W' h)).2 (mem_insert_self a D)
      have hT'props := (free_iff_no_tri_no_lone hG T').mp hT'free
      have hT'_adj_a : ∀ x ∈ T', G.Adj a x → x = c := by
        intro x hx hax
        have hxW' := mem_sdiff.mp (hT'W' hx)
        have hxNa : x ∈ Na := mem_filter.mpr ⟨hxW'.1, hax⟩
        by_contra hne
        exact hxW'.2 (mem_insert_of_mem (mem_erase.mpr ⟨hne, hxNa⟩))
      refine ⟨insert a T', insert_subset_iff.mpr ⟨ha, hT'W'.trans sdiff_subset⟩,
        (free_iff_no_tri_no_lone hG _).mpr ⟨?_, ?_⟩, by rw [card_insert_of_notMem haT', hT'3]⟩
      · intro x hx y hy z hz ⟨hxy, hxz, hyz⟩
        rcases mem_insert.mp hx with hxa | hx <;>
        rcases mem_insert.mp hy with hya | hy <;>
        rcases mem_insert.mp hz with hza | hz
        · rw [hxa, hya] at hxy; exact G.irrefl hxy
        · rw [hxa, hya] at hxy; exact G.irrefl hxy
        · rw [hxa, hza] at hxz; exact G.irrefl hxz
        · rw [hxa] at hxy hxz
          have h1 := hT'_adj_a y hy hxy
          have h2 := hT'_adj_a z hz hxz
          rw [h1, h2] at hyz; exact G.irrefl hyz
        · rw [hya, hza] at hyz; exact G.irrefl hyz
        · rw [hya] at hxy hyz
          have h1 := hT'_adj_a x hx hxy.symm
          have h2 := hT'_adj_a z hz hyz
          rw [h1, h2] at hxz; exact G.irrefl hxz
        · rw [hza] at hxz hyz
          have h1 := hT'_adj_a x hx hxz.symm
          have h2 := hT'_adj_a y hy hyz.symm
          rw [h1, h2] at hxy; exact G.irrefl hxy
        · exact hT'props.1 x hx y hy z hz ⟨hxy, hxz, hyz⟩
      · intro x hx y hy hxy
        rcases mem_insert.mp hx with hxa | hx <;> rcases mem_insert.mp hy with hya | hy
        · rw [hxa, hya] at hxy; exact (G.irrefl hxy).elim
        · rw [hxa] at hxy ⊢
          have hyc := hT'_adj_a y hy hxy; rw [hyc]; exact ⟨b, hab.symm, hbc⟩
        · rw [hya] at hxy ⊢
          have hxc := hT'_adj_a x hx hxy.symm; rw [hxc]; exact ⟨b, hbc, hab.symm⟩
        · exact hT'props.2 x hx y hy hxy
    · push Not at htri
      obtain ⟨I, hIW, hIi, hI4⟩ := indep_four_of_K3_free_on G W
        (fun a ha b hb c hc ⟨h1, h2, h3⟩ => htri a ha b hb c hc h1 h2 h3) hW
      exact ⟨I, hIW, free_of_indep hIi, hI4⟩

-- ============================================================================
-- Section 5: Partition-Compatibility Lemma and exact U(1), U(2), U(3), U(4)
-- ============================================================================

private lemma compatible_union_free {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (v : Fin n) (S T : Finset (Fin n))
    (hSv : ∀ u ∈ S, G.Adj v u)
    (hTfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ T)
    (hsafe : ∀ x ∈ T, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    (hcompat : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u) :
    ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ S ∪ T := by
  classical
  have hSprops := (free_iff_no_tri_no_lone hG S).mp (free_of_neighbor_subset hSv)
  have hTprops := (free_iff_no_tri_no_lone hG T).mp hTfree
  refine (free_iff_no_tri_no_lone hG (S ∪ T)).mpr ⟨?_, ?_⟩
  · intro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_union.mp ha with ha | ha <;>
    rcases mem_union.mp hb with hb | hb <;>
    rcases mem_union.mp hc with hc | hc
    · exact hSprops.1 a ha b hb c hc ⟨hab, hac, hbc⟩
    · exact (hsafe c hc).1 ⟨ha, hac.symm⟩ ⟨hb, hbc.symm⟩ hab.ne hab
    · exact (hsafe b hb).1 ⟨ha, hab.symm⟩ ⟨hc, hbc⟩ hac.ne hac
    · exact hcompat b hb c hc hbc a ha hab.symm hac.symm
    · exact (hsafe a ha).1 ⟨hb, hab⟩ ⟨hc, hac⟩ hbc.ne hbc
    · exact hcompat a ha c hc hac b hb hab hbc.symm
    · exact hcompat a ha b hb hab c hc hac hbc
    · exact hTprops.1 a ha b hb c hc ⟨hab, hac, hbc⟩
  · intro a ha b hb hab
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hSprops.2 a ha b hb hab
    · obtain ⟨z, hz1, hz2⟩ := (hsafe b hb).2 a ha hab.symm
      exact ⟨z, hz2, hz1⟩
    · exact (hsafe a ha).2 b hb hab
    · exact hTprops.2 a ha b hb hab

private lemma partition_compatible_U34 {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (v : Fin n) (S A : Finset (Fin n))
    (hSv : ∀ u ∈ S, G.Adj v u)
    (hdis : Disjoint S A)
    (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    (hpartCap : ∀ u ∈ S, (A.filter (G.Adj u)).card ≤ 9) :
    (2 * A.card > (∑ u ∈ S, (A.filter (G.Adj u)).card) + 11 →
      ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ S.card + 3 ≤ U.card) ∧
    (2 * A.card > (∑ u ∈ S, (A.filter (G.Adj u)).card) + 19 →
      ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ S.card + 4 ≤ U.card) := by
  classical
  let Z := A.filter (fun x => (S.filter (G.Adj x)).card = 0)
  let P1 := A.filter (fun x => (S.filter (G.Adj x)).card = 1)
  have hsumE : (∑ u ∈ S, (A.filter (G.Adj u)).card) = ∑ x ∈ A, (S.filter (G.Adj x)).card := by
    simp_rw [card_filter]; rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => by simp [G.adj_comm]
  have h2ZP1 : 2 * A.card ≤ (∑ u ∈ S, (A.filter (G.Adj u)).card) + 2 * Z.card + P1.card := by
    rw [hsumE]
    have hpt : ∀ x ∈ A, 2 ≤ (S.filter (G.Adj x)).card +
        (if (S.filter (G.Adj x)).card = 0 then 2 else 0) +
        (if (S.filter (G.Adj x)).card = 1 then 1 else 0) := by
      intro x _; split_ifs <;> omega
    have htot := sum_le_sum hpt
    simp only [sum_add_distrib, sum_const, smul_eq_mul] at htot
    have hZ : (∑ x ∈ A, if (S.filter (G.Adj x)).card = 0 then 2 else 0) = 2 * Z.card := by
      rw [← Finset.sum_filter]; simp [Z, mul_comm]
    have hP1 : (∑ x ∈ A, if (S.filter (G.Adj x)).card = 1 then 1 else 0) = P1.card := by
      rw [← Finset.sum_filter]; simp [P1]
    rw [hZ, hP1] at htot
    omega
  have hdisZP1 : Disjoint Z P1 :=
    disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hZP1_le_A : Z.card + P1.card ≤ A.card := by
    rw [← card_union_of_disjoint hdisZP1]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  -- Partition P1 by unique neighbor in S
  let Pu (u : Fin n) := P1.filter (G.Adj u)
  have hPu_dis : (S : Set (Fin n)).PairwiseDisjoint Pu := by
    intro u hu w hw huw
    refine Finset.disjoint_left.mpr fun x hxu hxw => huw ?_
    have h1 := (mem_filter.mp hxu).2
    have h2 := (mem_filter.mp hxw).2
    have hx1 := (mem_filter.mp (mem_filter.mp hxu).1).2
    exact card_le_one_iff.mp hx1.le (mem_filter.mpr ⟨hu, h1.symm⟩) (mem_filter.mpr ⟨hw, h2.symm⟩)
  have hP1_biUnion : S.biUnion Pu = P1 := by
    ext x
    simp only [Pu, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨u, _, hxP1, _⟩; exact hxP1
    · intro hxP1
      have hcard1 := (mem_filter.mp hxP1).2
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (S.filter (G.Adj x)).card)
      obtain ⟨huS, hxu⟩ := mem_filter.mp hu
      exact ⟨u, huS, hxP1, hxu.symm⟩
  have hP1_sum : P1.card = ∑ u ∈ S, (Pu u).card := by
    rw [← hP1_biUnion, card_biUnion hPu_dis]
  -- For each u ∈ S, Pu u is triangle-free of size <= 9, so pick independent E_u with 3*|Pu u| <= 8*|E_u|
  have hexE : ∀ u ∈ S, ∃ E ⊆ Pu u, G.IsIndepSet (E : Set (Fin n)) ∧ 3 * (Pu u).card ≤ 8 * E.card := by
    intro u hu
    have hle9 : (Pu u).card ≤ 9 :=
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hpartCap u hu)
    have h3 : ∀ a ∈ Pu u, ∀ b ∈ Pu u, ∀ c ∈ Pu u, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := fun a ha b hb c hc ⟨hab, hac, hbc⟩ =>
      not_four_clique hG (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2 hab hac hbc
    by_cases h9 : 9 ≤ (Pu u).card
    · obtain ⟨E, hE, hEi, hEc⟩ := indep_four_of_K3_free_on G (Pu u) h3 h9
      exact ⟨E, hE, hEi, by omega⟩
    · by_cases h6 : 6 ≤ (Pu u).card
      · obtain ⟨E, hE, hEi, hEc⟩ := indep_three_of_K3_free_on G (Pu u) h3 h6
        exact ⟨E, hE, hEi, by omega⟩
      · by_cases h3c : 3 ≤ (Pu u).card
        · obtain ⟨E, hE, hEi, hEc⟩ := indep_two_of_K3_free_on G (Pu u) h3 h3c
          exact ⟨E, hE, hEi, by omega⟩
        · by_cases h1 : 1 ≤ (Pu u).card
          · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Pu u).card)
            refine ⟨{x}, singleton_subset_iff.mpr hx, ?_, by simp; omega⟩
            rw [← SimpleGraph.isClique_compl, coe_singleton]
            exact SimpleGraph.isClique_singleton x
          · exact ⟨∅, empty_subset _, by simp, by simp only [card_empty, mul_zero]; omega⟩
  choose E hEPu hEi hEcard using hexE
  let Eall := S.biUnion fun u => if hu : u ∈ S then E u hu else ∅
  have hEdis : (S : Set (Fin n)).PairwiseDisjoint (fun u => if hu : u ∈ S then E u hu else ∅) := by
    intro u hu w hw huw
    have hu' : u ∈ S := hu
    have hw' : w ∈ S := hw
    change Disjoint (if hu : u ∈ S then E u hu else ∅) (if hw : w ∈ S then E w hw else ∅)
    rw [dif_pos hu', dif_pos hw']
    exact (hPu_dis hu hw huw).mono (hEPu u hu') (hEPu w hw')
  have hEall_sub_P1 : Eall ⊆ P1 := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := mem_biUnion.mp hx
    simp only [hu, ↓reduceDIte] at hxu
    exact (filter_subset _ _) (hEPu u hu hxu)
  have hEall_card : 3 * P1.card ≤ 8 * Eall.card := by
    rw [hP1_sum, card_biUnion hEdis, mul_sum, mul_sum]
    refine sum_le_sum fun u hu => ?_
    simp only [hu, ↓reduceDIte]
    exact hEcard u hu
  let W := Z ∪ Eall
  have hW_sub_A : W ⊆ A := union_subset (filter_subset _ _) (hEall_sub_P1.trans (filter_subset _ _))
  have hW_card : W.card = Z.card + Eall.card :=
    card_union_of_disjoint (hdisZP1.mono_right hEall_sub_P1)
  have hW_compat : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u := by
    intro x hx y hy hxy u hu hxu hyu
    have hxZ : x ∉ Z := fun hxZ => by
      have h0 := (mem_filter.mp hxZ).2
      have hpos : 0 < (S.filter (G.Adj x)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hxu⟩⟩
      omega
    have hyZ : y ∉ Z := fun hyZ => by
      have h0 := (mem_filter.mp hyZ).2
      have hpos : 0 < (S.filter (G.Adj y)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hyu⟩⟩
      omega
    have hxE : x ∈ Eall := (mem_union.mp hx).resolve_left hxZ
    have hyE : y ∈ Eall := (mem_union.mp hy).resolve_left hyZ
    obtain ⟨ux, hux, hxux⟩ := mem_biUnion.mp hxE
    obtain ⟨uy, huy, hyuy⟩ := mem_biUnion.mp hyE
    simp only [hux, ↓reduceDIte] at hxux
    simp only [huy, ↓reduceDIte] at hyuy
    have hux_eq : ux = u := by
      have h1 := (mem_filter.mp (hEPu ux hux hxux)).2
      have hx1 := (mem_filter.mp (mem_filter.mp (hEPu ux hux hxux)).1).2
      exact card_le_one_iff.mp hx1.le (mem_filter.mpr ⟨hux, h1.symm⟩) (mem_filter.mpr ⟨hu, hxu⟩)
    have huy_eq : uy = u := by
      have h1 := (mem_filter.mp (hEPu uy huy hyuy)).2
      have hy1 := (mem_filter.mp (mem_filter.mp (hEPu uy huy hyuy)).1).2
      exact card_le_one_iff.mp hy1.le (mem_filter.mpr ⟨huy, h1.symm⟩) (mem_filter.mpr ⟨hu, hyu⟩)
    have huxy : ux = uy := hux_eq.trans huy_eq.symm
    subst huxy
    exact hEi ux hux hxux hyuy hxy.ne hxy
  constructor
  · intro hgt
    by_cases hA9 : 9 ≤ A.card
    · obtain ⟨I, hIA, hIi, hI3⟩ := indep_three_of_K4_free G hG A hA9
      refine ⟨S ∪ I, compatible_union_free G hG v S I hSv (free_of_indep hIi)
        (fun x hx => hsafe x (hIA hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right hIA), hI3]
    · have hW6 : 6 ≤ W.card := by omega
      obtain ⟨T, hTW, hTfree, hT3⟩ := free_three_of_six G hG W hW6
      refine ⟨S ∪ T, compatible_union_free G hG v S T hSv hTfree
        (fun x hx => hsafe x (hW_sub_A (hTW hx)))
        (fun x hx y hy => hW_compat x (hTW hx) y (hTW hy)), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right (hTW.trans hW_sub_A)), hT3]
  · intro hgt
    by_cases hA18 : 18 ≤ A.card
    · obtain ⟨I, hIA, hIi, hI4⟩ := indep_four_of_K4_free G hG A hA18
      refine ⟨S ∪ I, compatible_union_free G hG v S I hSv (free_of_indep hIi)
        (fun x hx => hsafe x (hIA hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right hIA), hI4]
    · have hW9 : 9 ≤ W.card := by omega
      obtain ⟨T, hTW, hTfree, hT4⟩ := free_four_of_nine G hG W hW9
      refine ⟨S ∪ T, compatible_union_free G hG v S T hSv hTfree
        (fun x hx => hsafe x (hW_sub_A (hTW hx)))
        (fun x hx y hy => hW_compat x (hTW hx) y (hTW hy)), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right (hTW.trans hW_sub_A)), hT4]

private lemma extend_two_of_gt_four {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (v : Fin n) (S A : Finset (Fin n))
    (hSv : ∀ u ∈ S, G.Adj v u)
    (hdis : Disjoint S A)
    (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    (hgt : 2 * A.card > (∑ u ∈ S, (A.filter (G.Adj u)).card) + 4) :
    ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ S.card + 2 ≤ U.card := by
  classical
  by_cases hA4 : 4 ≤ A.card
  · obtain ⟨I, hIA, hIi, hI2⟩ := indep_two_of_K4_free G hG A hA4
    refine ⟨S ∪ I, compatible_union_free G hG v S I hSv (free_of_indep hIi)
      (fun x hx => hsafe x (hIA hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
    rw [card_union_of_disjoint (hdis.mono_right hIA), hI2]
  · have hA3 : A.card = 3 := by omega
    have hE_le1 : (∑ u ∈ S, (A.filter (G.Adj u)).card) ≤ 1 := by omega
    obtain ⟨a, S', haS', heqA, hS'2⟩ := Finset.card_eq_succ.mp hA3
    obtain ⟨b, c, hbc, rfl⟩ := card_eq_two.mp hS'2
    have hAeq : A = {a, b, c} := heqA.symm
    have hab_ne : a ≠ b := fun h => haS' (by simp [h])
    have hac_ne : a ≠ c := fun h => haS' (by simp [h])
    have haA : a ∈ A := by rw [hAeq]; simp
    have hbA : b ∈ A := by rw [hAeq]; simp
    have hcA : c ∈ A := by rw [hAeq]; simp
    -- Either A has a non-edge (independent pair -> done) or A is K3 (every edge in a triangle, and e(S,A)<=1 => some pair shares no S-neighbor!)
    by_cases h1 : G.Adj a b
    · by_cases h2 : G.Adj a c
      · by_cases h3 : G.Adj b c
        · -- A is a triangle {a,b,c}, and total crossing edges <= 1, so no u ∈ S sees 2 vertices of A!
          have hno2 : ∀ u ∈ S, ¬ (G.Adj a u ∧ G.Adj b u) := by
            intro u hu ⟨hau, hbu⟩
            have h2u : 2 ≤ (A.filter (G.Adj u)).card := by
              have hsub : ({a, b} : Finset (Fin n)) ⊆ A.filter (G.Adj u) := by
                intro x hx; simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact mem_filter.mpr ⟨haA, hau.symm⟩
                · exact mem_filter.mpr ⟨hbA, hbu.symm⟩
              have := card_le_card hsub; rwa [card_pair hab_ne] at this
            have hle := single_le_sum (f := fun u => (A.filter (G.Adj u)).card) (fun _ _ => Nat.zero_le _) hu
            omega
          have hTfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ ({a, b} : Finset (Fin n)) := by
            refine (free_iff_no_tri_no_lone hG {a, b}).mpr ⟨?_, ?_⟩
            · intro x hx y hy z hz ⟨hxy, hxz, hyz⟩
              simp only [mem_insert, mem_singleton] at hx hy hz
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
              all_goals first | exact G.irrefl hxy | exact G.irrefl hxz | exact G.irrefl hyz
            · intro x hx y hy hxy
              simp only [mem_insert, mem_singleton] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact (G.irrefl hxy).elim
              · exact ⟨c, h2.symm, h3.symm⟩
              · exact ⟨c, h3.symm, h2.symm⟩
              · exact (G.irrefl hxy).elim
          have hTsub : ({a, b} : Finset (Fin n)) ⊆ A := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
          refine ⟨S ∪ {a, b}, compatible_union_free G hG v S {a, b} hSv hTfree
            (fun x hx => hsafe x (hTsub hx)) ?_, ?_⟩
          · intro x hx y hy hxy u hu hxu hyu
            simp only [mem_insert, mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact G.irrefl hxy
            · exact hno2 u hu ⟨hxu, hyu⟩
            · exact hno2 u hu ⟨hyu, hxu⟩
            · exact G.irrefl hxy
          · rw [card_union_of_disjoint (hdis.mono_right hTsub), card_pair hab_ne]
        · have hIi : G.IsIndepSet (({b, c} : Finset (Fin n)) : Set (Fin n)) := by
            intro x hx y hy hxy hadj
            simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact hxy rfl
            · exact h3 hadj
            · exact h3 hadj.symm
            · exact hxy rfl
          have hIsub : ({b, c} : Finset (Fin n)) ⊆ A := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
          refine ⟨S ∪ {b, c}, compatible_union_free G hG v S {b, c} hSv (free_of_indep hIi)
            (fun x hx => hsafe x (hIsub hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
          rw [card_union_of_disjoint (hdis.mono_right hIsub), card_pair hbc]
      · have hIi : G.IsIndepSet (({a, c} : Finset (Fin n)) : Set (Fin n)) := by
          intro x hx y hy hxy hadj
          simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact hxy rfl
          · exact h2 hadj
          · exact h2 hadj.symm
          · exact hxy rfl
        have hIsub : ({a, c} : Finset (Fin n)) ⊆ A := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        refine ⟨S ∪ {a, c}, compatible_union_free G hG v S {a, c} hSv (free_of_indep hIi)
          (fun x hx => hsafe x (hIsub hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
        rw [card_union_of_disjoint (hdis.mono_right hIsub), card_pair hac_ne]
    · have hIi : G.IsIndepSet (({a, b} : Finset (Fin n)) : Set (Fin n)) := by
        intro x hx y hy hxy hadj
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact hxy rfl
        · exact h1 hadj
        · exact h1 hadj.symm
        · exact hxy rfl
      have hIsub : ({a, b} : Finset (Fin n)) ⊆ A := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      refine ⟨S ∪ {a, b}, compatible_union_free G hG v S {a, b} hSv (free_of_indep hIi)
        (fun x hx => hsafe x (hIsub hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right hIsub), card_pair hab_ne]


-- ============================================================================
-- Section 6: Exact full-neighborhood safe-outsider bounds U(9,2)<=10, U(8,3)<=16
-- ============================================================================

private lemma lone_nbhd_indep {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n)
    (B : Finset (Fin n))
    (hB : ∀ x ∈ B, G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x) :
    G.IsIndepSet (B : Set (Fin n)) := by
  intro x hx y hy _ hxy
  exact (hB x hx).2 ⟨y, (hB y hy).1.symm, hxy.symm⟩

private lemma full_nbhd_disj_lone {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S L : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w) :
    (∀ w ∈ L, ∀ u ∈ S, ¬ G.Adj w u) ∧ (∀ w1 ∈ L, ∀ w2 ∈ L, ¬ G.Adj w1 w2) := by
  refine ⟨fun w hw u hu hwu => (hL w hw).2 ⟨u, (hS u hu).symm, hwu.symm⟩,
    fun w1 hw1 w2 hw2 h12 => (hL w1 hw1).2 ⟨w2, (hL w2 hw2).1.symm, h12.symm⟩⟩

private lemma safe_for_union_lone {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S L : Finset (Fin n)) (x : Fin n)
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)
    (hxS : G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    (hxL : ∀ w ∈ L, G.Adj x w → ∃ z, G.Adj z x ∧ G.Adj z w) :
    G.IsIndepSet {a | a ∈ S ∪ L ∧ G.Adj x a} ∧
      ∀ a ∈ S ∪ L, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a := by
  have hno := full_nbhd_disj_lone G v S L hS hL
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab hadj
    rcases mem_union.mp ha.1 with haS | haL <;> rcases mem_union.mp hb.1 with hbS | hbL
    · exact hxS.1 ⟨haS, ha.2⟩ ⟨hbS, hb.2⟩ hab hadj
    · exact hno.1 b hbL a haS hadj.symm
    · exact hno.1 a haL b hbS hadj
    · exact hno.2 a haL b hbL hadj
  · intro a ha hxa
    rcases mem_union.mp ha with haS | haL
    · exact hxS.2 a haS hxa
    · exact hxL a haL hxa

private lemma Bstar_card_le_one {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (S L : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)
    (hdisSL : Disjoint S L)
    (hcard11 : S.card + L.card = 11)
    (w : Fin n) (hwL : w ∈ L)
    (B : Finset (Fin n))
    (hBdis : Disjoint (S ∪ L) B)
    (hBlone : ∀ x ∈ B, G.Adj w x ∧ ¬ ∃ z, G.Adj z w ∧ G.Adj z x)
    (hBsafeS : ∀ x ∈ B, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    (hBsafeL : ∀ x ∈ B, ∀ w' ∈ L.erase w, G.Adj x w' → ∃ z, G.Adj z x ∧ G.Adj z w') :
    B.card ≤ 1 := by
  classical
  let S' := S ∪ L.erase w
  have hS'v : ∀ u ∈ S', G.Adj v u := by
    intro u hu
    rcases mem_union.mp hu with h1 | h2
    · exact hS u h1
    · exact (hL u (erase_subset w L h2)).1
  have hS'card : S'.card = 10 := by
    rw [card_union_of_disjoint (hdisSL.mono_right (erase_subset w L)), card_erase_of_mem hwL]
    have hwpos : 0 < L.card := card_pos.mpr ⟨w, hwL⟩
    omega
  have hBi : G.IsIndepSet (B : Set (Fin n)) := lone_nbhd_indep G w B hBlone
  have hUfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ S' ∪ B :=
    compatible_union_free G hG v S' B hS'v (free_of_indep hBi)
      (fun x hx => safe_for_union_lone G v S (L.erase w) x hS
        (fun w' hw' => hL w' (erase_subset w L hw')) (hBsafeS x hx) (hBsafeL x hx))
      (fun x hx y hy hxy => (hBi hx hy hxy.ne hxy).elim)
  have hdis' : Disjoint S' B := hBdis.mono_left (union_subset_union_right (erase_subset w L))
  have hle := hno12 (S' ∪ B) hUfree
  rw [card_union_of_disjoint hdis', hS'card] at hle
  omega

private lemma Bstar_core_card_le_one {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (S L : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)
    (hdisSL : Disjoint S L)
    (hcard11 : S.card + L.card = 11)
    (u : Fin n) (huS : u ∈ S)
    (B : Finset (Fin n))
    (hBdis : Disjoint (S ∪ L) B)
    (hBlone : ∀ x ∈ B, G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x)
    (hBnoS : ∀ x ∈ B, ∀ a ∈ S.erase u, ¬ G.Adj x a)
    (hBsafeL : ∀ x ∈ B, ∀ w ∈ L, G.Adj x w → ∃ z, G.Adj z x ∧ G.Adj z w) :
    B.card ≤ 1 := by
  classical
  let S' := S.erase u ∪ L
  have hS'v : ∀ a ∈ S', G.Adj v a := by
    intro a ha
    rcases mem_union.mp ha with h1 | h2
    · exact hS a (erase_subset u S h1)
    · exact (hL a h2).1
  have hS'card : S'.card = 10 := by
    rw [card_union_of_disjoint (hdisSL.mono_left (erase_subset u S)), card_erase_of_mem huS]
    have hupos : 0 < S.card := card_pos.mpr ⟨u, huS⟩
    omega
  have hBi : G.IsIndepSet (B : Set (Fin n)) := lone_nbhd_indep G u B hBlone
  have hsafe : ∀ x ∈ B, G.IsIndepSet {a | a ∈ S' ∧ G.Adj x a} ∧
      ∀ a ∈ S', G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a := by
    intro x hx
    refine safe_for_union_lone G v (S.erase u) L x
      (fun a ha => hS a (erase_subset u S ha)) hL ?_ (hBsafeL x hx)
    refine ⟨?_, ?_⟩
    · intro a ha _ _ _ _
      exact (hBnoS x hx a ha.1 ha.2).elim
    · intro a ha hxa
      exact (hBnoS x hx a ha hxa).elim
  have hUfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ S' ∪ B :=
    compatible_union_free G hG v S' B hS'v (free_of_indep hBi) hsafe
      (fun x hx y hy hxy => (hBi hx hy hxy.ne hxy).elim)
  have hdis' : Disjoint S' B := hBdis.mono_left (union_subset_union_left (erase_subset u S))
  have hle := hno12 (S' ∪ B) hUfree
  rw [card_union_of_disjoint hdis', hS'card] at hle
  omega

private lemma safe_indep_card_le {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (S I : Finset (Fin n))
    (hSv : ∀ u ∈ S, G.Adj v u)
    (hdis : Disjoint S I)
    (hIi : G.IsIndepSet (I : Set (Fin n)))
    (hsafe : ∀ x ∈ I, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) :
    S.card + I.card ≤ 11 := by
  have hUfree := compatible_union_free G hG v S I hSv (free_of_indep hIi) hsafe
    (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim)
  have hle := hno12 (S ∪ I) hUfree
  rwa [card_union_of_disjoint hdis] at hle

private lemma AT_has_lone_to_L {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (S L : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)
    (hdisSL : Disjoint S L)
    (hcard11 : S.card + L.card = 11)
    (x : Fin n) (hxS : x ∉ S) (hxL : x ∉ L)
    (hsafeS : G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) :
    ∃ w ∈ L, G.Adj w x ∧ ¬ ∃ z, G.Adj z w ∧ G.Adj z x := by
  by_contra! hnone
  have hxL' : ∀ w ∈ L, G.Adj x w → ∃ z, G.Adj z x ∧ G.Adj z w := by
    intro w hw hxw
    obtain ⟨z, hzw, hzx⟩ := hnone w hw hxw.symm
    exact ⟨z, hzx, hzw⟩
  have hIi : G.IsIndepSet (({x} : Finset (Fin n)) : Set (Fin n)) := by
    rw [← SimpleGraph.isClique_compl, coe_singleton]
    exact SimpleGraph.isClique_singleton x
  have hUfree := compatible_union_free G hG v (S ∪ L) {x}
    (fun u hu => (mem_union.mp hu).elim (hS u) (fun h => (hL u h).1))
    (free_of_indep hIi)
    (fun y hy => by
      rw [mem_singleton.mp hy]
      exact safe_for_union_lone G v S L x hS hL hsafeS hxL')
    (fun y hy z hz hyz => (hIi hy hz hyz.ne hyz).elim)
  have hdis : Disjoint (S ∪ L) {x} :=
    disjoint_singleton_right.mpr (by simp [hxS, hxL])
  have hle := hno12 ((S ∪ L) ∪ {x}) hUfree
  rw [card_union_of_disjoint hdis, card_union_of_disjoint hdisSL, card_singleton] at hle
  omega

private lemma U_nine_two_le_ten {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (S L A : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)
    (hdisSL : Disjoint S L)
    (hScard : S.card = 9) (hLcard : L.card = 2)
    (hLA : L ⊆ A)
    (hdisSA : Disjoint S A)
    (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) :
    A.card ≤ 5 := by
  classical
  obtain ⟨w1, w2, hw12, hLeq⟩ := card_eq_two.mp hLcard
  have hw1L : w1 ∈ L := by rw [hLeq]; simp
  have hw2L : w2 ∈ L := by rw [hLeq]; simp
  let AT := A \ L
  let B1 := AT.filter (fun x => (G.Adj w1 x ∧ ¬ ∃ z, G.Adj z w1 ∧ G.Adj z x) ∧
    ¬ (G.Adj w2 x ∧ ¬ ∃ z, G.Adj z w2 ∧ G.Adj z x))
  let N2 := AT.filter (fun x => G.Adj w2 x ∧ ¬ ∃ z, G.Adj z w2 ∧ G.Adj z x)
  have hATsub : AT ⊆ B1 ∪ N2 := by
    intro x hx
    have hxA : x ∈ A := (mem_sdiff.mp hx).1
    have hxL : x ∉ L := (mem_sdiff.mp hx).2
    have hxS : x ∉ S := disjoint_right.mp hdisSA hxA
    obtain ⟨w, hwL, hwx⟩ := AT_has_lone_to_L G hG hno12 v S L hS hL hdisSL (by omega) x hxS hxL (hsafe x hxA)
    by_cases h2 : G.Adj w2 x ∧ ¬ ∃ z, G.Adj z w2 ∧ G.Adj z x
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, h2⟩)
    · have hw1 : w = w1 := by
        rw [hLeq] at hwL; simp only [mem_insert, mem_singleton] at hwL
        rcases hwL with rfl | rfl
        · rfl
        · exact (h2 hwx).elim
      subst hw1
      exact mem_union_left _ (mem_filter.mpr ⟨hx, hwx, h2⟩)
  have hB1 : B1.card ≤ 1 := by
    refine Bstar_card_le_one G hG hno12 v S L hS hL hdisSL (by omega) w1 hw1L B1 ?_ ?_ ?_ ?_
    · refine disjoint_union_left.mpr ⟨hdisSA.mono_right ((filter_subset _ _).trans sdiff_subset),
        disjoint_left.mpr fun y hyL hyB => (mem_sdiff.mp (mem_filter.mp hyB).1).2 hyL⟩
    · exact fun x hx => (mem_filter.mp hx).2.1
    · exact fun x hx => hsafe x (mem_sdiff.mp (mem_filter.mp hx).1).1
    · intro x hx w' hw' hxw'
      have hw'2 : w' = w2 := by
        have h1 := mem_erase.mp hw'
        rw [hLeq] at h1
        simp only [mem_insert, mem_singleton] at h1
        rcases h1.2 with rfl | rfl
        · exact (h1.1 rfl).elim
        · rfl
      subst hw'2
      by_contra hno
      exact (mem_filter.mp hx).2.2 ⟨hxw'.symm, fun ⟨z, hz1, hz2⟩ => hno ⟨z, hz2, hz1⟩⟩
  have hN2 : N2.card ≤ 2 := by
    have hle := safe_indep_card_le G hG hno12 v S N2 hS
      (hdisSA.mono_right ((filter_subset _ _).trans sdiff_subset))
      (lone_nbhd_indep G w2 N2 (fun x hx => (mem_filter.mp hx).2))
      (fun x hx => hsafe x (mem_sdiff.mp (mem_filter.mp hx).1).1)
    omega
  have hATle : AT.card ≤ 3 := (card_le_card hATsub).trans ((card_union_le B1 N2).trans (by omega))
  have hsplit : AT.card + L.card = A.card := card_sdiff_add_card_eq_card hLA
  omega

private lemma U_eight_three_props {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (S L A : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)
    (hdisSL : Disjoint S L)
    (hScard : S.card = 8) (hLcard : L.card = 3)
    (hLA : L ⊆ A)
    (hdisSA : Disjoint S A)
    (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) :
    A.card ≤ 9 ∧
    2 * A.card ≤ (∑ u ∈ S, (A.filter (G.Adj u)).card) + 16 ∧
    ((∃ x ∈ A \ L, ∀ w ∈ L, G.Adj w x ∧ ¬ ∃ z, G.Adj z w ∧ G.Adj z x) → A.card ≤ 8) := by
  classical
  let AT := A \ L
  let lone (a b : Fin n) : Prop := G.Adj a b ∧ ¬ ∃ z, G.Adj z a ∧ G.Adj z b
  let degL (x : Fin n) : ℕ := (L.filter (fun w => lone w x)).card
  have hpos : ∀ x ∈ AT, 1 ≤ degL x := by
    intro x hx
    have hxA : x ∈ A := (mem_sdiff.mp hx).1
    have hxL : x ∉ L := (mem_sdiff.mp hx).2
    have hxS : x ∉ S := disjoint_right.mp hdisSA hxA
    obtain ⟨w, hwL, hwx⟩ := AT_has_lone_to_L G hG hno12 v S L hS hL hdisSL (by omega) x hxS hxL (hsafe x hxA)
    exact card_pos.mpr ⟨w, mem_filter.mpr ⟨hwL, hwx⟩⟩
  let B1 := AT.filter (fun x => degL x = 1)
  let Q := AT.filter (fun x => 2 ≤ degL x)
  have hATcard : AT.card = B1.card + Q.card := by
    have hdis : Disjoint B1 Q :=
      disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [← card_union_of_disjoint hdis]
    congr 1
    ext x
    simp only [B1, Q, mem_union, mem_filter]
    constructor
    · intro hx
      have := hpos x hx
      by_cases h1 : degL x = 1
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hB1w : ∀ w ∈ L, (B1.filter (fun x => lone w x)).card ≤ 1 := by
    intro w hwL
    refine Bstar_card_le_one G hG hno12 v S L hS hL hdisSL (by omega) w hwL (B1.filter (fun x => lone w x)) ?_ ?_ ?_ ?_
    · refine disjoint_union_left.mpr ⟨hdisSA.mono_right (((filter_subset _ _).trans (filter_subset _ _)).trans sdiff_subset),
        disjoint_left.mpr fun y hyL hyB => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hyB).1).1).2 hyL⟩
    · exact fun x hx => (mem_filter.mp hx).2
    · exact fun x hx => hsafe x (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
    · intro x hx w' hw' hxw'
      by_contra hno
      have hlw' : lone w' x := ⟨hxw'.symm, fun ⟨z, hz1, hz2⟩ => hno ⟨z, hz2, hz1⟩⟩
      have hlw : lone w x := (mem_filter.mp hx).2
      have hdeg1 : degL x = 1 := (mem_filter.mp (mem_filter.mp hx).1).2
      have hne : w' ≠ w := (mem_erase.mp hw').1
      have hw'L : w' ∈ L := erase_subset w L hw'
      exact hne (card_le_one_iff.mp hdeg1.le (mem_filter.mpr ⟨hw'L, hlw'⟩) (mem_filter.mpr ⟨hwL, hlw⟩))
  have hNw : ∀ w ∈ L, (AT.filter (fun x => lone w x)).card ≤ 3 := by
    intro w hwL
    have hle := safe_indep_card_le G hG hno12 v S (AT.filter (fun x => lone w x)) hS
      (hdisSA.mono_right ((filter_subset _ _).trans sdiff_subset))
      (lone_nbhd_indep G w _ (fun x hx => (mem_filter.mp hx).2))
      (fun x hx => hsafe x (mem_sdiff.mp (mem_filter.mp hx).1).1)
    omega
  have hsumB1 : B1.card = ∑ w ∈ L, (B1.filter (fun x => lone w x)).card := by
    have h1 : B1.card = ∑ x ∈ B1, degL x := by
      trans ∑ _x ∈ B1, 1
      · simp
      · exact sum_congr rfl fun x hx => ((mem_filter.mp hx).2).symm
    rw [h1]
    simp_rw [degL, card_filter]
    rw [sum_comm]
  have hB1le3 : B1.card ≤ 3 := by
    rw [hsumB1]
    calc ∑ w ∈ L, (B1.filter (fun x => lone w x)).card
      _ ≤ ∑ _w ∈ L, 1 := sum_le_sum hB1w
      _ = 3 := by simp [hLcard]
  have hsumAT : (∑ x ∈ AT, degL x) ≤ 9 := by
    have hswap : (∑ x ∈ AT, degL x) = ∑ w ∈ L, (AT.filter (fun x => lone w x)).card := by
      simp_rw [degL, card_filter]; rw [sum_comm]
    rw [hswap]
    calc ∑ w ∈ L, (AT.filter (fun x => lone w x)).card
      _ ≤ ∑ _w ∈ L, 3 := sum_le_sum hNw
      _ = 9 := by simp [hLcard]
  have hsumSplit : (∑ x ∈ AT, degL x) = B1.card + ∑ x ∈ Q, degL x := by
    have hdis : Disjoint B1 Q :=
      disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hunion : B1 ∪ Q = AT := by
      ext x; simp only [B1, Q, mem_union, mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have := hpos x hx
        by_cases h1 : degL x = 1
        · exact Or.inl ⟨hx, h1⟩
        · exact Or.inr ⟨hx, by omega⟩
    rw [← hunion, sum_union hdis]
    congr 1
    trans ∑ _x ∈ B1, 1
    · exact sum_congr rfl fun x hx => (mem_filter.mp hx).2
    · simp
  have hQbound : 2 * Q.card + ∑ x ∈ Q, (degL x - 2) = ∑ x ∈ Q, degL x := by
    have hpt : ∀ x ∈ Q, 2 + (degL x - 2) = degL x := fun x hx => by have := (mem_filter.mp hx).2; omega
    rw [← sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
  have hmain : 2 * AT.card + ∑ x ∈ Q, (degL x - 2) ≤ 12 := by omega
  have hAcard_eq : A.card = AT.card + 3 := by
    have : AT.card + L.card = A.card := card_sdiff_add_card_eq_card hLA
    omega
  have hAle9 : A.card ≤ 9 := by omega
  refine ⟨hAle9, ?_, ?_⟩
  · by_cases hA9 : A.card = 9
    · by_contra! hlt
      have hE_le1 : (∑ u ∈ S, (A.filter (G.Adj u)).card) ≤ 1 := by omega
      have hcompat : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u := by
        intro x hx y hy hxy u hu hxu hyu
        have h2u : 2 ≤ (A.filter (G.Adj u)).card := by
          have hsub : ({x, y} : Finset (Fin n)) ⊆ A.filter (G.Adj u) := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_filter.mpr ⟨hx, hxu.symm⟩
            · exact mem_filter.mpr ⟨hy, hyu.symm⟩
          have := card_le_card hsub
          rwa [card_pair hxy.ne] at this
        have hle := single_le_sum (f := fun u => (A.filter (G.Adj u)).card) (fun _ _ => Nat.zero_le _) hu
        omega
      obtain ⟨T, hTA, hTfree, hT4⟩ := free_four_of_nine G hG A (by omega)
      have hUfree := compatible_union_free G hG v S T hS hTfree
        (fun x hx => hsafe x (hTA hx)) (fun x hx y hy => hcompat x (hTA hx) y (hTA hy))
      have hle := hno12 (S ∪ T) hUfree
      rw [card_union_of_disjoint (hdisSA.mono_right hTA), hScard, hT4] at hle
      omega
    · omega
  · rintro ⟨x, hxAT, hxall⟩
    have hx3 : degL x = 3 := by
      have heq : L.filter (fun w => lone w x) = L := filter_true_of_mem fun w hw => hxall w hw
      dsimp only [degL]; rw [heq, hLcard]
    have hxQ : x ∈ Q := mem_filter.mpr ⟨hxAT, by omega⟩
    have hge1 : 1 ≤ ∑ y ∈ Q, (degL y - 2) := by
      have := single_le_sum (f := fun y => degL y - 2) (fun _ _ => Nat.zero_le _) hxQ
      omega
    omega

-- ============================================================================
-- Section 7: Core-averaged bound with slack, closing n = 58, n = 57, and
-- tightening n = 56 to loneDeg >= 3
-- ============================================================================

private lemma core_averaged_outsider_with_slack {n : ℕ} (G C : SimpleGraph (Fin n))
    (hCG : C ≤ G) (hdens : C.edgeFinset.card ≤ (C.cliqueFinset 3).card)
    (Vc : Finset (Fin n)) (hVc : Vc = univ.filter (fun v : Fin n => 0 < C.degree v))
    (loneDeg : Fin n → ℕ)
    (hloneDeg : ∀ u, loneDeg u = (univ.filter fun w => G.Adj u w ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z w).card)
    (A : Fin n → Finset (Fin n))
    (hA : ∀ v, A v = (insert v (C.neighborFinset v))ᶜ.filter (fun x =>
      G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
      ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)) :
    (∑ v ∈ Vc, (2 * n + 2 * C.degree v +
      ∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card)) +
    (∑ v ∈ Vc, ∑ x ∈ (insert v (C.neighborFinset v))ᶜ \ A v,
      (((C.neighborFinset v).filter (G.Adj x)).card +
        ((C.neighborFinset v).filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2)) +
    (∑ v ∈ Vc, ∑ u ∈ C.neighborFinset v,
      (loneDeg u - ((insert v (C.neighborFinset v))ᶜ.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card)) ≤
      ∑ v ∈ Vc, (2 * (A v).card + 2 + C.degree v * (G.degree v + loneDeg v)) := by
  classical
  have hper : ∀ v : Fin n,
      2 * n + (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) +
        (∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card) +
        (∑ x ∈ (insert v (C.neighborFinset v))ᶜ \ A v,
          (((C.neighborFinset v).filter (G.Adj x)).card +
            ((C.neighborFinset v).filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2)) +
        (∑ u ∈ C.neighborFinset v,
          (loneDeg u - ((insert v (C.neighborFinset v))ᶜ.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card)) ≤
      2 * (A v).card + C.degree v + 2 +
        ∑ u ∈ C.neighborFinset v, (G.degree u + loneDeg u) := by
    intro v
    let S := C.neighborFinset v
    let X := (insert v S)ᶜ
    let B := X \ A v
    have hAX : A v ⊆ X := by rw [hA v]; exact filter_subset _ _
    have hBX : B ⊆ X := sdiff_subset
    have hunsafe : ∀ x ∈ B,
        2 ≤ (S.filter (G.Adj x)).card +
          (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card := by
      intro x hx
      have hxX : x ∈ X := (mem_sdiff.mp hx).1
      have hbad : ¬ (G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
          ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) := by
        intro hok
        apply (mem_sdiff.mp hx).2
        rw [hA v]
        exact mem_filter.mpr ⟨hxX, hok⟩
      by_cases hl : ∃ a ∈ S, G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a
      · obtain ⟨a, ha, hadj, hlone⟩ := hl
        have h1 : 0 < (S.filter (G.Adj x)).card := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hadj⟩⟩
        have h2 : 0 < (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card :=
          card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hadj, hlone⟩⟩
        omega
      · by_contra! hlt
        apply hbad
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab _
          have hle1 : (S.filter (G.Adj x)).card ≤ 1 := by omega
          exact hab (card_le_one_iff.mp hle1 (mem_filter.mpr ha) (mem_filter.mpr hb))
        · intro a ha hadj
          by_contra hnone
          exact hl ⟨a, ha, hadj, hnone⟩
    have hBbound : 2 * B.card +
        (∑ x ∈ B, ((S.filter (G.Adj x)).card +
          (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2)) ≤
        (∑ u ∈ S, (B.filter (G.Adj u)).card) +
        (∑ u ∈ S, (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card) := by
      have hpt : ∀ x ∈ B, 2 + ((S.filter (G.Adj x)).card +
          (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2) =
          (S.filter (G.Adj x)).card +
          (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card := fun x hx => by
        have := hunsafe x hx; omega
      calc
        2 * B.card + (∑ x ∈ B, ((S.filter (G.Adj x)).card +
            (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2))
          = ∑ x ∈ B, (2 + ((S.filter (G.Adj x)).card +
              (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2)) := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
        _ = ∑ x ∈ B, ((S.filter (G.Adj x)).card +
              (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card) :=
            sum_congr rfl hpt
        _ = (∑ x ∈ B, (S.filter (G.Adj x)).card) +
            (∑ x ∈ B, (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card) :=
            sum_add_distrib
        _ ≤ (∑ x ∈ B, (S.filter (G.Adj x)).card) +
            (∑ x ∈ X, (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card) :=
            Nat.add_le_add_left (sum_le_sum_of_subset_of_nonneg hBX (fun _ _ _ => Nat.zero_le _)) _
        _ = (∑ u ∈ S, (B.filter (G.Adj u)).card) +
            (∑ u ∈ S, (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card) := by
            congr 1
            · simp_rw [card_filter]; rw [sum_comm]
              exact sum_congr rfl fun u _ => sum_congr rfl fun x _ => by simp [G.adj_comm]
            · simp_rw [card_filter]; rw [sum_comm]
              refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => ?_
              have hiff : (G.Adj x u ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z u) ↔
                  (G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x) := by
                constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, fun ⟨z, hz1, hz2⟩ => h2 ⟨z, hz2, hz1⟩⟩
              exact if_congr hiff rfl rfl
    have hpart : (∑ u ∈ S, (B.filter (G.Adj u)).card) + (∑ u ∈ S, ((A v).filter (G.Adj u)).card) =
        ∑ u ∈ S, (X.filter (G.Adj u)).card := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro u _
      have hdis : Disjoint (B.filter (G.Adj u)) ((A v).filter (G.Adj u)) :=
        Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
      rw [← card_union_of_disjoint hdis, ← filter_union, sdiff_union_of_subset hAX]
    have hcap : ∀ u ∈ S,
        (X.filter (G.Adj u)).card + (S.filter (C.Adj u)).card + 1 ≤ G.degree u ∧
        (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card ≤ loneDeg u := by
      intro u hu
      have huv : G.Adj u v := hCG ((C.mem_neighborFinset v u).mp hu).symm
      constructor
      · have hdis1 : Disjoint (X.filter (G.Adj u)) (S.filter (C.Adj u)) := by
          apply Finset.disjoint_left.mpr
          intro x hx1 hx2
          exact (mem_compl.mp (mem_filter.mp hx1).1) (mem_insert_of_mem (mem_filter.mp hx2).1)
        have hnv : v ∉ (X.filter (G.Adj u)) ∪ (S.filter (C.Adj u)) := by
          intro hv
          rcases mem_union.mp hv with h1 | h2
          · exact (mem_compl.mp (mem_filter.mp h1).1) (mem_insert_self _ _)
          · exact C.notMem_neighborFinset_self v (mem_filter.mp h2).1
        have hsub : insert v ((X.filter (G.Adj u)) ∪ (S.filter (C.Adj u))) ⊆ G.neighborFinset u := by
          intro x hx
          apply (G.mem_neighborFinset u x).mpr
          rcases mem_insert.mp hx with rfl | hx
          · exact huv
          · rcases mem_union.mp hx with h1 | h2
            · exact (mem_filter.mp h1).2
            · exact hCG (mem_filter.mp h2).2
        have hle := card_le_card hsub
        rw [card_insert_of_notMem hnv, card_union_of_disjoint hdis1, G.card_neighborFinset_eq_degree] at hle
        omega
      · rw [hloneDeg u]
        exact card_le_card (filter_subset_filter _ (subset_univ X))
    have hsumcap : (∑ u ∈ S, (X.filter (G.Adj u)).card) +
        (∑ u ∈ S, (S.filter (C.Adj u)).card) + S.card +
        (∑ u ∈ S, (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card) +
        (∑ u ∈ S, (loneDeg u - (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card)) ≤
        ∑ u ∈ S, (G.degree u + loneDeg u) := by
      have h1 : (∑ u ∈ S, ((X.filter (G.Adj u)).card + (S.filter (C.Adj u)).card + 1 +
          (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card +
          (loneDeg u - (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card))) ≤
          ∑ u ∈ S, (G.degree u + loneDeg u) :=
        sum_le_sum fun u hu => by have := hcap u hu; omega
      simpa only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] using h1
    have hXcard : X.card + (S.card + 1) = n := by
      have hvS : v ∉ S := C.notMem_neighborFinset_self v
      change (insert v S)ᶜ.card + (S.card + 1) = n
      rw [← card_insert_of_notMem hvS, card_compl_add_card, Fintype.card_fin]
    have hAB : B.card + (A v).card = X.card := card_sdiff_add_card_eq_card hAX
    have hScard : S.card = C.degree v := C.card_neighborFinset_eq_degree v
    dsimp only [S, X, B] at hBbound hpart hsumcap hXcard hScard hAB
    omega
  have hsum_per := sum_le_sum (s := Vc) fun v _ => hper v
  simp only [sum_add_distrib] at hsum_per
  have hlink_Vc : (∑ v ∈ Vc, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
      ∑ v : Fin n, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
    apply sum_subset (subset_univ Vc)
    intro v _ hv
    have h0 : C.degree v = 0 := by
      rw [hVc] at hv
      simp only [mem_filter, mem_univ, true_and, not_lt] at hv
      omega
    have he : C.neighborFinset v = ∅ := card_eq_zero.mp (by rw [C.card_neighborFinset_eq_degree]; exact h0)
    simp [he]
  have hdeg_Vc : (∑ v ∈ Vc, C.degree v) = ∑ v : Fin n, C.degree v := by
    apply sum_subset (subset_univ Vc)
    intro v _ hv
    rw [hVc] at hv
    simp only [mem_filter, mem_univ, true_and, not_lt] at hv
    omega
  have hlink_ge : 3 * ∑ v ∈ Vc, C.degree v ≤
      ∑ v ∈ Vc, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
    rw [hlink_Vc, sum_link_eq_six_tri, hdeg_Vc, C.sum_degrees_eq_twice_card_edges]
    omega
  have hswap : ∀ f : Fin n → ℕ,
      (∑ v ∈ Vc, ∑ u ∈ C.neighborFinset v, f u) = ∑ v ∈ Vc, C.degree v * f v := by
    intro f
    have hfull : (∑ v ∈ Vc, ∑ u ∈ C.neighborFinset v, f u) =
        ∑ v : Fin n, ∑ u ∈ C.neighborFinset v, f u := by
      apply sum_subset (subset_univ Vc)
      intro v _ hv
      have h0 : C.degree v = 0 := by
        rw [hVc] at hv
        simp only [mem_filter, mem_univ, true_and, not_lt] at hv; omega
      have he : C.neighborFinset v = ∅ := card_eq_zero.mp (by rw [C.card_neighborFinset_eq_degree]; exact h0)
      simp [he]
    rw [hfull]
    have h1 : (∑ v : Fin n, ∑ u ∈ C.neighborFinset v, f u) = ∑ u : Fin n, C.degree u * f u := by
      have hN : ∀ v : Fin n, C.neighborFinset v = univ.filter (C.Adj v) := fun v => by ext; simp
      simp_rw [hN, sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      have h2 : (∑ v : Fin n, if C.Adj v u then f u else 0) =
          ∑ _v ∈ C.neighborFinset u, f u := by
        rw [hN, sum_filter]
        exact sum_congr rfl fun v _ => by simp [C.adj_comm]
      rw [h2, sum_const, smul_eq_mul, C.card_neighborFinset_eq_degree]
    rw [h1]
    symm
    apply sum_subset (subset_univ Vc)
    intro v _ hv
    have h0 : C.degree v = 0 := by
      rw [hVc] at hv
      simp only [mem_filter, mem_univ, true_and, not_lt] at hv; omega
    simp [h0]
  rw [hswap (fun u => G.degree u), hswap loneDeg] at hsum_per
  simp only [mul_add, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hsum_per ⊢
  omega

theorem case_ge53 {n : ℕ} (hn : 53 ≤ n) (hHeq : Erdos151.H n = 12)
    (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 11) :
    G.cliqueTransversalNumber ≤ n - 12 := by
  classical
  have hlink : Link7Prop := link7_from_imported
  have hdeg11 : ∀ v : Fin n, G.degree v ≤ 11 := by
    intro v
    have hv := hdeg v
    rw [← SimpleGraph.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree] at hv
    exact hv
  by_cases hcol : ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)
  · obtain ⟨c, hc⟩ := hcol
    simpa [hHeq] using bound_of_good_coloring G c hc
  by_cases hfree12 : ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ 12 ≤ U.card
  · obtain ⟨U, hUfree, hU12⟩ := hfree12
    exact transversal_le_of_free G U hU12 hUfree
  have hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11 := by
    intro U hUfree
    by_contra! hgt
    exact hfree12 ⟨U, hUfree, hgt⟩
  obtain ⟨C, hCG, ⟨u0, v0, huv0⟩, hCtri, hCtwo, hCdens, hCdeg, hCbad, hCdel⟩ := core_with_two_triangles hlink G hG hcol
  let Vc := univ.filter (fun v : Fin n => 0 < C.degree v)
  have hVcne : Vc.Nonempty := ⟨u0, mem_filter.mpr ⟨mem_univ _, (C.degree_pos_iff_exists_adj u0).mpr ⟨v0, huv0⟩⟩⟩
  let loneDeg (u : Fin n) := (univ.filter fun w => G.Adj u w ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z w).card
  let A (v : Fin n) := (insert v (C.neighborFinset v))ᶜ.filter (fun x =>
    G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
    ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
  let Uval (c l : ℕ) : ℕ :=
    if c = 8 then (if l = 3 then 16 else 19)
    else if c = 9 then (if l = 2 then 10 else 11)
    else if c = 10 then 4 else 0
  have hcl_le_g : ∀ v : Fin n, C.degree v + loneDeg v ≤ G.degree v := by
    intro v
    have hdis : Disjoint (C.neighborFinset v)
        (univ.filter fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w) := by
      refine disjoint_left.mpr fun w hwC hwL => ?_
      obtain ⟨z, hzv, hzw⟩ := hCtri v w ((C.mem_neighborFinset v w).mp hwC)
      exact (mem_filter.mp hwL).2.2 ⟨z, hCG hzv, hCG hzw⟩
    have hsub : C.neighborFinset v ∪
        (univ.filter fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w) ⊆ G.neighborFinset v := by
      intro w hw
      apply (G.mem_neighborFinset v w).mpr
      rcases mem_union.mp hw with h1 | h2
      · exact hCG ((C.mem_neighborFinset v w).mp h1)
      · exact (mem_filter.mp h2).2.1
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdis, C.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hle
    exact hle
  -- Prove per-vertex tightened safe-outsider bound 2 * |A v| <= e(S, A v) + Uval (C.degree v) (loneDeg v)
  have hUbound : ∀ v ∈ Vc,
      2 * (A v).card ≤ (∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card) +
        Uval (C.degree v) (loneDeg v) := by
    intro v hvVc
    have hvpos : 0 < C.degree v := (mem_filter.mp hvVc).2
    have hcv8 : 8 ≤ C.degree v := hCdeg v hvpos
    have hcv11 : C.degree v ≤ 11 := (C.degree_le_of_le (v := v) hCG).trans (hdeg11 v)
    let S := C.neighborFinset v
    let L := univ.filter fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w
    have hSv : ∀ u ∈ S, G.Adj v u := fun u hu => hCG ((C.mem_neighborFinset v u).mp hu)
    have hdis : Disjoint S (A v) := disjoint_left.mpr fun u hu hAv =>
      (mem_compl.mp (mem_filter.mp hAv).1) (mem_insert_of_mem hu)
    have hsafe : ∀ x ∈ A v, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
        ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a := fun x hx => (mem_filter.mp hx).2
    have hdisSL : Disjoint S L := disjoint_left.mpr fun w hwC hwL => by
      obtain ⟨z, hzv, hzw⟩ := hCtri v w ((C.mem_neighborFinset v w).mp hwC)
      exact (mem_filter.mp hwL).2.2 ⟨z, hCG hzv, hCG hzw⟩
    have hLA : L ⊆ A v := by
      intro w hw
      have hlw := (mem_filter.mp hw).2
      have hnw : ∀ u ∈ S, ¬ G.Adj w u := fun u hu hwu =>
        hlw.2 ⟨u, (hSv u hu).symm, hwu.symm⟩
      refine mem_filter.mpr ⟨mem_compl.mpr ?_, fun a ha _ _ _ _ => (hnw a ha.1 ha.2).elim,
        fun a ha hwa => (hnw a ha hwa).elim⟩
      intro hmem
      rcases mem_insert.mp hmem with rfl | hS
      · exact G.irrefl hlw.1
      · exact (disjoint_left.mp hdisSL hS) hw
    have hpartCap : ∀ u ∈ S, ((A v).filter (G.Adj u)).card ≤ 9 := by
      intro u hu
      have huvC : C.Adj v u := (C.mem_neighborFinset v u).mp hu
      obtain ⟨w, hwu, hwv⟩ := hCtri u v huvC.symm
      have hwS : w ∈ S := (C.mem_neighborFinset v w).mpr hwv.symm
      have hvw : v ≠ w := hwv.ne.symm
      have hvA : v ∉ (A v).filter (G.Adj u) := fun h =>
        (mem_compl.mp (mem_filter.mp (mem_filter.mp h).1).1) (mem_insert_self v S)
      have hwA : w ∉ (A v).filter (G.Adj u) := fun h =>
        (mem_compl.mp (mem_filter.mp (mem_filter.mp h).1).1) (mem_insert_of_mem hwS)
      have hsub : insert v (insert w ((A v).filter (G.Adj u))) ⊆ G.neighborFinset u := by
        intro x hx
        apply (G.mem_neighborFinset u x).mpr
        rcases mem_insert.mp hx with rfl | hx
        · exact hCG huvC.symm
        · rcases mem_insert.mp hx with rfl | hx
          · exact hCG hwu.symm
          · exact (mem_filter.mp hx).2
      have hle := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hvw, hvA]), card_insert_of_notMem hwA,
        G.card_neighborFinset_eq_degree] at hle
      have := hdeg11 u
      omega
    have hpc := partition_compatible_U34 G hG v S (A v) hSv hdis hsafe hpartCap
    have hScard : S.card = C.degree v := C.card_neighborFinset_eq_degree v
    have hcases : C.degree v = 8 ∨ C.degree v = 9 ∨ C.degree v = 10 ∨ C.degree v = 11 := by omega
    rcases hcases with h8 | h9 | h10 | h11
    · by_cases hl3 : loneDeg v = 3
      · simp only [Uval, h8, hl3, ↓reduceIte]
        exact (U_eight_three_props G hG hno12 v S L (A v) hSv (fun w hw => (mem_filter.mp hw).2)
          hdisSL (by omega) hl3 hLA hdis hsafe).2.1
      · simp only [Uval, h8, hl3, ↓reduceIte]
        by_contra! hgt
        obtain ⟨U, hUfree, hUcard⟩ := hpc.2 hgt
        have := hno12 U hUfree; omega
    · by_cases hl2 : loneDeg v = 2
      · simp only [Uval, h9, show (9 : ℕ) ≠ 8 by omega, hl2, ↓reduceIte]
        have hle5 := U_nine_two_le_ten G hG hno12 v S L (A v) hSv (fun w hw => (mem_filter.mp hw).2)
          hdisSL (by omega) hl2 hLA hdis hsafe
        omega
      · simp only [Uval, h9, show (9 : ℕ) ≠ 8 by omega, hl2, ↓reduceIte]
        by_contra! hgt
        obtain ⟨U, hUfree, hUcard⟩ := hpc.1 hgt
        have := hno12 U hUfree; omega
    · simp only [Uval, h10, show (10 : ℕ) ≠ 8 by omega, show (10 : ℕ) ≠ 9 by omega, ↓reduceIte]
      by_contra! hgt
      obtain ⟨U, hUfree, hUcard⟩ := extend_two_of_gt_four G hG v S (A v) hSv hdis hsafe hgt
      have := hno12 U hUfree; omega
    · simp only [Uval, h11, show (11 : ℕ) ≠ 8 by omega, show (11 : ℕ) ≠ 9 by omega,
        show (11 : ℕ) ≠ 10 by omega, ↓reduceIte]
      by_contra! hgt
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (A v).card)
      have hIi : G.IsIndepSet (({x} : Finset (Fin n)) : Set (Fin n)) := by
        rw [← SimpleGraph.isClique_compl, coe_singleton]
        exact SimpleGraph.isClique_singleton x
      have hUfree := compatible_union_free G hG v S {x} hSv (free_of_indep hIi)
        (fun y hy => by rw [mem_singleton.mp hy]; exact hsafe x hx)
        (fun y hy z hz hyz => (hIi hy hz hyz.ne hyz).elim)
      have hle := hno12 (S ∪ {x}) hUfree
      rw [card_union_of_disjoint (hdis.mono_right (singleton_subset_iff.mpr hx)), card_singleton, hScard, h11] at hle
      omega
  have havg := core_averaged_outsider_with_slack G C hCG hCdens Vc rfl loneDeg (fun _ => rfl) A (fun _ => rfl)
  have hsumU : (∑ v ∈ Vc, 2 * (A v).card) ≤
      ∑ v ∈ Vc, ((∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card) + Uval (C.degree v) (loneDeg v)) :=
    sum_le_sum hUbound
  have hexv : ∃ v ∈ Vc, 2 * n + 2 * C.degree v ≤
      Uval (C.degree v) (loneDeg v) + 2 + C.degree v * (G.degree v + loneDeg v) := by
    by_contra! hgtall
    have hstrict := Finset.sum_lt_sum_of_nonempty hVcne hgtall
    simp only [sum_add_distrib] at havg hsumU hstrict
    omega
  obtain ⟨v, hv, hvin⟩ := hexv
  have hcv8 : 8 ≤ C.degree v := hCdeg v (mem_filter.mp hv).2
  have hgv11 : G.degree v ≤ 11 := hdeg11 v
  have hcl := hcl_le_g v
  have hvcond : G.degree v = 11 := by
    have hcases : C.degree v = 8 ∨ C.degree v = 9 ∨ C.degree v = 10 ∨ C.degree v = 11 := by omega
    rcases hcases with h8 | h9 | h10 | h11
    · simp only [Uval, h8, ↓reduceIte] at hvin; split_ifs at hvin <;> omega
    · simp only [Uval, h9, show (9 : ℕ) ≠ 8 by omega, ↓reduceIte] at hvin; split_ifs at hvin <;> omega
    · simp only [Uval, h10, show (10 : ℕ) ≠ 8 by omega, show (10 : ℕ) ≠ 9 by omega, ↓reduceIte] at hvin; omega
    · simp only [Uval, h11, show (11 : ℕ) ≠ 8 by omega, show (11 : ℕ) ≠ 9 by omega,
        show (11 : ℕ) ≠ 10 by omega, ↓reduceIte] at hvin; omega
  let B := univ.filter fun u : Fin n => 0 < C.degree u ∧ G.degree u = 11
  have hB : B.Nonempty := ⟨v, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2, hvcond⟩⟩
  have heq (a : Fin n) : (C.neighborFinset a).filter (· ∉ B) =
      (C.neighborFinset a).filter (fun u => G.degree u < 11) := by
    ext u
    simp only [mem_filter, B, mem_univ, true_and]
    constructor
    · rintro ⟨hu, hnB⟩
      have hpos := (C.degree_pos_iff_exists_adj u).mpr ⟨a, ((C.mem_neighborFinset a u).mp hu).symm⟩
      exact ⟨hu, Nat.lt_of_le_of_ne (hdeg11 u) fun h => hnB ⟨hpos,h⟩⟩
    · rintro ⟨hu,hlt⟩
      exact ⟨hu, fun h => (Nat.ne_of_lt hlt) h.2⟩
  have hprof (a : Fin n) (ha : a ∈ B) := FullNeighborhood.weak_core_profile hn G C hG hCG hno12
    hdeg11 hCdeg hCtwo a (mem_filter.mp ha).2.2 (mem_filter.mp ha).2.1
  exfalso
  apply Clique151Rank.weighted_core_contradiction C B hCbad hCdel hB
  · exact fun a ha => (hprof a ha).1
  · intro a ha
    rw [heq]
    have ht := (hprof a ha).2.1
    rw [link_eq_twice_tri C a] at ht
    omega
  · exact hCtwo

theorem case_ge53_unbounded {n : ℕ} (hn : 53 ≤ n) (hH : Erdos151.H n = 12)
    (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) : G.cliqueTransversalNumber ≤ n - 12 := by
  classical
  by_cases hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 11
  · exact case_ge53 hn hH G hG hdeg
  push_neg at hdeg
  obtain ⟨v,hv⟩ := hdeg
  exact transversal_le_of_free G (univ.filter (G.Adj v)) hv
    (free_of_neighbor_subset (fun u hu => (mem_filter.mp hu).2))

end FullNeighborhood.Case53Support

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R2.H1 := by
  intro n h52 h58 hH _ G hG _ _ _ _
  by_cases h53 : 53 ≤ n
  · simpa [hH] using FullNeighborhood.Case53Support.case_ge53_unbounded h53 hH G hG
  · have hle : n ≤ 52 := by omega
    have h11 := Ramsey151Witness.H_le_eleven n hle
    omega
