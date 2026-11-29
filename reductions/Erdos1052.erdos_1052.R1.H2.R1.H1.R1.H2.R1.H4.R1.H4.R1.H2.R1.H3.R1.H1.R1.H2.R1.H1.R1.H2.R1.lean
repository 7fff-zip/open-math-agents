import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Reduction of the 8191 branch of Erdos 1052 into four sharper subcases:
    1. Eliminate five of the eight candidate second primes (19531, 32887, 37657, 131071, 156217).
    2. Classify all ordinary primes below 1000000, upgrading 32 | e to 1024 | e (forbidding k in {11,12,14,16})
       and excluding 10 additional odd prime divisors of a.
    3. Force deep next primes in all surviving branches (37657 under 8221; 19531 and 32887 under 16447;
       32887 or 37657 under 16381+16447; 19531, 32887, 131071, and 228223 or 263167 under 16381 without 16447).
    4. Upgrade the BinaryLayers exponential lower bound from 5155 to 40180 (H1-H3) and 102585 (H4). -/

open private OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
open private OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers.split_sources OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers.cost_factors OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers.all_blocks OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers.mobius_count OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers.normalized_cyclotomic OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers.product_tail from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.PrimePaths (support_cover finite_forest)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (balance_q)

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem universal_cover {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P, p.Prime ∧ p≠2)
    (E:(2^a+1)*(1+257^e)*∏p∈P,(p+1)=2^(a+1)*257^e*∏p∈P,p)
    (core : ({3,5,7,19,31,223,991,1783,4111,8191} : Finset ℕ) ⊆ P) (gap : ∀p∈P, p∉({3,5,7,19,31,223,991,1783,4111,8191} : Finset ℕ) → 8221≤p) :
    ∀p∈P, p<1000000 → p∈({3,5,7,19,31,223,991,1783,4111,8191,8221,16381,16447,19531,32887,37657,131071,156217,228223,262111,263071,263167,312397,524221,524287,528391,622477} : Finset ℕ) := by
  let T : Finset ℕ := ({3,5,7,19,31,223,991,1783,4111,8191} : Finset ℕ)
  let C : Finset ℕ := ({3,5,7,19,31,223,991,1783,4111,8191,8221,16381,16447,19531,32887,37657,131071,156217,228223,262111,263071,263167,312397,524221,524287,528391,622477} : Finset ℕ)
  let R : Finset ℕ := ({2,19,257,991,1783,4111,8191,8221,16381,16447,19531,32887,37657,131071,156217,228223,262111,263071,263167,312397,524221,524287,528391,622477} : Finset ℕ)
  let bs := fun i : ℕ => if i=0 then ([]:List ℕ) else if i=1 then ([1,256,2432,14264,23104,32896,65536,65774,131071,135508,156248,219488,312512,526304,622592,624853]:List ℕ) else if i=2 then ([2,19,257,512,4864,28528,37657,46208,65792,131072,131548,262142,271016,312496,438976,625024]:List ℕ) else if i=3 then ([3964,16442,32762,37658,65776,131056,156199,311239,357751,509374,624872]:List ℕ) else if i=4 then ([4,38,361,514,1024,4883,9728,57056,66049,75314,92416,131584,156217,262144,263096,524284,542032,624992,715483,877952]:List ℕ) else if i=5 then ([991,16444,32764,156218,253696,262111,311258,312397,622477]:List ℕ) else if i=6 then ([7928,32884,65524,75316,131552,262112,312398,622478,715502]:List ℕ) else if i=7 then ([31712,131536,262096,263167,301264,524287,526208]:List ℕ) else if i=8 then ([8,76,722,1028,2048,6859,9766,16447,19456,92777,114112,132098,150628,184832,263168,312434,524288,526192,982081]:List ℕ) else if i=9 then ([128,1216,7132,11552,16448,32768,32887,67754,78124,109744,156256,263152,311296,524221,526142,643663,742178,912892,916462]:List ℕ) else if i=10 then ([1982,8221,16381,18829,32888,65528,254687,312436,507392,524222,622516,624794]:List ℕ) else if i=11 then ([8222,16382,78109,126848,155629,526144]:List ℕ) else if i=12 then ([15856,65768,131048,150632,263104,524224,624796]:List ℕ) else if i=13 then ([64,608,3566,5776,8224,16384,33877,39062,54872,78128,131576,155648,263071,371089,456446,458231,521284,742216,912896]:List ℕ) else if i=14 then ([4111,8191,63424,263072,524192,526334,528391,602528]:List ℕ) else if i=15 then ([32,304,1783,2888,4112,8192,19531,27436,39064,65788,77824,228223,260642,371108,456448,528392,602512,624986,739328]:List ℕ) else if i=16 then ([16,152,1444,2056,4096,13718,19532,32894,38912,130321,185554,228224,264196,301256,312493,369664,526336,624868]:List ℕ) else []
  let D : Set ℕ := fun v => ∃i:ℕ, i<17 ∧ v∈bs i
  let W : Finset ℕ := ({2,3,5,7,11,13,17,19,29,31,41,47,67,71,107,167,181,317,461} : Finset ℕ)
  let V : Finset ℕ := ({19,991} : Finset ℕ)
  let Z : Finset ℕ := (∅ : Finset ℕ)
  have tc : T⊆C := by dsimp only [T,C]; decide +kernel
  have edge0 : ∀r∈R, ∀v∈bs 0, v*r≤1000000 → v*r∈bs ((0*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class0 : ∀v∈bs 0, let p:=v-1; p∈C ∨ p<8221 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge1 : ∀r∈R, ∀v∈bs 1, v*r≤1000000 → v*r∈bs ((1*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class1 : ∀v∈bs 1, let p:=v-1; p∈C ∨ p<8221 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge2 : ∀r∈R, ∀v∈bs 2, v*r≤1000000 → v*r∈bs ((2*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class2 : ∀v∈bs 2, let p:=v-1; p∈C ∨ p<8221 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge3 : ∀r∈R, ∀v∈bs 3, v*r≤1000000 → v*r∈bs ((3*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class3 : ∀v∈bs 3, let p:=v-1; p∈C ∨ p<8221 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge4 : ∀r∈R, ∀v∈bs 4, v*r≤1000000 → v*r∈bs ((4*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class4 : ∀v∈bs 4, let p:=v-1; p∈C ∨ p<8221 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge5 : ∀r∈R, ∀v∈bs 5, v*r≤1000000 → v*r∈bs ((5*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class5 : ∀v∈bs 5, let p:=v-1; p∈C ∨ p<8221 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge6 : ∀r∈R, ∀v∈bs 6, v*r≤1000000 → v*r∈bs ((6*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class6 : ∀v∈bs 6, let p:=v-1; p∈C ∨ p<8221 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge7 : ∀r∈R, ∀v∈bs 7, v*r≤1000000 → v*r∈bs ((7*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class7 : ∀v∈bs 7, let p:=v-1; p∈C ∨ p<8221 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge8 : ∀r∈R, ∀v∈bs 8, v*r≤1000000 → v*r∈bs ((8*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class8 : ∀v∈bs 8, let p:=v-1; p∈C ∨ p<8221 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge9 : ∀r∈R, ∀v∈bs 9, v*r≤1000000 → v*r∈bs ((9*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class9 : ∀v∈bs 9, let p:=v-1; p∈C ∨ p<8221 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge10 : ∀r∈R, ∀v∈bs 10, v*r≤1000000 → v*r∈bs ((10*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class10 : ∀v∈bs 10, let p:=v-1; p∈C ∨ p<8221 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge11 : ∀r∈R, ∀v∈bs 11, v*r≤1000000 → v*r∈bs ((11*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class11 : ∀v∈bs 11, let p:=v-1; p∈C ∨ p<8221 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge12 : ∀r∈R, ∀v∈bs 12, v*r≤1000000 → v*r∈bs ((12*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class12 : ∀v∈bs 12, let p:=v-1; p∈C ∨ p<8221 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge13 : ∀r∈R, ∀v∈bs 13, v*r≤1000000 → v*r∈bs ((13*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class13 : ∀v∈bs 13, let p:=v-1; p∈C ∨ p<8221 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge14 : ∀r∈R, ∀v∈bs 14, v*r≤1000000 → v*r∈bs ((14*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class14 : ∀v∈bs 14, let p:=v-1; p∈C ∨ p<8221 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge15 : ∀r∈R, ∀v∈bs 15, v*r≤1000000 → v*r∈bs ((15*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class15 : ∀v∈bs 15, let p:=v-1; p∈C ∨ p<8221 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge16 : ∀r∈R, ∀v∈bs 16, v*r≤1000000 → v*r∈bs ((16*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class16 : ∀v∈bs 16, let p:=v-1; p∈C ∨ p<8221 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have cc : ∀v∈D, ∀r∈R, v*r≤1000000 → v*r∈D := by
    rintro v ⟨i,hi,hv⟩ r hr hle
    refine ⟨(i*r)%17,by omega,?_⟩
    interval_cases i <;> first | exact edge0 r hr v hv hle | exact edge1 r hr v hv hle | exact edge2 r hr v hv hle | exact edge3 r hr v hv hle | exact edge4 r hr v hv hle | exact edge5 r hr v hv hle | exact edge6 r hr v hv hle | exact edge7 r hr v hv hle | exact edge8 r hr v hv hle | exact edge9 r hr v hv hle | exact edge10 r hr v hv hle | exact edge11 r hr v hv hle | exact edge12 r hr v hv hle | exact edge13 r hr v hv hle | exact edge14 r hr v hv hle | exact edge15 r hr v hv hle | exact edge16 r hr v hv hle
  have classified : ∀v∈D, let p:=v-1; p∈C ∨ p<8221 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by
    rintro v ⟨i,hi,hv⟩
    interval_cases i <;> first | exact class0 v hv | exact class1 v hv | exact class2 v hv | exact class3 v hv | exact class4 v hv | exact class5 v hv | exact class6 v hv | exact class7 v hv | exact class8 v hv | exact class9 v hv | exact class10 v hv | exact class11 v hv | exact class12 v hv | exact class13 v hv | exact class14 v hv | exact class15 v hv | exact class16 v hv
  have cov := support_cover (M:=1000000) hP E T C R D Z W V core tc (by simp [Z]) gap
    (by dsimp only [R]; decide +kernel) (by dsimp only [R]; decide +kernel)
    (by dsimp only [C,R,T]; decide +kernel) (by exact ⟨1,by decide,by dsimp only [bs]; decide +kernel⟩)
    cc (by dsimp only [V]; decide +kernel)
    classified
  exact cov

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem no_ge_19531 {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P, p.Prime ∧ p≠2) (hzP : 257∉P)
    (ha : 24≤a) (he : 4≤e) (E:(2^a+1)*(1+257^e)*∏p∈P,(p+1)=2^(a+1)*257^e*∏p∈P,p)
    (core : ({3,5,7,19,31,223,991,1783,4111,8191} : Finset ℕ) ⊆ P) (gap : ∀p∈P, p∉({3,5,7,19,31,223,991,1783,4111,8191} : Finset ℕ) → 19531≤p)
    : False := by
  let T : Finset ℕ := ({3,5,7,19,31,223,991,1783,4111,8191} : Finset ℕ)
  let C : Finset ℕ := ({3,5,7,19,31,223,991,1783,4111,8191,19531,32887,37657,131071,156217,228223,262111,263167} : Finset ℕ)
  let R : Finset ℕ := ({2,19,257,991,1783,4111,8191,19531,32887,37657,131071,156217,228223,262111,263167} : Finset ℕ)
  let bs := fun i : ℕ => if i=0 then ([]:List ℕ) else if i=1 then ([1,256,2432,14264,23104,32896,65536,65774,131071,135508,156248,219488]:List ℕ) else if i=2 then ([2,19,257,512,4864,28528,37657,46208,65792,131072,131548,262142,271016]:List ℕ) else if i=3 then ([3964,37658,65776,131056]:List ℕ) else if i=4 then ([4,38,361,514,1024,4883,9728,57056,66049,75314,92416,131584,156217,262144,263096]:List ℕ) else if i=5 then ([991,16444,32764,156218,253696,262111]:List ℕ) else if i=6 then ([7928,75316,131552,262112]:List ℕ) else if i=7 then ([31712,263167]:List ℕ) else if i=8 then ([8,76,722,1028,2048,6859,9766,19456,92777,114112,132098,150628,184832,263168]:List ℕ) else if i=9 then ([128,1216,7132,11552,16448,32768,32887,67754,78124,109744,156256]:List ℕ) else if i=10 then ([1982,18829,32888,65528,254687]:List ℕ) else if i=11 then ([8222,16382,78109,126848,155629]:List ℕ) else if i=12 then ([15856,150632,263104]:List ℕ) else if i=13 then ([64,608,3566,5776,8224,16384,33877,39062,54872,78128,155648]:List ℕ) else if i=14 then ([4111,8191,63424]:List ℕ) else if i=15 then ([32,304,1783,2888,4112,8192,19531,27436,39064,77824,228223,260642]:List ℕ) else if i=16 then ([16,152,1444,2056,4096,13718,19532,38912,130321,185554,228224,264196]:List ℕ) else []
  let D : Set ℕ := fun v => ∃i:ℕ, i<17 ∧ v∈bs i
  let W : Finset ℕ := ({2,3,5,7,11,13,17,19,167,317} : Finset ℕ)
  let V : Finset ℕ := ({19} : Finset ℕ)
  let Z : Finset ℕ := (∅ : Finset ℕ)
  let β := fun p : ℕ => if p=3 then (9868832896/5859280469:ℚ) else
    if p=5 then (7401624672/5859280469:ℚ) else
    if p=7 then (131072/114111:ℚ) else
    if p=19 then (6168020560/5859280469:ℚ) else
    if p=31 then (307201024/297299009:ℚ) else
    if p=223 then (114688/114111:ℚ) else
    if p=991 then (297600992/297299009:ℚ) else
    if p=1783 then (114176/114111:ℚ) else
    if p=4111 then (9868832896/9866067113:ℚ) else
    if p=8191 then (131072/131055:ℚ) else
    if p=19531 then (5859619532/5859280469:ℚ) else
    if p=32887 then (9866432888/9866067113:ℚ) else
    if p=37657 then (1000033223/1000000000:ℚ) else
    if p=131071 then (1000014297/1000000000:ℚ) else
    if p=156217 then (78109/78108:ℚ) else
    if p=228223 then (114112/114111:ℚ) else
    if p=262111 then (131056/131055:ℚ) else
    if p=263167 then (131584/131583:ℚ) else
    if p<300000 then 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  have tc : T⊆C := by dsimp only [T,C]; decide +kernel
  have edge0 : ∀r∈R, ∀v∈bs 0, v*r≤300000 → v*r∈bs ((0*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class0 : ∀v∈bs 0, let p:=v-1; p∈C ∨ p<19531 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge1 : ∀r∈R, ∀v∈bs 1, v*r≤300000 → v*r∈bs ((1*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class1 : ∀v∈bs 1, let p:=v-1; p∈C ∨ p<19531 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge2 : ∀r∈R, ∀v∈bs 2, v*r≤300000 → v*r∈bs ((2*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class2 : ∀v∈bs 2, let p:=v-1; p∈C ∨ p<19531 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge3 : ∀r∈R, ∀v∈bs 3, v*r≤300000 → v*r∈bs ((3*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class3 : ∀v∈bs 3, let p:=v-1; p∈C ∨ p<19531 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge4 : ∀r∈R, ∀v∈bs 4, v*r≤300000 → v*r∈bs ((4*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class4 : ∀v∈bs 4, let p:=v-1; p∈C ∨ p<19531 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge5 : ∀r∈R, ∀v∈bs 5, v*r≤300000 → v*r∈bs ((5*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class5 : ∀v∈bs 5, let p:=v-1; p∈C ∨ p<19531 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge6 : ∀r∈R, ∀v∈bs 6, v*r≤300000 → v*r∈bs ((6*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class6 : ∀v∈bs 6, let p:=v-1; p∈C ∨ p<19531 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge7 : ∀r∈R, ∀v∈bs 7, v*r≤300000 → v*r∈bs ((7*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class7 : ∀v∈bs 7, let p:=v-1; p∈C ∨ p<19531 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge8 : ∀r∈R, ∀v∈bs 8, v*r≤300000 → v*r∈bs ((8*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class8 : ∀v∈bs 8, let p:=v-1; p∈C ∨ p<19531 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge9 : ∀r∈R, ∀v∈bs 9, v*r≤300000 → v*r∈bs ((9*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class9 : ∀v∈bs 9, let p:=v-1; p∈C ∨ p<19531 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge10 : ∀r∈R, ∀v∈bs 10, v*r≤300000 → v*r∈bs ((10*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class10 : ∀v∈bs 10, let p:=v-1; p∈C ∨ p<19531 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge11 : ∀r∈R, ∀v∈bs 11, v*r≤300000 → v*r∈bs ((11*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class11 : ∀v∈bs 11, let p:=v-1; p∈C ∨ p<19531 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge12 : ∀r∈R, ∀v∈bs 12, v*r≤300000 → v*r∈bs ((12*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class12 : ∀v∈bs 12, let p:=v-1; p∈C ∨ p<19531 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge13 : ∀r∈R, ∀v∈bs 13, v*r≤300000 → v*r∈bs ((13*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class13 : ∀v∈bs 13, let p:=v-1; p∈C ∨ p<19531 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge14 : ∀r∈R, ∀v∈bs 14, v*r≤300000 → v*r∈bs ((14*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class14 : ∀v∈bs 14, let p:=v-1; p∈C ∨ p<19531 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge15 : ∀r∈R, ∀v∈bs 15, v*r≤300000 → v*r∈bs ((15*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class15 : ∀v∈bs 15, let p:=v-1; p∈C ∨ p<19531 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge16 : ∀r∈R, ∀v∈bs 16, v*r≤300000 → v*r∈bs ((16*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class16 : ∀v∈bs 16, let p:=v-1; p∈C ∨ p<19531 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have cc : ∀v∈D, ∀r∈R, v*r≤300000 → v*r∈D := by
    rintro v ⟨i,hi,hv⟩ r hr hle
    refine ⟨(i*r)%17,by omega,?_⟩
    interval_cases i <;> first | exact edge0 r hr v hv hle | exact edge1 r hr v hv hle | exact edge2 r hr v hv hle | exact edge3 r hr v hv hle | exact edge4 r hr v hv hle | exact edge5 r hr v hv hle | exact edge6 r hr v hv hle | exact edge7 r hr v hv hle | exact edge8 r hr v hv hle | exact edge9 r hr v hv hle | exact edge10 r hr v hv hle | exact edge11 r hr v hv hle | exact edge12 r hr v hv hle | exact edge13 r hr v hv hle | exact edge14 r hr v hv hle | exact edge15 r hr v hv hle | exact edge16 r hr v hv hle
  have classified : ∀v∈D, let p:=v-1; p∈C ∨ p<19531 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by
    rintro v ⟨i,hi,hv⟩
    interval_cases i <;> first | exact class0 v hv | exact class1 v hv | exact class2 v hv | exact class3 v hv | exact class4 v hv | exact class5 v hv | exact class6 v hv | exact class7 v hv | exact class8 v hv | exact class9 v hv | exact class10 v hv | exact class11 v hv | exact class12 v hv | exact class13 v hv | exact class14 v hv | exact class15 v hv | exact class16 v hv
  have cov := support_cover (M:=300000) hP E T C R D Z W V core tc (by simp [Z]) gap
    (by dsimp only [R]; decide +kernel) (by dsimp only [R]; decide +kernel)
    (by dsimp only [C,R,T]; decide +kernel) (by exact ⟨1,by decide,by dsimp only [bs]; decide +kernel⟩)
    cc (by dsimp only [V]; decide +kernel)
    classified
  apply finite_forest (M:=300000) hP hzP ha he (by decide) E T C tc core β cov
  · dsimp only [C,β]; decide +kernel
  · intro p h low
    have gt (x : ℕ) (h : x<300000) : ¬p=x := by omega
    dsimp only [β]
    simp only [if_neg (gt 3 (by decide)),if_neg (gt 5 (by decide)),if_neg (gt 7 (by decide)),if_neg (gt 19 (by decide)),if_neg (gt 31 (by decide)),if_neg (gt 223 (by decide)),if_neg (gt 991 (by decide)),if_neg (gt 1783 (by decide)),if_neg (gt 4111 (by decide)),if_neg (gt 8191 (by decide)),if_neg (gt 19531 (by decide)),if_neg (gt 32887 (by decide)),if_neg (gt 37657 (by decide)),if_neg (gt 131071 (by decide)),if_neg (gt 156217 (by decide)),if_neg (gt 228223 (by decide)),if_neg (gt 262111 (by decide)),if_neg (gt 263167 (by decide)),if_neg (Nat.not_lt.mpr low)]
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [β]; decide +kernel
  · dsimp only [β]; decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem force_37657_of_8221 {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P, p.Prime ∧ p≠2) (hzP : 257∉P)
    (ha : 24≤a) (he : 4≤e) (E:(2^a+1)*(1+257^e)*∏p∈P,(p+1)=2^(a+1)*257^e*∏p∈P,p)
    (core : ({3,5,7,19,31,223,991,1783,4111,8191,8221} : Finset ℕ) ⊆ P) (gap : ∀p∈P, p∉({3,5,7,19,31,223,991,1783,4111,8191,8221} : Finset ℕ) → 25197≤p)
    (banned : ∀p∈({37657} : Finset ℕ), p∉P) : False := by
  let T : Finset ℕ := ({3,5,7,19,31,223,991,1783,4111,8191,8221} : Finset ℕ)
  let C : Finset ℕ := ({3,5,7,19,31,223,991,1783,4111,8191,8221,131071,228223,262111,263071,263167,312397,524221,524287,528391,1048447,1048573,1052287,2029567,2096893,2104567,2113567,2509861,4074991,4194271,4209151,4980127} : Finset ℕ)
  let R : Finset ℕ := ({2,19,257,991,1783,8191,8221,131071,228223,262111,263071,263167,312397,524221,524287,528391,1048447,1048573,1052287,2029567,2096893,2104567,2113567,2509861,4074991,4194271,4209151,4980127} : Finset ℕ)
  let bs := fun i : ℕ => if i=0 then ([]:List ℕ) else if i=1 then ([1,2048,3566,46208,65528,131584,263167,624796,1014784,1042568,1056782,1766953,2029567,2096888,2490349,2968864,4194304,4210174,4336237]:List ℕ) else if i=2 then ([2,991,4096,7132,92416,131056,263168,458231,524287,526334,1249592,2029568,2085136,2113564,2956951,3533906,4059134,4193776,4980698,5935543,5937728]:List ℕ) else if i=3 then ([256,5776,8191,16448,126848,130321,262111,371108,524288,912896,1048573,1056784,2862008]:List ℕ) else if i=4 then ([4,257,1982,8192,14264,184832,262112,526336,916462,982081,1048574,1052668,2499184,4059136,4170272,4227128,5913902]:List ℕ) else if i=5 then ([304,6859,19532,150632,524221,622592,1084064,1254931,2104574,2113567]:List ℕ) else if i=6 then ([512,11552,16382,32896,156199,253696,260642,524222,742216,1048576,1825792,2096893,2097146,2113568,3179089,4980127,5724016]:List ℕ) else if i=7 then ([76,4883,37658,155648,271016,2096894,2104576,3511808,4980128]:List ℕ) else if i=8 then ([8,514,3964,16384,28528,254687,369664,524224,643663,1052672,1832924,1964162,2097148,2105336,4998368]:List ℕ) else if i=9 then ([32,722,2056,15856,65536,114112,132098,357751,1018748,1478656,2096896,2509861,2574652,4210688]:List ℕ) else if i=10 then ([608,8221,13718,39064,301264,1048442,1245184,2168128,2509862,4209148,4227134]:List ℕ) else if i=11 then ([4864,65768,109744,155629,262142,312397,312512,456446,1052284,2410112,2476099,4225594,4980109]:List ℕ) else if i=12 then ([1024,1783,23104,32764,65792,312398,507392,521284,528391,1048444,1484432,2097152,2105087,3651584,4074991,4193786,4194292,4227136,4998349]:List ℕ) else if i=13 then ([128,2888,8224,63424,185554,262144,456448,528392,1431004,4074992,4209151,5914624]:List ℕ) else if i=14 then ([152,9766,75316,311296,542032,1052287,4193788,4194271,4209152,4839053]:List ℕ) else if i=15 then ([38,18829,77824,135508,1048447,1052288,1755904,2490064,4194272,4998352,5000192]:List ℕ) else if i=16 then ([16,361,1028,7928,32768,57056,66049,509374,739328,1048448,1287326,2105344,3665848,3928324,4194296,4210672]:List ℕ) else if i=17 then ([2432,32884,54872,131071,156256,228223,526142,1205056,2112797,3525526,4193768,4980736]:List ℕ) else if i=18 then ([64,1444,4112,31712,92777,131072,228224,264196,715502,2037496,2957312,4193792,5019722,5149304]:List ℕ) else if i=19 then ([19,38912,67754,526144,877952,1245032,2097136,2499176,2500096,3651568,4209134,5000173]:List ℕ) else if i=20 then ([1216,16442,27436,78128,263071,602528,1762763,2096884,2490368,4336256,5019724]:List ℕ) else if i=21 then ([19456,33877,263072,438976,622516,1048568,1249588,1250048,1825784,2104567,4209136,5935562]:List ℕ) else if i=22 then ([9728,131536,219488,311258,524284,624794,625024,912892,2104568,2967781,4820224,4952198]:List ℕ) else []
  let D : Set ℕ := fun v => ∃i:ℕ, i<23 ∧ v∈bs i
  let W : Finset ℕ := ({2,3,5,7,11,13,17,19,29,37,41,47,67,107,163,167,317,353,461,463,1747} : Finset ℕ)
  let V : Finset ℕ := ({19,991,1783} : Finset ℕ)
  let Z : Finset ℕ := ({37657} : Finset ℕ)
  let β := fun p : ℕ => if p=3 then (10526353/6250000:ℚ) else
    if p=5 then (31579059/25000000:ℚ) else
    if p=7 then (500282786/435546875:ℚ) else
    if p=19 then (10526353/10000000:ℚ) else
    if p=31 then (100100991/96875000:ℚ) else
    if p=223 then (1750989751/1742187500:ℚ) else
    if p=991 then (100100991/100000000:ℚ) else
    if p=1783 then (250141393/250000000:ℚ) else
    if p=4111 then (1000369533/1000000000:ℚ) else
    if p=8191 then (1000128143/1000000000:ℚ) else
    if p=8221 then (250031563/250000000:ℚ) else
    if p=131071 then (2097152/2097135:ℚ) else
    if p=228223 then (250001179/250000000:ℚ) else
    if p=262111 then (1000006057/1000000000:ℚ) else
    if p=263071 then (1000004611/1000000000:ℚ) else
    if p=263167 then (500002067/500000000:ℚ) else
    if p=312397 then (200000707/200000000:ℚ) else
    if p=524221 then (1000002241/1000000000:ℚ) else
    if p=524287 then (250000799/250000000:ℚ) else
    if p=528391 then (500001113/500000000:ℚ) else
    if p=1048447 then (200000353/200000000:ℚ) else
    if p=1048573 then (125000161/125000000:ℚ) else
    if p=1052287 then (250000321/250000000:ℚ) else
    if p=2029567 then (1000000827/1000000000:ℚ) else
    if p=2096893 then (1000000811/1000000000:ℚ) else
    if p=2104567 then (1000000809/1000000000:ℚ) else
    if p=2113567 then (1000000807/1000000000:ℚ) else
    if p=2509861 then (250000183/250000000:ℚ) else
    if p=4074991 then (2037496/2037495:ℚ) else
    if p=4194271 then (2097136/2097135:ℚ) else
    if p=4209151 then (2104576/2104575:ℚ) else
    if p=4980127 then (2490064/2490063:ℚ) else
    if p<6000000 then 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  have tc : T⊆C := by dsimp only [T,C]; decide +kernel
  have edge0 : ∀r∈R, ∀v∈bs 0, v*r≤6000000 → v*r∈bs ((0*r)%23) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class0 : ∀v∈bs 0, let p:=v-1; p∈C ∨ p<25197 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge1 : ∀r∈R, ∀v∈bs 1, v*r≤6000000 → v*r∈bs ((1*r)%23) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class1 : ∀v∈bs 1, let p:=v-1; p∈C ∨ p<25197 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge2 : ∀r∈R, ∀v∈bs 2, v*r≤6000000 → v*r∈bs ((2*r)%23) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class2 : ∀v∈bs 2, let p:=v-1; p∈C ∨ p<25197 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge3 : ∀r∈R, ∀v∈bs 3, v*r≤6000000 → v*r∈bs ((3*r)%23) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class3 : ∀v∈bs 3, let p:=v-1; p∈C ∨ p<25197 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge4 : ∀r∈R, ∀v∈bs 4, v*r≤6000000 → v*r∈bs ((4*r)%23) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class4 : ∀v∈bs 4, let p:=v-1; p∈C ∨ p<25197 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge5 : ∀r∈R, ∀v∈bs 5, v*r≤6000000 → v*r∈bs ((5*r)%23) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class5 : ∀v∈bs 5, let p:=v-1; p∈C ∨ p<25197 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge6 : ∀r∈R, ∀v∈bs 6, v*r≤6000000 → v*r∈bs ((6*r)%23) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class6 : ∀v∈bs 6, let p:=v-1; p∈C ∨ p<25197 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge7 : ∀r∈R, ∀v∈bs 7, v*r≤6000000 → v*r∈bs ((7*r)%23) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class7 : ∀v∈bs 7, let p:=v-1; p∈C ∨ p<25197 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge8 : ∀r∈R, ∀v∈bs 8, v*r≤6000000 → v*r∈bs ((8*r)%23) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class8 : ∀v∈bs 8, let p:=v-1; p∈C ∨ p<25197 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge9 : ∀r∈R, ∀v∈bs 9, v*r≤6000000 → v*r∈bs ((9*r)%23) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class9 : ∀v∈bs 9, let p:=v-1; p∈C ∨ p<25197 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge10 : ∀r∈R, ∀v∈bs 10, v*r≤6000000 → v*r∈bs ((10*r)%23) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class10 : ∀v∈bs 10, let p:=v-1; p∈C ∨ p<25197 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge11 : ∀r∈R, ∀v∈bs 11, v*r≤6000000 → v*r∈bs ((11*r)%23) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class11 : ∀v∈bs 11, let p:=v-1; p∈C ∨ p<25197 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge12 : ∀r∈R, ∀v∈bs 12, v*r≤6000000 → v*r∈bs ((12*r)%23) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class12 : ∀v∈bs 12, let p:=v-1; p∈C ∨ p<25197 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge13 : ∀r∈R, ∀v∈bs 13, v*r≤6000000 → v*r∈bs ((13*r)%23) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class13 : ∀v∈bs 13, let p:=v-1; p∈C ∨ p<25197 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge14 : ∀r∈R, ∀v∈bs 14, v*r≤6000000 → v*r∈bs ((14*r)%23) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class14 : ∀v∈bs 14, let p:=v-1; p∈C ∨ p<25197 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge15 : ∀r∈R, ∀v∈bs 15, v*r≤6000000 → v*r∈bs ((15*r)%23) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class15 : ∀v∈bs 15, let p:=v-1; p∈C ∨ p<25197 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge16 : ∀r∈R, ∀v∈bs 16, v*r≤6000000 → v*r∈bs ((16*r)%23) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class16 : ∀v∈bs 16, let p:=v-1; p∈C ∨ p<25197 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge17 : ∀r∈R, ∀v∈bs 17, v*r≤6000000 → v*r∈bs ((17*r)%23) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class17 : ∀v∈bs 17, let p:=v-1; p∈C ∨ p<25197 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge18 : ∀r∈R, ∀v∈bs 18, v*r≤6000000 → v*r∈bs ((18*r)%23) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class18 : ∀v∈bs 18, let p:=v-1; p∈C ∨ p<25197 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge19 : ∀r∈R, ∀v∈bs 19, v*r≤6000000 → v*r∈bs ((19*r)%23) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class19 : ∀v∈bs 19, let p:=v-1; p∈C ∨ p<25197 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge20 : ∀r∈R, ∀v∈bs 20, v*r≤6000000 → v*r∈bs ((20*r)%23) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class20 : ∀v∈bs 20, let p:=v-1; p∈C ∨ p<25197 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge21 : ∀r∈R, ∀v∈bs 21, v*r≤6000000 → v*r∈bs ((21*r)%23) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class21 : ∀v∈bs 21, let p:=v-1; p∈C ∨ p<25197 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge22 : ∀r∈R, ∀v∈bs 22, v*r≤6000000 → v*r∈bs ((22*r)%23) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class22 : ∀v∈bs 22, let p:=v-1; p∈C ∨ p<25197 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have cc : ∀v∈D, ∀r∈R, v*r≤6000000 → v*r∈D := by
    rintro v ⟨i,hi,hv⟩ r hr hle
    refine ⟨(i*r)%23,by omega,?_⟩
    interval_cases i <;> first | exact edge0 r hr v hv hle | exact edge1 r hr v hv hle | exact edge2 r hr v hv hle | exact edge3 r hr v hv hle | exact edge4 r hr v hv hle | exact edge5 r hr v hv hle | exact edge6 r hr v hv hle | exact edge7 r hr v hv hle | exact edge8 r hr v hv hle | exact edge9 r hr v hv hle | exact edge10 r hr v hv hle | exact edge11 r hr v hv hle | exact edge12 r hr v hv hle | exact edge13 r hr v hv hle | exact edge14 r hr v hv hle | exact edge15 r hr v hv hle | exact edge16 r hr v hv hle | exact edge17 r hr v hv hle | exact edge18 r hr v hv hle | exact edge19 r hr v hv hle | exact edge20 r hr v hv hle | exact edge21 r hr v hv hle | exact edge22 r hr v hv hle
  have classified : ∀v∈D, let p:=v-1; p∈C ∨ p<25197 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by
    rintro v ⟨i,hi,hv⟩
    interval_cases i <;> first | exact class0 v hv | exact class1 v hv | exact class2 v hv | exact class3 v hv | exact class4 v hv | exact class5 v hv | exact class6 v hv | exact class7 v hv | exact class8 v hv | exact class9 v hv | exact class10 v hv | exact class11 v hv | exact class12 v hv | exact class13 v hv | exact class14 v hv | exact class15 v hv | exact class16 v hv | exact class17 v hv | exact class18 v hv | exact class19 v hv | exact class20 v hv | exact class21 v hv | exact class22 v hv
  have cov := support_cover (M:=6000000) hP E T C R D Z W V core tc banned gap
    (by dsimp only [R]; decide +kernel) (by dsimp only [R]; decide +kernel)
    (by dsimp only [C,R,T]; decide +kernel) (by exact ⟨1,by decide,by dsimp only [bs]; decide +kernel⟩)
    cc (by dsimp only [V]; decide +kernel)
    classified
  apply finite_forest (M:=6000000) hP hzP ha he (by decide) E T C tc core β cov
  · dsimp only [C,β]; decide +kernel
  · intro p h low
    have gt (x : ℕ) (h : x<6000000) : ¬p=x := by omega
    dsimp only [β]
    simp only [if_neg (gt 3 (by decide)),if_neg (gt 5 (by decide)),if_neg (gt 7 (by decide)),if_neg (gt 19 (by decide)),if_neg (gt 31 (by decide)),if_neg (gt 223 (by decide)),if_neg (gt 991 (by decide)),if_neg (gt 1783 (by decide)),if_neg (gt 4111 (by decide)),if_neg (gt 8191 (by decide)),if_neg (gt 8221 (by decide)),if_neg (gt 131071 (by decide)),if_neg (gt 228223 (by decide)),if_neg (gt 262111 (by decide)),if_neg (gt 263071 (by decide)),if_neg (gt 263167 (by decide)),if_neg (gt 312397 (by decide)),if_neg (gt 524221 (by decide)),if_neg (gt 524287 (by decide)),if_neg (gt 528391 (by decide)),if_neg (gt 1048447 (by decide)),if_neg (gt 1048573 (by decide)),if_neg (gt 1052287 (by decide)),if_neg (gt 2029567 (by decide)),if_neg (gt 2096893 (by decide)),if_neg (gt 2104567 (by decide)),if_neg (gt 2113567 (by decide)),if_neg (gt 2509861 (by decide)),if_neg (gt 4074991 (by decide)),if_neg (gt 4194271 (by decide)),if_neg (gt 4209151 (by decide)),if_neg (gt 4980127 (by decide)),if_neg (Nat.not_lt.mpr low)]
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [β]; decide +kernel
  · dsimp only [β]; decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem force_19531_of_16447 {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P, p.Prime ∧ p≠2) (hzP : 257∉P)
    (ha : 24≤a) (he : 4≤e) (E:(2^a+1)*(1+257^e)*∏p∈P,(p+1)=2^(a+1)*257^e*∏p∈P,p)
    (core : ({3,5,7,19,31,223,991,1783,4111,8191,16447} : Finset ℕ) ⊆ P) (gap : ∀p∈P, p∉({3,5,7,19,31,223,991,1783,4111,8191,16447} : Finset ℕ) → 16448≤p)
    (banned : ∀p∈({19531} : Finset ℕ), p∉P) : False := by
  let T : Finset ℕ := ({3,5,7,19,31,223,991,1783,4111,8191,16447} : Finset ℕ)
  let C : Finset ℕ := ({3,5,7,19,31,223,991,1783,4111,8191,16447,32887,37657,131071,156217,228223,262111,263167,524221,524287,528391,1048447,1048573} : Finset ℕ)
  let R : Finset ℕ := ({2,19,257,991,1783,4111,8191,16447,32887,37657,131071,156217,228223,262111,263167,524221,524287,528391,1048447,1048573} : Finset ℕ)
  let bs := fun i : ℕ => if i=0 then ([]:List ℕ) else if i=1 then ([1,256,2432,14264,23104,32896,65536,65774,131071,135508,219488,312512,526304,622592,624853,1048442,1287326]:List ℕ) else if i=2 then ([2,19,257,512,4864,28528,37657,46208,65792,131072,131548,262142,271016,438976,625024,1052608,1245184,1249706]:List ℕ) else if i=3 then ([3964,37658,65776,131056,357751,509374,624872,1014784,1048444,1245032]:List ℕ) else if i=4 then ([4,38,361,514,1024,4883,9728,57056,66049,75314,92416,131584,156217,262144,263096,524284,542032,715483,877952,1250048]:List ℕ) else if i=5 then ([991,16444,32764,156218,253696,262111,311258,1484071]:List ℕ) else if i=6 then ([7928,75316,131552,262112,715502,1018748,1048447,1249744]:List ℕ) else if i=7 then ([31712,263167,301264,524287,526208,1048448]:List ℕ) else if i=8 then ([8,76,722,1028,2048,6859,9766,16447,19456,92777,114112,132098,150628,184832,263168,312434,524288,526192,982081,1048568,1084064,1254931,1430966]:List ℕ) else if i=9 then ([128,1216,7132,11552,16448,32768,32887,67754,109744,156256,263152,311296,524221,643663,912892,916462,1042568,1484432]:List ℕ) else if i=10 then ([1982,18829,32888,65528,254687,312436,507392,524222,622516]:List ℕ) else if i=11 then ([8222,16382,78109,126848,155629,1052668,1056527,1056782,1205056]:List ℕ) else if i=12 then ([15856,150632,263104,524224,1431004]:List ℕ) else if i=13 then ([64,608,3566,5776,8224,16384,33877,54872,78128,131576,155648,456446,458231,521284,742216,912896,1048573,1056784,1205024,1249972,1478656]:List ℕ) else if i=14 then ([4111,8191,63424,526334,528391,602528,1048574,1052416]:List ℕ) else if i=15 then ([32,304,1783,2888,4112,8192,27436,39064,65788,77824,228223,260642,371108,456448,528392,602512,624986,739328,1052672,1249736]:List ℕ) else if i=16 then ([16,152,1444,2056,4096,13718,19532,32894,38912,130321,185554,228224,264196,301256,312493,369664,526336,624868,1048576,1052384]:List ℕ) else []
  let D : Set ℕ := fun v => ∃i:ℕ, i<17 ∧ v∈bs i
  let W : Finset ℕ := ({2,3,5,7,11,13,17,19,29,37,59,67,107,163,167,317,353,461,769} : Finset ℕ)
  let V : Finset ℕ := ({19,991} : Finset ℕ)
  let Z : Finset ℕ := ({19531} : Finset ℕ)
  let β := fun p : ℕ => if p=3 then (1000027889/593750000:ℚ) else
    if p=5 then (3000083667/2375000000:ℚ) else
    if p=7 then (500283286/435546875:ℚ) else
    if p=19 then (1000027889/950000000:ℚ) else
    if p=31 then (1536001024/1486499009:ℚ) else
    if p=223 then (1750991501/1742187500:ℚ) else
    if p=991 then (1488000992/1486499009:ℚ) else
    if p=1783 then (250141643/250000000:ℚ) else
    if p=4111 then (1000274999/1000000000:ℚ) else
    if p=8191 then (125016143/125000000:ℚ) else
    if p=16447 then (200012427/200000000:ℚ) else
    if p=32887 then (1000031741/1000000000:ℚ) else
    if p=37657 then (1000027889/1000000000:ℚ) else
    if p=131071 then (1000008963/1000000000:ℚ) else
    if p=156217 then (200001547/200000000:ℚ) else
    if p=228223 then (250001429/250000000:ℚ) else
    if p=262111 then (1000007057/1000000000:ℚ) else
    if p=263167 then (500002567/500000000:ℚ) else
    if p=524221 then (1000003241/1000000000:ℚ) else
    if p=524287 then (262144/262143:ℚ) else
    if p=528391 then (500001613/500000000:ℚ) else
    if p=1048447 then (524224/524223:ℚ) else
    if p=1048573 then (524287/524286:ℚ) else
    if p<1500000 then 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  have tc : T⊆C := by dsimp only [T,C]; decide +kernel
  have edge0 : ∀r∈R, ∀v∈bs 0, v*r≤1500000 → v*r∈bs ((0*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class0 : ∀v∈bs 0, let p:=v-1; p∈C ∨ p<16448 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge1 : ∀r∈R, ∀v∈bs 1, v*r≤1500000 → v*r∈bs ((1*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class1 : ∀v∈bs 1, let p:=v-1; p∈C ∨ p<16448 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge2 : ∀r∈R, ∀v∈bs 2, v*r≤1500000 → v*r∈bs ((2*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class2 : ∀v∈bs 2, let p:=v-1; p∈C ∨ p<16448 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge3 : ∀r∈R, ∀v∈bs 3, v*r≤1500000 → v*r∈bs ((3*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class3 : ∀v∈bs 3, let p:=v-1; p∈C ∨ p<16448 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge4 : ∀r∈R, ∀v∈bs 4, v*r≤1500000 → v*r∈bs ((4*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class4 : ∀v∈bs 4, let p:=v-1; p∈C ∨ p<16448 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge5 : ∀r∈R, ∀v∈bs 5, v*r≤1500000 → v*r∈bs ((5*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class5 : ∀v∈bs 5, let p:=v-1; p∈C ∨ p<16448 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge6 : ∀r∈R, ∀v∈bs 6, v*r≤1500000 → v*r∈bs ((6*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class6 : ∀v∈bs 6, let p:=v-1; p∈C ∨ p<16448 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge7 : ∀r∈R, ∀v∈bs 7, v*r≤1500000 → v*r∈bs ((7*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class7 : ∀v∈bs 7, let p:=v-1; p∈C ∨ p<16448 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge8 : ∀r∈R, ∀v∈bs 8, v*r≤1500000 → v*r∈bs ((8*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class8 : ∀v∈bs 8, let p:=v-1; p∈C ∨ p<16448 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge9 : ∀r∈R, ∀v∈bs 9, v*r≤1500000 → v*r∈bs ((9*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class9 : ∀v∈bs 9, let p:=v-1; p∈C ∨ p<16448 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge10 : ∀r∈R, ∀v∈bs 10, v*r≤1500000 → v*r∈bs ((10*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class10 : ∀v∈bs 10, let p:=v-1; p∈C ∨ p<16448 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge11 : ∀r∈R, ∀v∈bs 11, v*r≤1500000 → v*r∈bs ((11*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class11 : ∀v∈bs 11, let p:=v-1; p∈C ∨ p<16448 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge12 : ∀r∈R, ∀v∈bs 12, v*r≤1500000 → v*r∈bs ((12*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class12 : ∀v∈bs 12, let p:=v-1; p∈C ∨ p<16448 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge13 : ∀r∈R, ∀v∈bs 13, v*r≤1500000 → v*r∈bs ((13*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class13 : ∀v∈bs 13, let p:=v-1; p∈C ∨ p<16448 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge14 : ∀r∈R, ∀v∈bs 14, v*r≤1500000 → v*r∈bs ((14*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class14 : ∀v∈bs 14, let p:=v-1; p∈C ∨ p<16448 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge15 : ∀r∈R, ∀v∈bs 15, v*r≤1500000 → v*r∈bs ((15*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class15 : ∀v∈bs 15, let p:=v-1; p∈C ∨ p<16448 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge16 : ∀r∈R, ∀v∈bs 16, v*r≤1500000 → v*r∈bs ((16*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class16 : ∀v∈bs 16, let p:=v-1; p∈C ∨ p<16448 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have cc : ∀v∈D, ∀r∈R, v*r≤1500000 → v*r∈D := by
    rintro v ⟨i,hi,hv⟩ r hr hle
    refine ⟨(i*r)%17,by omega,?_⟩
    interval_cases i <;> first | exact edge0 r hr v hv hle | exact edge1 r hr v hv hle | exact edge2 r hr v hv hle | exact edge3 r hr v hv hle | exact edge4 r hr v hv hle | exact edge5 r hr v hv hle | exact edge6 r hr v hv hle | exact edge7 r hr v hv hle | exact edge8 r hr v hv hle | exact edge9 r hr v hv hle | exact edge10 r hr v hv hle | exact edge11 r hr v hv hle | exact edge12 r hr v hv hle | exact edge13 r hr v hv hle | exact edge14 r hr v hv hle | exact edge15 r hr v hv hle | exact edge16 r hr v hv hle
  have classified : ∀v∈D, let p:=v-1; p∈C ∨ p<16448 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by
    rintro v ⟨i,hi,hv⟩
    interval_cases i <;> first | exact class0 v hv | exact class1 v hv | exact class2 v hv | exact class3 v hv | exact class4 v hv | exact class5 v hv | exact class6 v hv | exact class7 v hv | exact class8 v hv | exact class9 v hv | exact class10 v hv | exact class11 v hv | exact class12 v hv | exact class13 v hv | exact class14 v hv | exact class15 v hv | exact class16 v hv
  have cov := support_cover (M:=1500000) hP E T C R D Z W V core tc banned gap
    (by dsimp only [R]; decide +kernel) (by dsimp only [R]; decide +kernel)
    (by dsimp only [C,R,T]; decide +kernel) (by exact ⟨1,by decide,by dsimp only [bs]; decide +kernel⟩)
    cc (by dsimp only [V]; decide +kernel)
    classified
  apply finite_forest (M:=1500000) hP hzP ha he (by decide) E T C tc core β cov
  · dsimp only [C,β]; decide +kernel
  · intro p h low
    have gt (x : ℕ) (h : x<1500000) : ¬p=x := by omega
    dsimp only [β]
    simp only [if_neg (gt 3 (by decide)),if_neg (gt 5 (by decide)),if_neg (gt 7 (by decide)),if_neg (gt 19 (by decide)),if_neg (gt 31 (by decide)),if_neg (gt 223 (by decide)),if_neg (gt 991 (by decide)),if_neg (gt 1783 (by decide)),if_neg (gt 4111 (by decide)),if_neg (gt 8191 (by decide)),if_neg (gt 16447 (by decide)),if_neg (gt 32887 (by decide)),if_neg (gt 37657 (by decide)),if_neg (gt 131071 (by decide)),if_neg (gt 156217 (by decide)),if_neg (gt 228223 (by decide)),if_neg (gt 262111 (by decide)),if_neg (gt 263167 (by decide)),if_neg (gt 524221 (by decide)),if_neg (gt 524287 (by decide)),if_neg (gt 528391 (by decide)),if_neg (gt 1048447 (by decide)),if_neg (gt 1048573 (by decide)),if_neg (Nat.not_lt.mpr low)]
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [β]; decide +kernel
  · dsimp only [β]; decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem force_32887_of_16447 {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P, p.Prime ∧ p≠2) (hzP : 257∉P)
    (ha : 24≤a) (he : 4≤e) (E:(2^a+1)*(1+257^e)*∏p∈P,(p+1)=2^(a+1)*257^e*∏p∈P,p)
    (core : ({3,5,7,19,31,223,991,1783,4111,8191,16447,19531} : Finset ℕ) ⊆ P) (gap : ∀p∈P, p∉({3,5,7,19,31,223,991,1783,4111,8191,16447,19531} : Finset ℕ) → 20276≤p)
    (banned : ∀p∈({32887} : Finset ℕ), p∉P) : False := by
  let T : Finset ℕ := ({3,5,7,19,31,223,991,1783,4111,8191,16447,19531} : Finset ℕ)
  let C : Finset ℕ := ({3,5,7,19,31,223,991,1783,4111,8191,16447,19531,131071,228223,262111,263167,524221,524287,528391} : Finset ℕ)
  let R : Finset ℕ := ({2,257,991,1783,4111,8191,16447,19531,131071,228223,262111,263167,524221,524287,528391} : Finset ℕ)
  let bs := fun i : ℕ => if i=0 then ([]:List ℕ) else if i=1 then ([1,256,14264,32896,65536,131071,156248,526304]:List ℕ) else if i=2 then ([2,257,512,28528,65792,131072,262142,312496]:List ℕ) else if i=3 then ([3964,65776,131056,509374]:List ℕ) else if i=4 then ([4,514,1024,57056,66049,131584,262144,524284,624992]:List ℕ) else if i=5 then ([991,16444,32764,253696,262111]:List ℕ) else if i=6 then ([7928,131552,262112]:List ℕ) else if i=7 then ([31712,263167,524287,526208]:List ℕ) else if i=8 then ([8,1028,2048,16447,114112,132098,263168,524288,982081]:List ℕ) else if i=9 then ([128,7132,16448,32768,78124,263152,524221,912892,916462]:List ℕ) else if i=10 then ([1982,32888,65528,254687,507392,524222]:List ℕ) else if i=11 then ([8222,16382,126848]:List ℕ) else if i=12 then ([15856,263104,524224]:List ℕ) else if i=13 then ([64,3566,8224,16384,39062,131576,456446,458231,912896]:List ℕ) else if i=14 then ([4111,8191,63424,526334,528391]:List ℕ) else if i=15 then ([32,1783,4112,8192,19531,65788,228223,456448,528392]:List ℕ) else if i=16 then ([16,2056,4096,32894,228224,264196,526336]:List ℕ) else []
  let D : Set ℕ := fun v => ∃i:ℕ, i<17 ∧ v∈bs i
  let W : Finset ℕ := ({2,3,5,7,11,17,19,31,67,107} : Finset ℕ)
  let V : Finset ℕ := ({991} : Finset ℕ)
  let Z : Finset ℕ := ({32887} : Finset ℕ)
  let β := fun p : ℕ => if p=3 then (52634379/31250000:ℚ) else
    if p=5 then (157903137/125000000:ℚ) else
    if p=7 then (1000567239/871093750:ℚ) else
    if p=19 then (52634379/50000000:ℚ) else
    if p=31 then (1024001024/990999009:ℚ) else
    if p=223 then (7003970673/6968750000:ℚ) else
    if p=991 then (992000992/990999009:ℚ) else
    if p=1783 then (1000567239/1000000000:ℚ) else
    if p=4111 then (4112004112/4110995889:ℚ) else
    if p=8191 then (131072/131055:ℚ) else
    if p=16447 then (500031401/500000000:ℚ) else
    if p=19531 then (1000053201/1000000000:ℚ) else
    if p=131071 then (100000963/100000000:ℚ) else
    if p=228223 then (500003191/500000000:ℚ) else
    if p=262111 then (131056/131055:ℚ) else
    if p=263167 then (5000029/5000000:ℚ) else
    if p=524221 then (262111/262110:ℚ) else
    if p=524287 then (262144/262143:ℚ) else
    if p=528391 then (264196/264195:ℚ) else
    if p<1000000 then 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  have tc : T⊆C := by dsimp only [T,C]; decide +kernel
  have edge0 : ∀r∈R, ∀v∈bs 0, v*r≤1000000 → v*r∈bs ((0*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class0 : ∀v∈bs 0, let p:=v-1; p∈C ∨ p<20276 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge1 : ∀r∈R, ∀v∈bs 1, v*r≤1000000 → v*r∈bs ((1*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class1 : ∀v∈bs 1, let p:=v-1; p∈C ∨ p<20276 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge2 : ∀r∈R, ∀v∈bs 2, v*r≤1000000 → v*r∈bs ((2*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class2 : ∀v∈bs 2, let p:=v-1; p∈C ∨ p<20276 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge3 : ∀r∈R, ∀v∈bs 3, v*r≤1000000 → v*r∈bs ((3*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class3 : ∀v∈bs 3, let p:=v-1; p∈C ∨ p<20276 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge4 : ∀r∈R, ∀v∈bs 4, v*r≤1000000 → v*r∈bs ((4*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class4 : ∀v∈bs 4, let p:=v-1; p∈C ∨ p<20276 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge5 : ∀r∈R, ∀v∈bs 5, v*r≤1000000 → v*r∈bs ((5*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class5 : ∀v∈bs 5, let p:=v-1; p∈C ∨ p<20276 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge6 : ∀r∈R, ∀v∈bs 6, v*r≤1000000 → v*r∈bs ((6*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class6 : ∀v∈bs 6, let p:=v-1; p∈C ∨ p<20276 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge7 : ∀r∈R, ∀v∈bs 7, v*r≤1000000 → v*r∈bs ((7*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class7 : ∀v∈bs 7, let p:=v-1; p∈C ∨ p<20276 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge8 : ∀r∈R, ∀v∈bs 8, v*r≤1000000 → v*r∈bs ((8*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class8 : ∀v∈bs 8, let p:=v-1; p∈C ∨ p<20276 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge9 : ∀r∈R, ∀v∈bs 9, v*r≤1000000 → v*r∈bs ((9*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class9 : ∀v∈bs 9, let p:=v-1; p∈C ∨ p<20276 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge10 : ∀r∈R, ∀v∈bs 10, v*r≤1000000 → v*r∈bs ((10*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class10 : ∀v∈bs 10, let p:=v-1; p∈C ∨ p<20276 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge11 : ∀r∈R, ∀v∈bs 11, v*r≤1000000 → v*r∈bs ((11*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class11 : ∀v∈bs 11, let p:=v-1; p∈C ∨ p<20276 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge12 : ∀r∈R, ∀v∈bs 12, v*r≤1000000 → v*r∈bs ((12*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class12 : ∀v∈bs 12, let p:=v-1; p∈C ∨ p<20276 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge13 : ∀r∈R, ∀v∈bs 13, v*r≤1000000 → v*r∈bs ((13*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class13 : ∀v∈bs 13, let p:=v-1; p∈C ∨ p<20276 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge14 : ∀r∈R, ∀v∈bs 14, v*r≤1000000 → v*r∈bs ((14*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class14 : ∀v∈bs 14, let p:=v-1; p∈C ∨ p<20276 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge15 : ∀r∈R, ∀v∈bs 15, v*r≤1000000 → v*r∈bs ((15*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class15 : ∀v∈bs 15, let p:=v-1; p∈C ∨ p<20276 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge16 : ∀r∈R, ∀v∈bs 16, v*r≤1000000 → v*r∈bs ((16*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class16 : ∀v∈bs 16, let p:=v-1; p∈C ∨ p<20276 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have cc : ∀v∈D, ∀r∈R, v*r≤1000000 → v*r∈D := by
    rintro v ⟨i,hi,hv⟩ r hr hle
    refine ⟨(i*r)%17,by omega,?_⟩
    interval_cases i <;> first | exact edge0 r hr v hv hle | exact edge1 r hr v hv hle | exact edge2 r hr v hv hle | exact edge3 r hr v hv hle | exact edge4 r hr v hv hle | exact edge5 r hr v hv hle | exact edge6 r hr v hv hle | exact edge7 r hr v hv hle | exact edge8 r hr v hv hle | exact edge9 r hr v hv hle | exact edge10 r hr v hv hle | exact edge11 r hr v hv hle | exact edge12 r hr v hv hle | exact edge13 r hr v hv hle | exact edge14 r hr v hv hle | exact edge15 r hr v hv hle | exact edge16 r hr v hv hle
  have classified : ∀v∈D, let p:=v-1; p∈C ∨ p<20276 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by
    rintro v ⟨i,hi,hv⟩
    interval_cases i <;> first | exact class0 v hv | exact class1 v hv | exact class2 v hv | exact class3 v hv | exact class4 v hv | exact class5 v hv | exact class6 v hv | exact class7 v hv | exact class8 v hv | exact class9 v hv | exact class10 v hv | exact class11 v hv | exact class12 v hv | exact class13 v hv | exact class14 v hv | exact class15 v hv | exact class16 v hv
  have cov := support_cover (M:=1000000) hP E T C R D Z W V core tc banned gap
    (by dsimp only [R]; decide +kernel) (by dsimp only [R]; decide +kernel)
    (by dsimp only [C,R,T]; decide +kernel) (by exact ⟨1,by decide,by dsimp only [bs]; decide +kernel⟩)
    cc (by dsimp only [V]; decide +kernel)
    classified
  apply finite_forest (M:=1000000) hP hzP ha he (by decide) E T C tc core β cov
  · dsimp only [C,β]; decide +kernel
  · intro p h low
    have gt (x : ℕ) (h : x<1000000) : ¬p=x := by omega
    dsimp only [β]
    simp only [if_neg (gt 3 (by decide)),if_neg (gt 5 (by decide)),if_neg (gt 7 (by decide)),if_neg (gt 19 (by decide)),if_neg (gt 31 (by decide)),if_neg (gt 223 (by decide)),if_neg (gt 991 (by decide)),if_neg (gt 1783 (by decide)),if_neg (gt 4111 (by decide)),if_neg (gt 8191 (by decide)),if_neg (gt 16447 (by decide)),if_neg (gt 19531 (by decide)),if_neg (gt 131071 (by decide)),if_neg (gt 228223 (by decide)),if_neg (gt 262111 (by decide)),if_neg (gt 263167 (by decide)),if_neg (gt 524221 (by decide)),if_neg (gt 524287 (by decide)),if_neg (gt 528391 (by decide)),if_neg (Nat.not_lt.mpr low)]
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [β]; decide +kernel
  · dsimp only [β]; decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem force_32887_or_37657_of_16381_16447 {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P, p.Prime ∧ p≠2) (hzP : 257∉P)
    (ha : 24≤a) (he : 4≤e) (E:(2^a+1)*(1+257^e)*∏p∈P,(p+1)=2^(a+1)*257^e*∏p∈P,p)
    (core : ({3,5,7,19,31,223,991,1783,4111,8191,16381,16447} : Finset ℕ) ⊆ P) (gap : ∀p∈P, p∉({3,5,7,19,31,223,991,1783,4111,8191,16381,16447} : Finset ℕ) → 25332≤p)
    (banned : ∀p∈({32887,37657} : Finset ℕ), p∉P) : False := by
  let T : Finset ℕ := ({3,5,7,19,31,223,991,1783,4111,8191,16381,16447} : Finset ℕ)
  let C : Finset ℕ := ({3,5,7,19,31,223,991,1783,4111,8191,16381,16447,131071,156217,228223,263167,524287,528391,622477,1048573,1244953} : Finset ℕ)
  let R : Finset ℕ := ({2,19,257,991,1783,4111,16381,16447,131071,156217,228223,263167,524287,528391,622477,1048573,1244953} : Finset ℕ)
  let bs := fun i : ℕ => if i=0 then ([]:List ℕ) else if i=1 then ([1,256,2432,14264,23104,32896,65536,131071,135508,219488,312512,526304,622592,1287326,1825784,1832924]:List ℕ) else if i=2 then ([2,19,257,512,4864,28528,46208,65792,131072,262142,271016,438976,625024,1052608,1245184]:List ℕ) else if i=3 then ([3964,32762,37658,65776,311239,357751,509374,624872,1014784]:List ℕ) else if i=4 then ([4,38,361,514,1024,4883,9728,57056,66049,92416,131584,156217,262144,524284,542032,877952,1250048]:List ℕ) else if i=5 then ([991,16444,156218,253696,622477,1484071]:List ℕ) else if i=6 then ([7928,65524,75316,131552,622478,715502,1018748,1249744]:List ℕ) else if i=7 then ([31712,262096,263167,301264,524287,526208,1766953]:List ℕ) else if i=8 then ([8,76,722,1028,2048,6859,9766,16447,19456,92777,114112,132098,184832,263168,312434,524288,982081,1048568,1084064,1254931,1755904]:List ℕ) else if i=9 then ([128,1216,7132,11552,16448,32768,67754,109744,156256,263152,311296,643663,912892,916462,1042568,1244953,1484432,1825792]:List ℕ) else if i=10 then ([1982,16381,18829,32888,254687,312436,507392,1244954]:List ℕ) else if i=11 then ([8222,78109,126848,1048384,1052668,1056527,1056782,1205056]:List ℕ) else if i=12 then ([15856,131048,150632,263104,1244956,1431004]:List ℕ) else if i=13 then ([64,608,3566,5776,8224,16384,33877,54872,78128,131576,155648,456446,458231,521284,742216,912896,1048573,1056784,1249972,1478656]:List ℕ) else if i=14 then ([4111,63424,524192,526334,528391,602528,1048574,1052416]:List ℕ) else if i=15 then ([32,304,1783,2888,4112,8192,27436,39064,65788,77824,228223,260642,371108,456448,528392,624986,739328,1052672,1249736]:List ℕ) else if i=16 then ([16,152,1444,2056,4096,13718,19532,32894,38912,130321,185554,228224,264196,312493,369664,526336,624868,1048576,1762763,1964162]:List ℕ) else []
  let D : Set ℕ := fun v => ∃i:ℕ, i<17 ∧ v∈bs i
  let W : Finset ℕ := ({2,3,5,7,11,13,17,19,29,37,67,107,163,167,181,317,461} : Finset ℕ)
  let V : Finset ℕ := ({19,991} : Finset ℕ)
  let Z : Finset ℕ := ({32887,37657} : Finset ℕ)
  let β := fun p : ℕ => if p=3 then (500003701/296875000:ℚ) else
    if p=5 then (1500011103/1187500000:ℚ) else
    if p=7 then (500283119/435546875:ℚ) else
    if p=19 then (500003701/475000000:ℚ) else
    if p=31 then (2048001024/1981999009:ℚ) else
    if p=223 then (3501981833/3484375000:ℚ) else
    if p=991 then (1984000992/1981999009:ℚ) else
    if p=1783 then (500283119/500000000:ℚ) else
    if p=4111 then (8224004112/8221995889:ℚ) else
    if p=8191 then (50009207/50000000:ℚ) else
    if p=16381 then (1000062047/1000000000:ℚ) else
    if p=16447 then (500030901/500000000:ℚ) else
    if p=131071 then (100000863/100000000:ℚ) else
    if p=156217 then (500003701/500000000:ℚ) else
    if p=228223 then (500002691/500000000:ℚ) else
    if p=263167 then (625003/625000:ℚ) else
    if p=524287 then (262144/262143:ℚ) else
    if p=528391 then (1000002893/1000000000:ℚ) else
    if p=622477 then (311239/311238:ℚ) else
    if p=1048573 then (524287/524286:ℚ) else
    if p=1244953 then (622477/622476:ℚ) else
    if p<2000000 then 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  have tc : T⊆C := by dsimp only [T,C]; decide +kernel
  have edge0 : ∀r∈R, ∀v∈bs 0, v*r≤2000000 → v*r∈bs ((0*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class0 : ∀v∈bs 0, let p:=v-1; p∈C ∨ p<25332 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge1 : ∀r∈R, ∀v∈bs 1, v*r≤2000000 → v*r∈bs ((1*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class1 : ∀v∈bs 1, let p:=v-1; p∈C ∨ p<25332 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge2 : ∀r∈R, ∀v∈bs 2, v*r≤2000000 → v*r∈bs ((2*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class2 : ∀v∈bs 2, let p:=v-1; p∈C ∨ p<25332 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge3 : ∀r∈R, ∀v∈bs 3, v*r≤2000000 → v*r∈bs ((3*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class3 : ∀v∈bs 3, let p:=v-1; p∈C ∨ p<25332 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge4 : ∀r∈R, ∀v∈bs 4, v*r≤2000000 → v*r∈bs ((4*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class4 : ∀v∈bs 4, let p:=v-1; p∈C ∨ p<25332 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge5 : ∀r∈R, ∀v∈bs 5, v*r≤2000000 → v*r∈bs ((5*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class5 : ∀v∈bs 5, let p:=v-1; p∈C ∨ p<25332 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge6 : ∀r∈R, ∀v∈bs 6, v*r≤2000000 → v*r∈bs ((6*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class6 : ∀v∈bs 6, let p:=v-1; p∈C ∨ p<25332 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge7 : ∀r∈R, ∀v∈bs 7, v*r≤2000000 → v*r∈bs ((7*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class7 : ∀v∈bs 7, let p:=v-1; p∈C ∨ p<25332 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge8 : ∀r∈R, ∀v∈bs 8, v*r≤2000000 → v*r∈bs ((8*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class8 : ∀v∈bs 8, let p:=v-1; p∈C ∨ p<25332 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge9 : ∀r∈R, ∀v∈bs 9, v*r≤2000000 → v*r∈bs ((9*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class9 : ∀v∈bs 9, let p:=v-1; p∈C ∨ p<25332 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge10 : ∀r∈R, ∀v∈bs 10, v*r≤2000000 → v*r∈bs ((10*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class10 : ∀v∈bs 10, let p:=v-1; p∈C ∨ p<25332 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge11 : ∀r∈R, ∀v∈bs 11, v*r≤2000000 → v*r∈bs ((11*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class11 : ∀v∈bs 11, let p:=v-1; p∈C ∨ p<25332 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge12 : ∀r∈R, ∀v∈bs 12, v*r≤2000000 → v*r∈bs ((12*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class12 : ∀v∈bs 12, let p:=v-1; p∈C ∨ p<25332 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge13 : ∀r∈R, ∀v∈bs 13, v*r≤2000000 → v*r∈bs ((13*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class13 : ∀v∈bs 13, let p:=v-1; p∈C ∨ p<25332 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge14 : ∀r∈R, ∀v∈bs 14, v*r≤2000000 → v*r∈bs ((14*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class14 : ∀v∈bs 14, let p:=v-1; p∈C ∨ p<25332 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge15 : ∀r∈R, ∀v∈bs 15, v*r≤2000000 → v*r∈bs ((15*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class15 : ∀v∈bs 15, let p:=v-1; p∈C ∨ p<25332 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge16 : ∀r∈R, ∀v∈bs 16, v*r≤2000000 → v*r∈bs ((16*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class16 : ∀v∈bs 16, let p:=v-1; p∈C ∨ p<25332 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have cc : ∀v∈D, ∀r∈R, v*r≤2000000 → v*r∈D := by
    rintro v ⟨i,hi,hv⟩ r hr hle
    refine ⟨(i*r)%17,by omega,?_⟩
    interval_cases i <;> first | exact edge0 r hr v hv hle | exact edge1 r hr v hv hle | exact edge2 r hr v hv hle | exact edge3 r hr v hv hle | exact edge4 r hr v hv hle | exact edge5 r hr v hv hle | exact edge6 r hr v hv hle | exact edge7 r hr v hv hle | exact edge8 r hr v hv hle | exact edge9 r hr v hv hle | exact edge10 r hr v hv hle | exact edge11 r hr v hv hle | exact edge12 r hr v hv hle | exact edge13 r hr v hv hle | exact edge14 r hr v hv hle | exact edge15 r hr v hv hle | exact edge16 r hr v hv hle
  have classified : ∀v∈D, let p:=v-1; p∈C ∨ p<25332 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by
    rintro v ⟨i,hi,hv⟩
    interval_cases i <;> first | exact class0 v hv | exact class1 v hv | exact class2 v hv | exact class3 v hv | exact class4 v hv | exact class5 v hv | exact class6 v hv | exact class7 v hv | exact class8 v hv | exact class9 v hv | exact class10 v hv | exact class11 v hv | exact class12 v hv | exact class13 v hv | exact class14 v hv | exact class15 v hv | exact class16 v hv
  have cov := support_cover (M:=2000000) hP E T C R D Z W V core tc banned gap
    (by dsimp only [R]; decide +kernel) (by dsimp only [R]; decide +kernel)
    (by dsimp only [C,R,T]; decide +kernel) (by exact ⟨1,by decide,by dsimp only [bs]; decide +kernel⟩)
    cc (by dsimp only [V]; decide +kernel)
    classified
  apply finite_forest (M:=2000000) hP hzP ha he (by decide) E T C tc core β cov
  · dsimp only [C,β]; decide +kernel
  · intro p h low
    have gt (x : ℕ) (h : x<2000000) : ¬p=x := by omega
    dsimp only [β]
    simp only [if_neg (gt 3 (by decide)),if_neg (gt 5 (by decide)),if_neg (gt 7 (by decide)),if_neg (gt 19 (by decide)),if_neg (gt 31 (by decide)),if_neg (gt 223 (by decide)),if_neg (gt 991 (by decide)),if_neg (gt 1783 (by decide)),if_neg (gt 4111 (by decide)),if_neg (gt 8191 (by decide)),if_neg (gt 16381 (by decide)),if_neg (gt 16447 (by decide)),if_neg (gt 131071 (by decide)),if_neg (gt 156217 (by decide)),if_neg (gt 228223 (by decide)),if_neg (gt 263167 (by decide)),if_neg (gt 524287 (by decide)),if_neg (gt 528391 (by decide)),if_neg (gt 622477 (by decide)),if_neg (gt 1048573 (by decide)),if_neg (gt 1244953 (by decide)),if_neg (Nat.not_lt.mpr low)]
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [β]; decide +kernel
  · dsimp only [β]; decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem force_19531_of_16381_no16447 {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P, p.Prime ∧ p≠2) (hzP : 257∉P)
    (ha : 24≤a) (he : 4≤e) (E:(2^a+1)*(1+257^e)*∏p∈P,(p+1)=2^(a+1)*257^e*∏p∈P,p)
    (core : ({3,5,7,19,31,223,991,1783,4111,8191,16381} : Finset ℕ) ⊆ P) (gap : ∀p∈P, p∉({3,5,7,19,31,223,991,1783,4111,8191,16381} : Finset ℕ) → 16382≤p)
    (banned : ∀p∈({16447,19531} : Finset ℕ), p∉P) : False := by
  let T : Finset ℕ := ({3,5,7,19,31,223,991,1783,4111,8191,16381} : Finset ℕ)
  let C : Finset ℕ := ({3,5,7,19,31,223,991,1783,4111,8191,16381,32887,37657,131071,156217,228223,263167,524287,528391,622477} : Finset ℕ)
  let R : Finset ℕ := ({2,19,257,991,1783,4111,16381,32887,37657,131071,156217,228223,263167,524287,528391,622477} : Finset ℕ)
  let bs := fun i : ℕ => if i=0 then ([]:List ℕ) else if i=1 then ([1,256,2432,14264,23104,32896,65536,65774,131071,135508,219488,312512,622592,624853]:List ℕ) else if i=2 then ([2,19,257,512,4864,28528,37657,46208,65792,131072,131548,262142,271016,438976,625024]:List ℕ) else if i=3 then ([3964,32762,37658,65776,311239,357751,509374,624872]:List ℕ) else if i=4 then ([4,38,361,514,1024,4883,9728,57056,66049,75314,92416,131584,156217,262144,263096,524284,542032,715483,877952]:List ℕ) else if i=5 then ([991,16444,156218,253696,622477]:List ℕ) else if i=6 then ([7928,65524,75316,131552,622478,715502]:List ℕ) else if i=7 then ([31712,262096,263167,301264,524287,526208]:List ℕ) else if i=8 then ([8,76,722,1028,2048,6859,9766,19456,92777,114112,132098,150628,184832,263168,312434,524288,526192,982081]:List ℕ) else if i=9 then ([128,1216,7132,11552,16448,32768,32887,67754,109744,156256,311296,643663,912892,916462]:List ℕ) else if i=10 then ([1982,16381,18829,32888,254687,312436,507392]:List ℕ) else if i=11 then ([8222,78109,126848]:List ℕ) else if i=12 then ([15856,131048,150632,263104]:List ℕ) else if i=13 then ([64,608,3566,5776,8224,16384,33877,54872,78128,155648,456446,458231,521284,742216,912896]:List ℕ) else if i=14 then ([4111,63424,524192,526334,528391,602528]:List ℕ) else if i=15 then ([32,304,1783,2888,4112,8192,27436,39064,77824,228223,260642,371108,456448,528392,602512,739328]:List ℕ) else if i=16 then ([16,152,1444,2056,4096,13718,19532,38912,130321,185554,228224,264196,301256,369664,526336,624868]:List ℕ) else []
  let D : Set ℕ := fun v => ∃i:ℕ, i<17 ∧ v∈bs i
  let W : Finset ℕ := ({2,3,5,7,11,13,17,19,67,107,167,181,317,461} : Finset ℕ)
  let V : Finset ℕ := ({19,991} : Finset ℕ)
  let Z : Finset ℕ := ({16447,19531} : Finset ℕ)
  let β := fun p : ℕ => if p=3 then (250007139/148437500:ℚ) else
    if p=5 then (750021417/593750000:ℚ) else
    if p=7 then (1000567239/871093750:ℚ) else
    if p=19 then (250007139/237500000:ℚ) else
    if p=31 then (1024001024/990999009:ℚ) else
    if p=223 then (7003970673/6968750000:ℚ) else
    if p=991 then (992000992/990999009:ℚ) else
    if p=1783 then (1000567239/1000000000:ℚ) else
    if p=4111 then (500137833/500000000:ℚ) else
    if p=8191 then (50009257/50000000:ℚ) else
    if p=16381 then (1000063047/1000000000:ℚ) else
    if p=32887 then (125004051/125000000:ℚ) else
    if p=37657 then (250007139/250000000:ℚ) else
    if p=131071 then (100000963/100000000:ℚ) else
    if p=156217 then (500004201/500000000:ℚ) else
    if p=228223 then (500003191/500000000:ℚ) else
    if p=263167 then (5000029/5000000:ℚ) else
    if p=524287 then (262144/262143:ℚ) else
    if p=528391 then (264196/264195:ℚ) else
    if p=622477 then (311239/311238:ℚ) else
    if p<1000000 then 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  have tc : T⊆C := by dsimp only [T,C]; decide +kernel
  have edge0 : ∀r∈R, ∀v∈bs 0, v*r≤1000000 → v*r∈bs ((0*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class0 : ∀v∈bs 0, let p:=v-1; p∈C ∨ p<16382 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge1 : ∀r∈R, ∀v∈bs 1, v*r≤1000000 → v*r∈bs ((1*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class1 : ∀v∈bs 1, let p:=v-1; p∈C ∨ p<16382 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge2 : ∀r∈R, ∀v∈bs 2, v*r≤1000000 → v*r∈bs ((2*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class2 : ∀v∈bs 2, let p:=v-1; p∈C ∨ p<16382 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge3 : ∀r∈R, ∀v∈bs 3, v*r≤1000000 → v*r∈bs ((3*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class3 : ∀v∈bs 3, let p:=v-1; p∈C ∨ p<16382 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge4 : ∀r∈R, ∀v∈bs 4, v*r≤1000000 → v*r∈bs ((4*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class4 : ∀v∈bs 4, let p:=v-1; p∈C ∨ p<16382 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge5 : ∀r∈R, ∀v∈bs 5, v*r≤1000000 → v*r∈bs ((5*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class5 : ∀v∈bs 5, let p:=v-1; p∈C ∨ p<16382 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge6 : ∀r∈R, ∀v∈bs 6, v*r≤1000000 → v*r∈bs ((6*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class6 : ∀v∈bs 6, let p:=v-1; p∈C ∨ p<16382 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge7 : ∀r∈R, ∀v∈bs 7, v*r≤1000000 → v*r∈bs ((7*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class7 : ∀v∈bs 7, let p:=v-1; p∈C ∨ p<16382 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge8 : ∀r∈R, ∀v∈bs 8, v*r≤1000000 → v*r∈bs ((8*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class8 : ∀v∈bs 8, let p:=v-1; p∈C ∨ p<16382 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge9 : ∀r∈R, ∀v∈bs 9, v*r≤1000000 → v*r∈bs ((9*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class9 : ∀v∈bs 9, let p:=v-1; p∈C ∨ p<16382 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge10 : ∀r∈R, ∀v∈bs 10, v*r≤1000000 → v*r∈bs ((10*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class10 : ∀v∈bs 10, let p:=v-1; p∈C ∨ p<16382 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge11 : ∀r∈R, ∀v∈bs 11, v*r≤1000000 → v*r∈bs ((11*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class11 : ∀v∈bs 11, let p:=v-1; p∈C ∨ p<16382 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge12 : ∀r∈R, ∀v∈bs 12, v*r≤1000000 → v*r∈bs ((12*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class12 : ∀v∈bs 12, let p:=v-1; p∈C ∨ p<16382 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge13 : ∀r∈R, ∀v∈bs 13, v*r≤1000000 → v*r∈bs ((13*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class13 : ∀v∈bs 13, let p:=v-1; p∈C ∨ p<16382 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge14 : ∀r∈R, ∀v∈bs 14, v*r≤1000000 → v*r∈bs ((14*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class14 : ∀v∈bs 14, let p:=v-1; p∈C ∨ p<16382 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge15 : ∀r∈R, ∀v∈bs 15, v*r≤1000000 → v*r∈bs ((15*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class15 : ∀v∈bs 15, let p:=v-1; p∈C ∨ p<16382 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge16 : ∀r∈R, ∀v∈bs 16, v*r≤1000000 → v*r∈bs ((16*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class16 : ∀v∈bs 16, let p:=v-1; p∈C ∨ p<16382 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have cc : ∀v∈D, ∀r∈R, v*r≤1000000 → v*r∈D := by
    rintro v ⟨i,hi,hv⟩ r hr hle
    refine ⟨(i*r)%17,by omega,?_⟩
    interval_cases i <;> first | exact edge0 r hr v hv hle | exact edge1 r hr v hv hle | exact edge2 r hr v hv hle | exact edge3 r hr v hv hle | exact edge4 r hr v hv hle | exact edge5 r hr v hv hle | exact edge6 r hr v hv hle | exact edge7 r hr v hv hle | exact edge8 r hr v hv hle | exact edge9 r hr v hv hle | exact edge10 r hr v hv hle | exact edge11 r hr v hv hle | exact edge12 r hr v hv hle | exact edge13 r hr v hv hle | exact edge14 r hr v hv hle | exact edge15 r hr v hv hle | exact edge16 r hr v hv hle
  have classified : ∀v∈D, let p:=v-1; p∈C ∨ p<16382 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by
    rintro v ⟨i,hi,hv⟩
    interval_cases i <;> first | exact class0 v hv | exact class1 v hv | exact class2 v hv | exact class3 v hv | exact class4 v hv | exact class5 v hv | exact class6 v hv | exact class7 v hv | exact class8 v hv | exact class9 v hv | exact class10 v hv | exact class11 v hv | exact class12 v hv | exact class13 v hv | exact class14 v hv | exact class15 v hv | exact class16 v hv
  have cov := support_cover (M:=1000000) hP E T C R D Z W V core tc banned gap
    (by dsimp only [R]; decide +kernel) (by dsimp only [R]; decide +kernel)
    (by dsimp only [C,R,T]; decide +kernel) (by exact ⟨1,by decide,by dsimp only [bs]; decide +kernel⟩)
    cc (by dsimp only [V]; decide +kernel)
    classified
  apply finite_forest (M:=1000000) hP hzP ha he (by decide) E T C tc core β cov
  · dsimp only [C,β]; decide +kernel
  · intro p h low
    have gt (x : ℕ) (h : x<1000000) : ¬p=x := by omega
    dsimp only [β]
    simp only [if_neg (gt 3 (by decide)),if_neg (gt 5 (by decide)),if_neg (gt 7 (by decide)),if_neg (gt 19 (by decide)),if_neg (gt 31 (by decide)),if_neg (gt 223 (by decide)),if_neg (gt 991 (by decide)),if_neg (gt 1783 (by decide)),if_neg (gt 4111 (by decide)),if_neg (gt 8191 (by decide)),if_neg (gt 16381 (by decide)),if_neg (gt 32887 (by decide)),if_neg (gt 37657 (by decide)),if_neg (gt 131071 (by decide)),if_neg (gt 156217 (by decide)),if_neg (gt 228223 (by decide)),if_neg (gt 263167 (by decide)),if_neg (gt 524287 (by decide)),if_neg (gt 528391 (by decide)),if_neg (gt 622477 (by decide)),if_neg (Nat.not_lt.mpr low)]
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [β]; decide +kernel
  · dsimp only [β]; decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem force_32887_of_16381_no16447 {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P, p.Prime ∧ p≠2) (hzP : 257∉P)
    (ha : 24≤a) (he : 4≤e) (E:(2^a+1)*(1+257^e)*∏p∈P,(p+1)=2^(a+1)*257^e*∏p∈P,p)
    (core : ({3,5,7,19,31,223,991,1783,4111,8191,16381,19531} : Finset ℕ) ⊆ P) (gap : ∀p∈P, p∉({3,5,7,19,31,223,991,1783,4111,8191,16381,19531} : Finset ℕ) → 20377≤p)
    (banned : ∀p∈({16447,32887} : Finset ℕ), p∉P) : False := by
  let T : Finset ℕ := ({3,5,7,19,31,223,991,1783,4111,8191,16381,19531} : Finset ℕ)
  let C : Finset ℕ := ({3,5,7,19,31,223,991,1783,4111,8191,16381,19531,131071,228223,263167,524287,528391} : Finset ℕ)
  let R : Finset ℕ := ({2,257,991,1783,4111,16381,19531,131071,228223,263167,524287,528391} : Finset ℕ)
  let bs := fun i : ℕ => if i=0 then ([]:List ℕ) else if i=1 then ([1,256,14264,32896,65536,131071,156248]:List ℕ) else if i=2 then ([2,257,512,28528,65792,131072,262142,312496]:List ℕ) else if i=3 then ([3964,32762,65776,509374]:List ℕ) else if i=4 then ([4,514,1024,57056,66049,131584,262144,524284,624992]:List ℕ) else if i=5 then ([991,16444,253696]:List ℕ) else if i=6 then ([7928,65524,131552]:List ℕ) else if i=7 then ([31712,262096,263167,524287,526208]:List ℕ) else if i=8 then ([8,1028,2048,114112,132098,263168,524288]:List ℕ) else if i=9 then ([128,7132,16448,32768,78124]:List ℕ) else if i=10 then ([1982,16381,32888,254687,507392]:List ℕ) else if i=11 then ([8222,126848]:List ℕ) else if i=12 then ([15856,131048,263104]:List ℕ) else if i=13 then ([64,3566,8224,16384,39062,456446,458231]:List ℕ) else if i=14 then ([4111,63424,524192,526334,528391]:List ℕ) else if i=15 then ([32,1783,4112,8192,19531,228223,456448,528392]:List ℕ) else if i=16 then ([16,2056,4096,228224,264196,526336]:List ℕ) else []
  let D : Set ℕ := fun v => ∃i:ℕ, i<17 ∧ v∈bs i
  let W : Finset ℕ := ({2,3,5,7,11,19,31,67,107,181} : Finset ℕ)
  let V : Finset ℕ := (∅ : Finset ℕ)
  let Z : Finset ℕ := ({16447,32887} : Finset ℕ)
  let β := fun p : ℕ => if p=3 then (500027029/296875000:ℚ) else
    if p=5 then (1500081087/1187500000:ℚ) else
    if p=7 then (500284048/435546875:ℚ) else
    if p=19 then (500027029/475000000:ℚ) else
    if p=31 then (716801024/693699009:ℚ) else
    if p=223 then (437748542/435546875:ℚ) else
    if p=991 then (694400992/693699009:ℚ) else
    if p=1783 then (31267753/31250000:ℚ) else
    if p=4111 then (2878404112/2877695889:ℚ) else
    if p=8191 then (500092999/500000000:ℚ) else
    if p=16381 then (31251997/31250000:ℚ) else
    if p=19531 then (500027029/500000000:ℚ) else
    if p=131071 then (1000010487/1000000000:ℚ) else
    if p=228223 then (1000007239/1000000000:ℚ) else
    if p=263167 then (500003329/500000000:ℚ) else
    if p=524287 then (262144/262143:ℚ) else
    if p=528391 then (264196/264195:ℚ) else
    if p<700000 then 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  have tc : T⊆C := by dsimp only [T,C]; decide +kernel
  have edge0 : ∀r∈R, ∀v∈bs 0, v*r≤700000 → v*r∈bs ((0*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class0 : ∀v∈bs 0, let p:=v-1; p∈C ∨ p<20377 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge1 : ∀r∈R, ∀v∈bs 1, v*r≤700000 → v*r∈bs ((1*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class1 : ∀v∈bs 1, let p:=v-1; p∈C ∨ p<20377 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge2 : ∀r∈R, ∀v∈bs 2, v*r≤700000 → v*r∈bs ((2*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class2 : ∀v∈bs 2, let p:=v-1; p∈C ∨ p<20377 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge3 : ∀r∈R, ∀v∈bs 3, v*r≤700000 → v*r∈bs ((3*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class3 : ∀v∈bs 3, let p:=v-1; p∈C ∨ p<20377 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge4 : ∀r∈R, ∀v∈bs 4, v*r≤700000 → v*r∈bs ((4*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class4 : ∀v∈bs 4, let p:=v-1; p∈C ∨ p<20377 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge5 : ∀r∈R, ∀v∈bs 5, v*r≤700000 → v*r∈bs ((5*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class5 : ∀v∈bs 5, let p:=v-1; p∈C ∨ p<20377 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge6 : ∀r∈R, ∀v∈bs 6, v*r≤700000 → v*r∈bs ((6*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class6 : ∀v∈bs 6, let p:=v-1; p∈C ∨ p<20377 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge7 : ∀r∈R, ∀v∈bs 7, v*r≤700000 → v*r∈bs ((7*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class7 : ∀v∈bs 7, let p:=v-1; p∈C ∨ p<20377 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge8 : ∀r∈R, ∀v∈bs 8, v*r≤700000 → v*r∈bs ((8*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class8 : ∀v∈bs 8, let p:=v-1; p∈C ∨ p<20377 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge9 : ∀r∈R, ∀v∈bs 9, v*r≤700000 → v*r∈bs ((9*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class9 : ∀v∈bs 9, let p:=v-1; p∈C ∨ p<20377 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge10 : ∀r∈R, ∀v∈bs 10, v*r≤700000 → v*r∈bs ((10*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class10 : ∀v∈bs 10, let p:=v-1; p∈C ∨ p<20377 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge11 : ∀r∈R, ∀v∈bs 11, v*r≤700000 → v*r∈bs ((11*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class11 : ∀v∈bs 11, let p:=v-1; p∈C ∨ p<20377 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge12 : ∀r∈R, ∀v∈bs 12, v*r≤700000 → v*r∈bs ((12*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class12 : ∀v∈bs 12, let p:=v-1; p∈C ∨ p<20377 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge13 : ∀r∈R, ∀v∈bs 13, v*r≤700000 → v*r∈bs ((13*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class13 : ∀v∈bs 13, let p:=v-1; p∈C ∨ p<20377 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge14 : ∀r∈R, ∀v∈bs 14, v*r≤700000 → v*r∈bs ((14*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class14 : ∀v∈bs 14, let p:=v-1; p∈C ∨ p<20377 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge15 : ∀r∈R, ∀v∈bs 15, v*r≤700000 → v*r∈bs ((15*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class15 : ∀v∈bs 15, let p:=v-1; p∈C ∨ p<20377 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge16 : ∀r∈R, ∀v∈bs 16, v*r≤700000 → v*r∈bs ((16*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class16 : ∀v∈bs 16, let p:=v-1; p∈C ∨ p<20377 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have cc : ∀v∈D, ∀r∈R, v*r≤700000 → v*r∈D := by
    rintro v ⟨i,hi,hv⟩ r hr hle
    refine ⟨(i*r)%17,by omega,?_⟩
    interval_cases i <;> first | exact edge0 r hr v hv hle | exact edge1 r hr v hv hle | exact edge2 r hr v hv hle | exact edge3 r hr v hv hle | exact edge4 r hr v hv hle | exact edge5 r hr v hv hle | exact edge6 r hr v hv hle | exact edge7 r hr v hv hle | exact edge8 r hr v hv hle | exact edge9 r hr v hv hle | exact edge10 r hr v hv hle | exact edge11 r hr v hv hle | exact edge12 r hr v hv hle | exact edge13 r hr v hv hle | exact edge14 r hr v hv hle | exact edge15 r hr v hv hle | exact edge16 r hr v hv hle
  have classified : ∀v∈D, let p:=v-1; p∈C ∨ p<20377 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by
    rintro v ⟨i,hi,hv⟩
    interval_cases i <;> first | exact class0 v hv | exact class1 v hv | exact class2 v hv | exact class3 v hv | exact class4 v hv | exact class5 v hv | exact class6 v hv | exact class7 v hv | exact class8 v hv | exact class9 v hv | exact class10 v hv | exact class11 v hv | exact class12 v hv | exact class13 v hv | exact class14 v hv | exact class15 v hv | exact class16 v hv
  have cov := support_cover (M:=700000) hP E T C R D Z W V core tc banned gap
    (by dsimp only [R]; decide +kernel) (by dsimp only [R]; decide +kernel)
    (by dsimp only [C,R,T]; decide +kernel) (by exact ⟨1,by decide,by dsimp only [bs]; decide +kernel⟩)
    cc (by simp [V])
    classified
  apply finite_forest (M:=700000) hP hzP ha he (by decide) E T C tc core β cov
  · dsimp only [C,β]; decide +kernel
  · intro p h low
    have gt (x : ℕ) (h : x<700000) : ¬p=x := by omega
    dsimp only [β]
    simp only [if_neg (gt 3 (by decide)),if_neg (gt 5 (by decide)),if_neg (gt 7 (by decide)),if_neg (gt 19 (by decide)),if_neg (gt 31 (by decide)),if_neg (gt 223 (by decide)),if_neg (gt 991 (by decide)),if_neg (gt 1783 (by decide)),if_neg (gt 4111 (by decide)),if_neg (gt 8191 (by decide)),if_neg (gt 16381 (by decide)),if_neg (gt 19531 (by decide)),if_neg (gt 131071 (by decide)),if_neg (gt 228223 (by decide)),if_neg (gt 263167 (by decide)),if_neg (gt 524287 (by decide)),if_neg (gt 528391 (by decide)),if_neg (Nat.not_lt.mpr low)]
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [β]; decide +kernel
  · dsimp only [β]; decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem force_131071_of_16381_no16447 {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P, p.Prime ∧ p≠2) (hzP : 257∉P)
    (ha : 24≤a) (he : 4≤e) (E:(2^a+1)*(1+257^e)*∏p∈P,(p+1)=2^(a+1)*257^e*∏p∈P,p)
    (core : ({3,5,7,19,31,223,991,1783,4111,8191,16381,19531,32887} : Finset ℕ) ⊆ P) (gap : ∀p∈P, p∉({3,5,7,19,31,223,991,1783,4111,8191,16381,19531,32887} : Finset ℕ) → 53565≤p)
    (banned : ∀p∈({16447,131071} : Finset ℕ), p∉P) : False := by
  let T : Finset ℕ := ({3,5,7,19,31,223,991,1783,4111,8191,16381,19531,32887} : Finset ℕ)
  let C : Finset ℕ := ({3,5,7,19,31,223,991,1783,4111,8191,16381,19531,32887,228223,263167,524287,528391,1048573,2029567,2113567,2499967,4074991,4999933} : Finset ℕ)
  let R : Finset ℕ := ({2,257,991,1783,16381,19531,32887,228223,263167,524287,528391,1048573,2029567,2113567,2499967,4074991,4999933} : Finset ℕ)
  let bs := fun i : ℕ => if i=0 then ([]:List ℕ) else if i=1 then ([1,256,14264,32896,65536,65774,156248,1825784,1832924,3651584,4194292,4227136]:List ℕ) else if i=2 then ([2,257,512,28528,65792,131072,131548,312496,3651568,3665848]:List ℕ) else if i=3 then ([3964,32762,509374,1014784,4209917]:List ℕ) else if i=4 then ([4,514,1024,57056,66049,131584,262144,263096,624992,3179089]:List ℕ) else if i=5 then ([991,253696,2029567,2096768,2105336,2113564,4194296]:List ℕ) else if i=6 then ([7928,65524,1018748,2029568,4074991]:List ℕ) else if i=7 then ([31712,262096,263167,524287,1766953,4074992]:List ℕ) else if i=8 then ([8,1028,2048,114112,132098,263168,524288,526192,982081,1249984,2113567]:List ℕ) else if i=9 then ([128,7132,16448,32768,32887,78124,912892,916462,1825792,2097146,2113568,4210688]:List ℕ) else if i=10 then ([1982,16381,254687,507392,4059134,4193536,4210672,4227128]:List ℕ) else if i=11 then ([126848,1048384,1052668,1056782,2097148]:List ℕ) else if i=12 then ([15856,131048,2037496,4059136,4999933]:List ℕ) else if i=13 then ([64,3566,8224,16384,39062,456446,458231,912896,1048573,1056784,2105344,4194304,4209536,4999934,5019467]:List ℕ) else if i=14 then ([63424,524192,526334,528391,1048574,3533906]:List ℕ) else if i=15 then ([32,1783,4112,8192,19531,228223,456448,528392,1052672,2097152,2104768,2499967,3928324,4999936]:List ℕ) else if i=16 then ([16,2056,4096,228224,264196,526336,1048576,1052384,1964162,2499968,4227134]:List ℕ) else []
  let D : Set ℕ := fun v => ∃i:ℕ, i<17 ∧ v∈bs i
  let W : Finset ℕ := ({2,3,5,7,11,13,17,19,29,31,47,59,67,107,233} : Finset ℕ)
  let V : Finset ℕ := ({991,1783} : Finset ℕ)
  let Z : Finset ℕ := ({16447,131071} : Finset ℕ)
  let β := fun p : ℕ => if p=3 then (2105344/1249983:ℚ) else
    if p=5 then (526336/416661:ℚ) else
    if p=7 then (500282786/435546875:ℚ) else
    if p=19 then (1315840/1249983:ℚ) else
    if p=31 then (100100991/96875000:ℚ) else
    if p=223 then (1750989751/1742187500:ℚ) else
    if p=991 then (100100991/100000000:ℚ) else
    if p=1783 then (250141393/250000000:ℚ) else
    if p=4111 then (1000273999/1000000000:ℚ) else
    if p=8191 then (3200196416/3199609375:ℚ) else
    if p=16381 then (50003069/50000000:ℚ) else
    if p=19531 then (1250048/1249983:ℚ) else
    if p=32887 then (1000030741/1000000000:ℚ) else
    if p=228223 then (250001179/250000000:ℚ) else
    if p=263167 then (500002067/500000000:ℚ) else
    if p=524287 then (250000799/250000000:ℚ) else
    if p=528391 then (500001113/500000000:ℚ) else
    if p=1048573 then (125000161/125000000:ℚ) else
    if p=2029567 then (1000000827/1000000000:ℚ) else
    if p=2113567 then (1000000807/1000000000:ℚ) else
    if p=2499967 then (1249984/1249983:ℚ) else
    if p=4074991 then (2037496/2037495:ℚ) else
    if p=4999933 then (2499967/2499966:ℚ) else
    if p<6000000 then 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  have tc : T⊆C := by dsimp only [T,C]; decide +kernel
  have edge0 : ∀r∈R, ∀v∈bs 0, v*r≤6000000 → v*r∈bs ((0*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class0 : ∀v∈bs 0, let p:=v-1; p∈C ∨ p<53565 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge1 : ∀r∈R, ∀v∈bs 1, v*r≤6000000 → v*r∈bs ((1*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class1 : ∀v∈bs 1, let p:=v-1; p∈C ∨ p<53565 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge2 : ∀r∈R, ∀v∈bs 2, v*r≤6000000 → v*r∈bs ((2*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class2 : ∀v∈bs 2, let p:=v-1; p∈C ∨ p<53565 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge3 : ∀r∈R, ∀v∈bs 3, v*r≤6000000 → v*r∈bs ((3*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class3 : ∀v∈bs 3, let p:=v-1; p∈C ∨ p<53565 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge4 : ∀r∈R, ∀v∈bs 4, v*r≤6000000 → v*r∈bs ((4*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class4 : ∀v∈bs 4, let p:=v-1; p∈C ∨ p<53565 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge5 : ∀r∈R, ∀v∈bs 5, v*r≤6000000 → v*r∈bs ((5*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class5 : ∀v∈bs 5, let p:=v-1; p∈C ∨ p<53565 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge6 : ∀r∈R, ∀v∈bs 6, v*r≤6000000 → v*r∈bs ((6*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class6 : ∀v∈bs 6, let p:=v-1; p∈C ∨ p<53565 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge7 : ∀r∈R, ∀v∈bs 7, v*r≤6000000 → v*r∈bs ((7*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class7 : ∀v∈bs 7, let p:=v-1; p∈C ∨ p<53565 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge8 : ∀r∈R, ∀v∈bs 8, v*r≤6000000 → v*r∈bs ((8*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class8 : ∀v∈bs 8, let p:=v-1; p∈C ∨ p<53565 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge9 : ∀r∈R, ∀v∈bs 9, v*r≤6000000 → v*r∈bs ((9*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class9 : ∀v∈bs 9, let p:=v-1; p∈C ∨ p<53565 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge10 : ∀r∈R, ∀v∈bs 10, v*r≤6000000 → v*r∈bs ((10*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class10 : ∀v∈bs 10, let p:=v-1; p∈C ∨ p<53565 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge11 : ∀r∈R, ∀v∈bs 11, v*r≤6000000 → v*r∈bs ((11*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class11 : ∀v∈bs 11, let p:=v-1; p∈C ∨ p<53565 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge12 : ∀r∈R, ∀v∈bs 12, v*r≤6000000 → v*r∈bs ((12*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class12 : ∀v∈bs 12, let p:=v-1; p∈C ∨ p<53565 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge13 : ∀r∈R, ∀v∈bs 13, v*r≤6000000 → v*r∈bs ((13*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class13 : ∀v∈bs 13, let p:=v-1; p∈C ∨ p<53565 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge14 : ∀r∈R, ∀v∈bs 14, v*r≤6000000 → v*r∈bs ((14*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class14 : ∀v∈bs 14, let p:=v-1; p∈C ∨ p<53565 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge15 : ∀r∈R, ∀v∈bs 15, v*r≤6000000 → v*r∈bs ((15*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class15 : ∀v∈bs 15, let p:=v-1; p∈C ∨ p<53565 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge16 : ∀r∈R, ∀v∈bs 16, v*r≤6000000 → v*r∈bs ((16*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class16 : ∀v∈bs 16, let p:=v-1; p∈C ∨ p<53565 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have cc : ∀v∈D, ∀r∈R, v*r≤6000000 → v*r∈D := by
    rintro v ⟨i,hi,hv⟩ r hr hle
    refine ⟨(i*r)%17,by omega,?_⟩
    interval_cases i <;> first | exact edge0 r hr v hv hle | exact edge1 r hr v hv hle | exact edge2 r hr v hv hle | exact edge3 r hr v hv hle | exact edge4 r hr v hv hle | exact edge5 r hr v hv hle | exact edge6 r hr v hv hle | exact edge7 r hr v hv hle | exact edge8 r hr v hv hle | exact edge9 r hr v hv hle | exact edge10 r hr v hv hle | exact edge11 r hr v hv hle | exact edge12 r hr v hv hle | exact edge13 r hr v hv hle | exact edge14 r hr v hv hle | exact edge15 r hr v hv hle | exact edge16 r hr v hv hle
  have classified : ∀v∈D, let p:=v-1; p∈C ∨ p<53565 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by
    rintro v ⟨i,hi,hv⟩
    interval_cases i <;> first | exact class0 v hv | exact class1 v hv | exact class2 v hv | exact class3 v hv | exact class4 v hv | exact class5 v hv | exact class6 v hv | exact class7 v hv | exact class8 v hv | exact class9 v hv | exact class10 v hv | exact class11 v hv | exact class12 v hv | exact class13 v hv | exact class14 v hv | exact class15 v hv | exact class16 v hv
  have cov := support_cover (M:=6000000) hP E T C R D Z W V core tc banned gap
    (by dsimp only [R]; decide +kernel) (by dsimp only [R]; decide +kernel)
    (by dsimp only [C,R,T]; decide +kernel) (by exact ⟨1,by decide,by dsimp only [bs]; decide +kernel⟩)
    cc (by dsimp only [V]; decide +kernel)
    classified
  apply finite_forest (M:=6000000) hP hzP ha he (by decide) E T C tc core β cov
  · dsimp only [C,β]; decide +kernel
  · intro p h low
    have gt (x : ℕ) (h : x<6000000) : ¬p=x := by omega
    dsimp only [β]
    simp only [if_neg (gt 3 (by decide)),if_neg (gt 5 (by decide)),if_neg (gt 7 (by decide)),if_neg (gt 19 (by decide)),if_neg (gt 31 (by decide)),if_neg (gt 223 (by decide)),if_neg (gt 991 (by decide)),if_neg (gt 1783 (by decide)),if_neg (gt 4111 (by decide)),if_neg (gt 8191 (by decide)),if_neg (gt 16381 (by decide)),if_neg (gt 19531 (by decide)),if_neg (gt 32887 (by decide)),if_neg (gt 228223 (by decide)),if_neg (gt 263167 (by decide)),if_neg (gt 524287 (by decide)),if_neg (gt 528391 (by decide)),if_neg (gt 1048573 (by decide)),if_neg (gt 2029567 (by decide)),if_neg (gt 2113567 (by decide)),if_neg (gt 2499967 (by decide)),if_neg (gt 4074991 (by decide)),if_neg (gt 4999933 (by decide)),if_neg (Nat.not_lt.mpr low)]
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [β]; decide +kernel
  · dsimp only [β]; decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem force_228223_or_263167_of_16381_no16447 {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P, p.Prime ∧ p≠2) (hzP : 257∉P)
    (ha : 24≤a) (he : 4≤e) (E:(2^a+1)*(1+257^e)*∏p∈P,(p+1)=2^(a+1)*257^e*∏p∈P,p)
    (core : ({3,5,7,19,31,223,991,1783,4111,8191,16381,19531,32887,131071} : Finset ℕ) ⊆ P) (gap : ∀p∈P, p∉({3,5,7,19,31,223,991,1783,4111,8191,16381,19531,32887,131071} : Finset ℕ) → 90584≤p)
    (banned : ∀p∈({16447,228223,263167} : Finset ℕ), p∉P) : False := by
  let T : Finset ℕ := ({3,5,7,19,31,223,991,1783,4111,8191,16381,19531,32887,131071} : Finset ℕ)
  let C : Finset ℕ := ({3,5,7,19,31,223,991,1783,4111,8191,16381,19531,32887,131071,524287,528391,1048573,2029567,2113567,2499967,4074991,4194271,4999933} : Finset ℕ)
  let R : Finset ℕ := ({2,257,991,1783,16381,19531,32887,131071,524287,528391,1048573,2029567,2113567,2499967,4074991,4194271,4999933} : Finset ℕ)
  let bs := fun i : ℕ => if i=0 then ([]:List ℕ) else if i=1 then ([1,256,14264,32896,65536,65774,131071,156248,1832924,3651584,4194292,4227136]:List ℕ) else if i=2 then ([2,257,512,28528,65792,131072,131548,262142,312496,3665848]:List ℕ) else if i=3 then ([3964,32762,509374,1014784,4209917]:List ℕ) else if i=4 then ([4,514,1024,57056,66049,131584,262144,263096,524284,624992,3179089]:List ℕ) else if i=5 then ([991,253696,2029567,2096768,2113564,4194296]:List ℕ) else if i=6 then ([7928,65524,1018748,2029568,4074991]:List ℕ) else if i=7 then ([31712,262096,524287,1766953,4074992]:List ℕ) else if i=8 then ([8,1028,2048,114112,132098,263168,524288,526192,982081,1048568,1249984,2113567]:List ℕ) else if i=9 then ([128,7132,16448,32768,32887,78124,916462,1825792,2097146,2113568,4210688]:List ℕ) else if i=10 then ([1982,16381,254687,507392,4059134,4193536,4227128]:List ℕ) else if i=11 then ([126848,1048384,1056782,2097148]:List ℕ) else if i=12 then ([15856,131048,2037496,4059136,4999933]:List ℕ) else if i=13 then ([64,3566,8224,16384,39062,458231,912896,1048573,1056784,2105344,4194304,4209536,4999934,5019467]:List ℕ) else if i=14 then ([63424,524192,528391,1048574,3533906,4194271]:List ℕ) else if i=15 then ([32,1783,4112,8192,19531,456448,528392,1052672,2097152,2104768,2499967,3928324,4194272,4999936]:List ℕ) else if i=16 then ([16,2056,4096,228224,264196,526336,1048576,1052384,1964162,2097136,2499968,4227134]:List ℕ) else []
  let D : Set ℕ := fun v => ∃i:ℕ, i<17 ∧ v∈bs i
  let W : Finset ℕ := ({2,3,5,7,11,13,17,19,29,31,47,59,67,107,233} : Finset ℕ)
  let V : Finset ℕ := ({991,1783} : Finset ℕ)
  let Z : Finset ℕ := ({16447,228223,263167} : Finset ℕ)
  let β := fun p : ℕ => if p=3 then (2105344/1249983:ℚ) else
    if p=5 then (526336/416661:ℚ) else
    if p=7 then (1000561187/871093750:ℚ) else
    if p=19 then (1315840/1249983:ℚ) else
    if p=31 then (100100991/96875000:ℚ) else
    if p=223 then (7003928309/6968750000:ℚ) else
    if p=991 then (100100991/100000000:ℚ) else
    if p=1783 then (1000561187/1000000000:ℚ) else
    if p=4111 then (1000273999/1000000000:ℚ) else
    if p=8191 then (3200196416/3199609375:ℚ) else
    if p=16381 then (50003069/50000000:ℚ) else
    if p=19531 then (1250048/1249983:ℚ) else
    if p=32887 then (1000030741/1000000000:ℚ) else
    if p=131071 then (2097152/2097135:ℚ) else
    if p=524287 then (250000799/250000000:ℚ) else
    if p=528391 then (500001113/500000000:ℚ) else
    if p=1048573 then (125000161/125000000:ℚ) else
    if p=2029567 then (1000000827/1000000000:ℚ) else
    if p=2113567 then (1000000807/1000000000:ℚ) else
    if p=2499967 then (1249984/1249983:ℚ) else
    if p=4074991 then (2037496/2037495:ℚ) else
    if p=4194271 then (2097136/2097135:ℚ) else
    if p=4999933 then (2499967/2499966:ℚ) else
    if p<6000000 then 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  have tc : T⊆C := by dsimp only [T,C]; decide +kernel
  have edge0 : ∀r∈R, ∀v∈bs 0, v*r≤6000000 → v*r∈bs ((0*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class0 : ∀v∈bs 0, let p:=v-1; p∈C ∨ p<90584 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge1 : ∀r∈R, ∀v∈bs 1, v*r≤6000000 → v*r∈bs ((1*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class1 : ∀v∈bs 1, let p:=v-1; p∈C ∨ p<90584 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge2 : ∀r∈R, ∀v∈bs 2, v*r≤6000000 → v*r∈bs ((2*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class2 : ∀v∈bs 2, let p:=v-1; p∈C ∨ p<90584 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge3 : ∀r∈R, ∀v∈bs 3, v*r≤6000000 → v*r∈bs ((3*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class3 : ∀v∈bs 3, let p:=v-1; p∈C ∨ p<90584 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge4 : ∀r∈R, ∀v∈bs 4, v*r≤6000000 → v*r∈bs ((4*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class4 : ∀v∈bs 4, let p:=v-1; p∈C ∨ p<90584 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge5 : ∀r∈R, ∀v∈bs 5, v*r≤6000000 → v*r∈bs ((5*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class5 : ∀v∈bs 5, let p:=v-1; p∈C ∨ p<90584 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge6 : ∀r∈R, ∀v∈bs 6, v*r≤6000000 → v*r∈bs ((6*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class6 : ∀v∈bs 6, let p:=v-1; p∈C ∨ p<90584 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge7 : ∀r∈R, ∀v∈bs 7, v*r≤6000000 → v*r∈bs ((7*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class7 : ∀v∈bs 7, let p:=v-1; p∈C ∨ p<90584 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge8 : ∀r∈R, ∀v∈bs 8, v*r≤6000000 → v*r∈bs ((8*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class8 : ∀v∈bs 8, let p:=v-1; p∈C ∨ p<90584 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge9 : ∀r∈R, ∀v∈bs 9, v*r≤6000000 → v*r∈bs ((9*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class9 : ∀v∈bs 9, let p:=v-1; p∈C ∨ p<90584 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge10 : ∀r∈R, ∀v∈bs 10, v*r≤6000000 → v*r∈bs ((10*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class10 : ∀v∈bs 10, let p:=v-1; p∈C ∨ p<90584 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge11 : ∀r∈R, ∀v∈bs 11, v*r≤6000000 → v*r∈bs ((11*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class11 : ∀v∈bs 11, let p:=v-1; p∈C ∨ p<90584 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge12 : ∀r∈R, ∀v∈bs 12, v*r≤6000000 → v*r∈bs ((12*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class12 : ∀v∈bs 12, let p:=v-1; p∈C ∨ p<90584 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge13 : ∀r∈R, ∀v∈bs 13, v*r≤6000000 → v*r∈bs ((13*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class13 : ∀v∈bs 13, let p:=v-1; p∈C ∨ p<90584 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge14 : ∀r∈R, ∀v∈bs 14, v*r≤6000000 → v*r∈bs ((14*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class14 : ∀v∈bs 14, let p:=v-1; p∈C ∨ p<90584 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge15 : ∀r∈R, ∀v∈bs 15, v*r≤6000000 → v*r∈bs ((15*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class15 : ∀v∈bs 15, let p:=v-1; p∈C ∨ p<90584 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge16 : ∀r∈R, ∀v∈bs 16, v*r≤6000000 → v*r∈bs ((16*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class16 : ∀v∈bs 16, let p:=v-1; p∈C ∨ p<90584 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have cc : ∀v∈D, ∀r∈R, v*r≤6000000 → v*r∈D := by
    rintro v ⟨i,hi,hv⟩ r hr hle
    refine ⟨(i*r)%17,by omega,?_⟩
    interval_cases i <;> first | exact edge0 r hr v hv hle | exact edge1 r hr v hv hle | exact edge2 r hr v hv hle | exact edge3 r hr v hv hle | exact edge4 r hr v hv hle | exact edge5 r hr v hv hle | exact edge6 r hr v hv hle | exact edge7 r hr v hv hle | exact edge8 r hr v hv hle | exact edge9 r hr v hv hle | exact edge10 r hr v hv hle | exact edge11 r hr v hv hle | exact edge12 r hr v hv hle | exact edge13 r hr v hv hle | exact edge14 r hr v hv hle | exact edge15 r hr v hv hle | exact edge16 r hr v hv hle
  have classified : ∀v∈D, let p:=v-1; p∈C ∨ p<90584 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by
    rintro v ⟨i,hi,hv⟩
    interval_cases i <;> first | exact class0 v hv | exact class1 v hv | exact class2 v hv | exact class3 v hv | exact class4 v hv | exact class5 v hv | exact class6 v hv | exact class7 v hv | exact class8 v hv | exact class9 v hv | exact class10 v hv | exact class11 v hv | exact class12 v hv | exact class13 v hv | exact class14 v hv | exact class15 v hv | exact class16 v hv
  have cov := support_cover (M:=6000000) hP E T C R D Z W V core tc banned gap
    (by dsimp only [R]; decide +kernel) (by dsimp only [R]; decide +kernel)
    (by dsimp only [C,R,T]; decide +kernel) (by exact ⟨1,by decide,by dsimp only [bs]; decide +kernel⟩)
    cc (by dsimp only [V]; decide +kernel)
    classified
  apply finite_forest (M:=6000000) hP hzP ha he (by decide) E T C tc core β cov
  · dsimp only [C,β]; decide +kernel
  · intro p h low
    have gt (x : ℕ) (h : x<6000000) : ¬p=x := by omega
    dsimp only [β]
    simp only [if_neg (gt 3 (by decide)),if_neg (gt 5 (by decide)),if_neg (gt 7 (by decide)),if_neg (gt 19 (by decide)),if_neg (gt 31 (by decide)),if_neg (gt 223 (by decide)),if_neg (gt 991 (by decide)),if_neg (gt 1783 (by decide)),if_neg (gt 4111 (by decide)),if_neg (gt 8191 (by decide)),if_neg (gt 16381 (by decide)),if_neg (gt 19531 (by decide)),if_neg (gt 32887 (by decide)),if_neg (gt 131071 (by decide)),if_neg (gt 524287 (by decide)),if_neg (gt 528391 (by decide)),if_neg (gt 1048573 (by decide)),if_neg (gt 2029567 (by decide)),if_neg (gt 2113567 (by decide)),if_neg (gt 2499967 (by decide)),if_neg (gt 4074991 (by decide)),if_neg (gt 4194271 (by decide)),if_neg (gt 4999933 (by decide)),if_neg (Nat.not_lt.mpr low)]
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [β]; decide +kernel
  · dsimp only [β]; decide +kernel

private theorem iter_sq_mod (q x : ℕ) : ∀ k : ℕ,
    Nat.iterate (fun y => y * y % q) k (x % q) = x ^ (2 ^ k) % q := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← Nat.mul_mod, ← pow_add,
      show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by ring]

private theorem iter_mul_mod (q b : ℕ) : ∀ d : ℕ,
    Nat.iterate (fun y => y * b % q) d (1 % q) = b ^ d % q := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, Nat.mul_mod (b ^ d % q), Nat.mod_mod, ← Nat.mul_mod,
      ← pow_succ]

private theorem pow_odd_mod_sub_one {q x m : ℕ} (hq : 1 < q) (hm : x ^ m % q = q - 1) :
    ∀ t : ℕ, x ^ (m * (2 * t + 1)) % q = q - 1 := by
  have hsq : ((q - 1) * (q - 1)) % q = 1 % q := by
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
    have h1 : (q' + 2 - 1) * (q' + 2 - 1) = q' * (q' + 2) + 1 := by
      rw [show q' + 2 - 1 = q' + 1 by omega]; ring
    rw [h1, Nat.mul_add_mod_self_right]
  intro t
  induction t with
  | zero => simpa using hm
  | succ t ih =>
    have hexp : m * (2 * (t + 1) + 1) = m * (2 * t + 1) + m + m := by ring
    rw [hexp, pow_add, pow_add, Nat.mul_mod, Nat.mul_mod (x ^ (m * (2 * t + 1))), ih, hm]
    rw [hsq, Nat.mul_mod (1 % q), Nat.mod_mod, ← Nat.mul_mod, one_mul,
      Nat.mod_eq_of_lt (by omega)]

private theorem dvd_one_add_pow_odd {q x m t : ℕ} (hq : 1 < q) (hm : x ^ m % q = q - 1) :
    q ∣ 1 + x ^ (m * (2 * t + 1)) := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, pow_odd_mod_sub_one hq hm t, Nat.mod_eq_of_lt hq,
    show 1 + (q - 1) = q by omega, Nat.mod_self]

private theorem mem_P_of_dvd_rhs {a e q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq257 : q ≠ 257)
    (hd : q ∣ 2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p) : q ∈ P := by
  rcases hq.dvd_mul.mp hd with h1 | hprod
  · rcases hq.dvd_mul.mp h1 with h2 | h257
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)) hq2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h257)) hq257
  · obtain ⟨p, hp, hqp⟩ := hq.prime.exists_mem_finset_dvd hprod
    exact ((Nat.prime_dvd_prime_iff_eq hq (hP p hp).1).mp hqp) ▸ hp

private theorem forbid_e_bit {a e k q : ℕ} {P C0 : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hcov : ∀ p ∈ P, p < 1000000 → p ∈ C0)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq257 : q ≠ 257) (hqlt : q < 1000000) (hqC : q ∉ C0)
    (hmod : Nat.iterate (fun y => y * y % q) k (257 % q) = q - 1) :
    e % (2 * 2 ^ k) ≠ 2 ^ k := by
  intro he
  have hpow : 257 ^ (2 ^ k) % q = q - 1 := (iter_sq_mod q 257 k).symm.trans hmod
  have heq : e = 2 ^ k * (2 * (e / (2 * 2 ^ k)) + 1) := by
    have hdiv := Nat.div_add_mod e (2 * 2 ^ k)
    rw [he] at hdiv
    linarith
  have hd : q ∣ 1 + 257 ^ e := heq ▸ dvd_one_add_pow_odd hq.one_lt hpow
  have hdr : q ∣ 2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p := by
    rw [← E]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
  exact hqC (hcov q (mem_P_of_dvd_rhs hP hq hq2 hq257 hdr) hqlt)

set_option maxHeartbeats 2000000 in
private theorem e_upgrade {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hcov : ∀ p ∈ P, p < 1000000 → p ∈ ({3,5,7,19,31,223,991,1783,4111,8191,8221,16381,16447,19531,32887,37657,131071,156217,228223,262111,263071,263167,312397,524221,524287,528391,622477}:Finset ℕ))
    (he32 : e % 32 = 0) :
    e % 1024 = 0 ∧ ∀ k ∈ ({11,12,14,16}:Finset ℕ), e % (2 * 2 ^ k) ≠ 2 ^ k := by
  have hk5 := forbid_e_bit (k := 5) (q := 65537) hP E hcov (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have hk6 := forbid_e_bit (k := 6) (q := 769) hP E hcov (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have hk7 := forbid_e_bit (k := 7) (q := 7681) hP E hcov (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have hk8 := forbid_e_bit (k := 8) (q := 25601) hP E hcov (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have hk9 := forbid_e_bit (k := 9) (q := 40961) hP E hcov (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have hk11 := forbid_e_bit (k := 11) (q := 114689) hP E hcov (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have hk12 := forbid_e_bit (k := 12) (q := 319489) hP E hcov (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have hk14 := forbid_e_bit (k := 14) (q := 163841) hP E hcov (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have hk16 := forbid_e_bit (k := 16) (q := 786433) hP E hcov (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  refine ⟨by omega, ?_⟩
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> assumption

private theorem forbid_a_divisor {a e d q : ℕ} {P C0 : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hcov : ∀ p ∈ P, p < 1000000 → p ∈ C0)
    (ha : a % 16 = 8) (hd_odd : d % 2 = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq257 : q ≠ 257) (hqlt : q < 1000000) (hqC : q ∉ C0)
    (hmod : Nat.iterate (fun y => y * 256 % q) d (1 % q) = q - 1) :
    ¬ d ∣ a := by
  intro hda
  have hpow : 256 ^ d % q = q - 1 := (iter_mul_mod q 256 d).symm.trans hmod
  have hu : d ∣ a / 8 := by
    have hcop : Nat.Coprime d 8 := by
      have h2 : Nat.Coprime d 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hd_odd)
      exact h2.pow_right 3
    have : d ∣ 8 * (a / 8) := by rwa [show 8 * (a / 8) = a by omega]
    exact hcop.dvd_of_dvd_mul_left this
  obtain ⟨m, hm⟩ := hu
  have hm_odd : m % 2 = 1 := by
    have hu_odd : (a / 8) % 2 = 1 := by omega
    rw [hm, Nat.mul_mod, hd_odd, one_mul, Nat.mod_mod] at hu_odd
    exact hu_odd
  have hm2 : m = 2 * (m / 2) + 1 := by omega
  have ha8 : a = 8 * (a / 8) := by omega
  have heq : a = 8 * (d * (2 * (m / 2) + 1)) := by rw [ha8, hm]; congr 2
  have hdvd : q ∣ 2 ^ a + 1 := by
    rw [heq, pow_mul, show (2 : ℕ) ^ 8 = 256 by decide, add_comm]
    exact dvd_one_add_pow_odd hq.one_lt hpow
  have hdr : q ∣ 2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p := by
    rw [← E]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
  exact hqC (hcov q (mem_P_of_dvd_rhs hP hq hq2 hq257 hdr) hqlt)

set_option maxHeartbeats 2000000 in
private theorem a_divisors_upgrade {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hcov : ∀ p ∈ P, p < 1000000 → p ∈ ({3,5,7,19,31,223,991,1783,4111,8191,8221,16381,16447,19531,32887,37657,131071,156217,228223,262111,263071,263167,312397,524221,524287,528391,622477}:Finset ℕ))
    (ha : a % 16 = 8)
    (old : ∀ d ∈ ({3,7,29,31,37,43,53,67,103,113}:Finset ℕ), ¬ d ∣ a) :
    ∀ d ∈ ({3,7,11,17,19,29,31,37,43,53,67,89,97,101,103,113,163,173,191,193}:Finset ℕ), ¬ d ∣ a := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact old 3 (by decide)
  · exact old 7 (by decide)
  · exact forbid_a_divisor (d := 11) (q := 229153) hP E hcov ha (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid_a_divisor (d := 17) (q := 383521) hP E hcov ha (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid_a_divisor (d := 19) (q := 27361) hP E hcov ha (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact old 29 (by decide)
  · exact old 31 (by decide)
  · exact old 37 (by decide)
  · exact old 43 (by decide)
  · exact old 53 (by decide)
  · exact old 67 (by decide)
  · exact forbid_a_divisor (d := 89) (q := 290497) hP E hcov ha (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid_a_divisor (d := 97) (q := 782209) hP E hcov ha (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid_a_divisor (d := 101) (q := 203617) hP E hcov ha (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact old 103 (by decide)
  · exact old 113 (by decide)
  · exact forbid_a_divisor (d := 163) (q := 41729) hP E hcov ha (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid_a_divisor (d := 173) (q := 166081) hP E hcov ha (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid_a_divisor (d := 191) (q := 6113) hP E hcov ha (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid_a_divisor (d := 193) (q := 37057) hP E hcov ha (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem negative_window_tight {s : ℕ} (odd : Odd s) (neg : ArithmeticFunction.moebius s = -1) :
    let X := ((Polynomial.cyclotomic s ℤ).eval (-256)).natAbs
    (9961087 / 10000000 : ℚ) * (2 : ℚ) ^ (8 * s.totient) < X ∧
      (X : ℚ) < (9961092 / 10000000 : ℚ) * (2 : ℚ) ^ (8 * s.totient) := by
  classical
  intro X
  let B : ℕ := 256
  let b : ℚ := 256
  let M : ℕ := 256 ^ s.totient
  have b8 : 8 ≤ B := by decide
  let G := fun d : ℕ => 1 + 1 / b ^ d
  let E := s.divisors.erase 1
  let H := (b ^ 3 + 1) / (b ^ 3 - 2)
  have bp : (8 : ℚ) ≤ b := by norm_num [b]
  have hpos : 0 < H := by
    apply div_pos (by positivity)
    nlinarith only [bp, show 0 ≤ (b - 8) ^ 3 by positivity, show 0 ≤ (b - 8) ^ 2 by positivity]
  have gge (d : ℕ) : 1 ≤ G d := le_add_of_nonneg_right (by positivity : (0 : ℚ) ≤ 1 / b ^ d)
  have gpo (d : ℕ) : 0 < G d := zero_lt_one.trans_le (gge d)
  have all (d : ℕ) (hd : d ∈ E) : 3 ≤ d := by
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hd
    have od := odd.of_dvd_nat (Nat.dvd_of_mem_divisors mem)
    obtain ⟨t, e⟩ := od
    omega
  have above : (∏ d ∈ E, G d) ≤ H := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers.product_tail B b8 E all
  have lower : H⁻¹ ≤ (∏ d ∈ E, G d)⁻¹ :=
    (inv_le_inv₀ hpos (Finset.prod_pos (fun d _ => gpo d))).mpr above
  have squeeze (d : ℕ) :
      (G d)⁻¹ ≤ (G d) ^ (ArithmeticFunction.moebius (s / d)) ∧
      (G d) ^ (ArithmeticFunction.moebius (s / d)) ≤ G d := by
    have gg := gge d
    have below : (G d)⁻¹ ≤ 1 := (inv_le_one₀ (gpo d)).mpr gg
    by_cases nz : ArithmeticFunction.moebius (s / d) = 0
    · rw [nz, zpow_zero]; exact ⟨below, gg⟩
    rcases (ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp nz) with e | e
    · rw [e, zpow_one]; exact ⟨below.trans gg, le_rfl⟩
    · rw [e, zpow_neg_one]; exact ⟨le_rfl, below.trans gg⟩
  let V := ∏ d ∈ E, (G d) ^ (ArithmeticFunction.moebius (s / d))
  have bounds : H⁻¹ ≤ V ∧ V ≤ H := by
    constructor
    · apply lower.trans
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_le_prod (fun d _ => (inv_pos.mpr (gpo d)).le) (fun d _ => (squeeze d).1)
    · exact (Finset.prod_le_prod (fun d _ => (zpow_pos (gpo d) _).le) (fun d _ => (squeeze d).2)).trans above
  have expression : (X : ℚ) / (M : ℚ) = (1 + 1 / b) ^ (ArithmeticFunction.moebius s) * V := by
    have t := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers.normalized_cyclotomic b8 odd
    rw [← Finset.mul_prod_erase s.divisors _ (Nat.one_mem_divisors.mpr odd.pos.ne')] at t
    change (X : ℚ) / b ^ s.totient = (1 + 1 / b ^ 1) ^ (ArithmeticFunction.moebius (s / 1)) * V at t
    simpa only [M, b, Nat.cast_pow, Nat.cast_ofNat, pow_one, Nat.div_one] using t
  rw [neg, zpow_neg_one] at expression
  have l : (9961087 / 10000000 : ℚ) < (1 + 1 / b)⁻¹ * H⁻¹ := by norm_num [b, H]
  have u : (1 + 1 / b)⁻¹ * H < (9961092 / 10000000 : ℚ) := by norm_num [b, H]
  have p : 0 < (1 + 1 / b)⁻¹ := by positivity
  have ll := l.trans_le (mul_le_mul_of_nonneg_left bounds.1 p.le)
  have uu := (mul_le_mul_of_nonneg_left bounds.2 p.le).trans_lt u
  rw [← expression] at ll uu
  have Mp : (0 : ℚ) < M := by dsimp [M]; positivity
  have q : (M : ℚ) = (2 : ℚ) ^ (8 * s.totient) := by
    simp only [M, Nat.cast_pow, Nat.cast_ofNat, pow_mul]; norm_num
  exact ⟨q ▸ (lt_div_iff₀ Mp).mp ll, q ▸ (div_lt_iff₀ Mp).mp uu⟩

private theorem mulStep_sound {B L U E L' U' E' : ℕ} {q q' : ℚ} (hB : 0 < B)
    (h1 : (L : ℚ) / B ≤ q / 2 ^ E) (h2 : q / 2 ^ E ≤ (U : ℚ) / B)
    (h1' : (L' : ℚ) / B ≤ q' / 2 ^ E') (h2' : q' / 2 ^ E' ≤ (U' : ℚ) / B) :
    let L1 := (L * L') / B
    let U1 := (U * U' + B - 1) / B
    let E1 := E + E'
    let res := if 2 * B ≤ L1 then (L1 / 2, (U1 + 1) / 2, E1 + 1) else (L1, U1, E1)
    (res.1 : ℚ) / B ≤ (q * q') / 2 ^ res.2.2 ∧ (q * q') / 2 ^ res.2.2 ≤ (res.2.1 : ℚ) / B := by
  have hBq : (0 : ℚ) < B := by exact_mod_cast hB
  have hq0 : 0 ≤ q / 2 ^ E := le_trans (by positivity) h1
  have hq0' : 0 ≤ q' / 2 ^ E' := le_trans (by positivity) h1'
  have hmul1 : ((L : ℚ) / B) * ((L' : ℚ) / B) ≤ (q * q') / 2 ^ (E + E') := by
    rw [pow_add, ← div_mul_div_comm]
    exact mul_le_mul h1 h1' (by positivity) hq0
  have hmul2 : (q * q') / 2 ^ (E + E') ≤ ((U : ℚ) / B) * ((U' : ℚ) / B) := by
    rw [pow_add, ← div_mul_div_comm]
    exact mul_le_mul h2 h2' hq0' (by positivity)
  have hL1_nat : ((L * L') / B) * B ≤ L * L' := Nat.div_mul_le_self (L * L') B
  have hU1_nat : U * U' ≤ ((U * U' + B - 1) / B) * B := by
    have hdiv := Nat.div_add_mod (U * U' + B - 1) B
    have hmod := Nat.mod_lt (U * U' + B - 1) hB
    have hmul_comm : B * ((U * U' + B - 1) / B) = ((U * U' + B - 1) / B) * B := mul_comm _ _
    omega
  have hL1 : (((L * L') / B : ℕ) : ℚ) / B ≤ ((L : ℚ) / B) * ((L' : ℚ) / B) := by
    rw [div_mul_div_comm, div_le_div_iff₀ hBq (mul_pos hBq hBq)]
    have hc : ((((L * L') / B : ℕ) * B : ℕ) : ℚ) ≤ ((L * L' : ℕ) : ℚ) := by exact_mod_cast hL1_nat
    push_cast at hc
    nlinarith
  have hU1 : ((U : ℚ) / B) * ((U' : ℚ) / B) ≤ (((U * U' + B - 1) / B : ℕ) : ℚ) / B := by
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hBq hBq) hBq]
    have hc : ((U * U' : ℕ) : ℚ) ≤ ((((U * U' + B - 1) / B : ℕ) * B : ℕ) : ℚ) := by exact_mod_cast hU1_nat
    push_cast at hc
    nlinarith
  have hbase1 : (((L * L') / B : ℕ) : ℚ) / B ≤ (q * q') / 2 ^ (E + E') := hL1.trans hmul1
  have hbase2 : (q * q') / 2 ^ (E + E') ≤ (((U * U' + B - 1) / B : ℕ) : ℚ) / B := hmul2.trans hU1
  dsimp only
  split_ifs with hge
  · dsimp only
    constructor
    · have h2L : (((L * L') / B) / 2) * 2 ≤ (L * L') / B := Nat.div_mul_le_self _ 2
      have h2Lq : (((((L * L') / B) / 2 : ℕ) : ℚ) * 2) ≤ (((L * L') / B : ℕ) : ℚ) := by exact_mod_cast h2L
      rw [pow_succ, ← div_div]
      have : ((((L * L') / B) / 2 : ℕ) : ℚ) / B ≤ ((((L * L') / B : ℕ) : ℚ) / B) / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 2), div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right h2Lq hBq.le
      exact this.trans (div_le_div_of_nonneg_right hbase1 (by norm_num))
    · have h2U : (U * U' + B - 1) / B ≤ (((U * U' + B - 1) / B + 1) / 2) * 2 := by omega
      have h2Uq : (((U * U' + B - 1) / B : ℕ) : ℚ) ≤ (((((U * U' + B - 1) / B + 1) / 2 : ℕ) : ℚ) * 2) := by
        exact_mod_cast h2U
      rw [pow_succ, ← div_div]
      have : ((((U * U' + B - 1) / B : ℕ) : ℚ) / B) / 2 ≤ ((((U * U' + B - 1) / B + 1) / 2 : ℕ) : ℚ) / B := by
        rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 2), div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right h2Uq hBq.le
      exact (div_le_div_of_nonneg_right hbase2 (by norm_num)).trans this
  · exact ⟨hbase1, hbase2⟩

private theorem evalBits_sound (B : ℕ) (hB : 0 < B) :
    ∀ (tbl : List (ℕ × ℕ × ℕ)) (c : ℕ) (q : ℚ) (st : ℕ × ℕ × ℕ) (acc : ℚ),
    ((st.1 : ℚ) / B ≤ acc / 2 ^ st.2.2 ∧ acc / 2 ^ st.2.2 ≤ (st.2.1 : ℚ) / B) →
    (∀ i : Fin tbl.length,
      ((tbl[i].1 : ℚ) / B ≤ q ^ (2 ^ i.val) / 2 ^ tbl[i].2.2 ∧
       q ^ (2 ^ i.val) / 2 ^ tbl[i].2.2 ≤ (tbl[i].2.1 : ℚ) / B)) →
    c < 2 ^ tbl.length →
    let res := (tbl.foldl (fun (p : (ℕ × ℕ × ℕ) × ℕ) (ent : ℕ × ℕ × ℕ) =>
      let st' := if p.2 % 2 = 1 then
        let L1 := (p.1.1 * ent.1) / B
        let U1 := (p.1.2.1 * ent.2.1 + B - 1) / B
        let E1 := p.1.2.2 + ent.2.2
        if 2 * B ≤ L1 then (L1 / 2, (U1 + 1) / 2, E1 + 1) else (L1, U1, E1)
      else p.1
      (st', p.2 / 2)) (st, c)).1
    (res.1 : ℚ) / B ≤ (acc * q ^ c) / 2 ^ res.2.2 ∧
    (acc * q ^ c) / 2 ^ res.2.2 ≤ (res.2.1 : ℚ) / B := by
  intro tbl
  induction tbl with
  | nil =>
    intro c q st acc hst _ hc
    have hc0 : c = 0 := by simpa using hc
    subst hc0
    simpa using hst
  | cons ent rest ih =>
    intro c q st acc hst htbl hc
    simp only [List.foldl_cons]
    have h0 := htbl ⟨0, by simp⟩
    simp only [Fin.getElem_fin, List.getElem_cons_zero, pow_zero, pow_one] at h0
    have hrest : ∀ i : Fin rest.length,
        ((rest[i].1 : ℚ) / B ≤ (q ^ 2) ^ (2 ^ i.val) / 2 ^ rest[i].2.2 ∧
         (q ^ 2) ^ (2 ^ i.val) / 2 ^ rest[i].2.2 ≤ (rest[i].2.1 : ℚ) / B) := by
      intro i
      have hi := htbl ⟨i.val + 1, by simp [i.isLt]⟩
      simp only [Fin.getElem_fin, List.getElem_cons_succ] at hi
      rw [← pow_mul, show 2 * 2 ^ i.val = 2 ^ (i.val + 1) by ring]
      exact hi
    have hc' : c / 2 < 2 ^ rest.length := by
      simp only [List.length_cons, pow_succ] at hc
      omega
    by_cases hodd : c % 2 = 1
    · have hstep := mulStep_sound hB hst.1 hst.2 h0.1 h0.2
      have hrec := ih (c / 2) (q ^ 2) _ (acc * q) hstep hrest hc'
      have hpow : acc * q ^ c = acc * q * (q ^ 2) ^ (c / 2) := by
        rw [← pow_mul, mul_assoc, ← pow_succ']
        congr 2; omega
      rw [if_pos hodd]
      simpa only [hpow] using hrec
    · have hrec := ih (c / 2) (q ^ 2) st acc hst hrest hc'
      have hpow : acc * q ^ c = acc * (q ^ 2) ^ (c / 2) := by
        rw [← pow_mul]
        congr 2; omega
      rw [if_neg hodd]
      simpa only [hpow] using hrec

private theorem sqTable_sound (B : ℕ) (hB : 0 < B) (q : ℚ) (tbl : List (ℕ × ℕ × ℕ))
    (hne : 0 < tbl.length)
    (h0 : ((tbl[0].1 : ℚ) / B ≤ q / 2 ^ tbl[0].2.2 ∧ q / 2 ^ tbl[0].2.2 ≤ (tbl[0].2.1 : ℚ) / B))
    (hrec : ∀ i : Fin (tbl.length - 1),
      let e := tbl[i.val]'(by omega)
      let L1 := (e.1 * e.1) / B
      let U1 := (e.2.1 * e.2.1 + B - 1) / B
      let E1 := e.2.2 + e.2.2
      tbl[i.val + 1]'(by omega) = if 2 * B ≤ L1 then (L1 / 2, (U1 + 1) / 2, E1 + 1) else (L1, U1, E1)) :
    ∀ i : Fin tbl.length,
      ((tbl[i].1 : ℚ) / B ≤ q ^ (2 ^ i.val) / 2 ^ tbl[i].2.2 ∧
       q ^ (2 ^ i.val) / 2 ^ tbl[i].2.2 ≤ (tbl[i].2.1 : ℚ) / B) := by
  intro ⟨k, hk⟩
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have hk' : k < tbl.length := by omega
    have ihk := ih hk'
    have hstep := mulStep_sound hB ihk.1 ihk.2 ihk.1 ihk.2
    rw [← pow_add, show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by ring] at hstep
    have heq := hrec ⟨k, by omega⟩
    dsimp only at heq hstep ⊢
    rw [Fin.getElem_fin, heq]
    exact hstep

private theorem cmp_upper_of_nat {B U E den Lnum j : ℕ} {q : ℚ} (hB : 0 < B) (hden : 0 < den)
    (hq : q / 2 ^ E ≤ (U : ℚ) / B)
    (hnat : if E ≤ j then U * den ≤ Lnum * B * 2 ^ (j - E) else U * den * 2 ^ (E - j) ≤ Lnum * B) :
    q ≤ (Lnum : ℚ) / den * (2 : ℚ) ^ j := by
  have hBq : (0 : ℚ) < B := by exact_mod_cast hB
  have hdenq : (0 : ℚ) < den := by exact_mod_cast hden
  have hq' : q ≤ (U : ℚ) / B * (2 : ℚ) ^ E := (div_le_iff₀ (by positivity)).mp hq
  apply hq'.trans
  split_ifs at hnat with hle
  · have hc : ((U * den : ℕ) : ℚ) ≤ ((Lnum * B * 2 ^ (j - E) : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast at hc
    have hpow : (2 : ℚ) ^ j = (2 : ℚ) ^ E * (2 : ℚ) ^ (j - E) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hpow]
    have : (U : ℚ) / B ≤ (Lnum : ℚ) / den * (2 : ℚ) ^ (j - E) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hBq hdenq]
      linarith
    have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ E)
    linarith
  · have hlt : j ≤ E := by omega
    have hc : ((U * den * 2 ^ (E - j) : ℕ) : ℚ) ≤ ((Lnum * B : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast at hc
    have hpow : (2 : ℚ) ^ E = (2 : ℚ) ^ j * (2 : ℚ) ^ (E - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hlt]
    rw [hpow]
    have : (U : ℚ) / B * (2 : ℚ) ^ (E - j) ≤ (Lnum : ℚ) / den := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hBq hdenq]
      linarith
    have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ j)
    linarith

private theorem cmp_lower_of_nat {B L E den Unum j : ℕ} {q : ℚ} (hB : 0 < B) (hden : 0 < den)
    (hq : (L : ℚ) / B ≤ q / 2 ^ E)
    (hnat : if E ≤ j then Unum * B * 2 ^ (j - E) ≤ L * den else Unum * B ≤ L * den * 2 ^ (E - j)) :
    (Unum : ℚ) / den * (2 : ℚ) ^ j ≤ q := by
  have hBq : (0 : ℚ) < B := by exact_mod_cast hB
  have hdenq : (0 : ℚ) < den := by exact_mod_cast hden
  have hq' : (L : ℚ) / B * (2 : ℚ) ^ E ≤ q := (le_div_iff₀ (by positivity)).mp hq
  refine le_trans ?_ hq'
  split_ifs at hnat with hle
  · have hc : ((Unum * B * 2 ^ (j - E) : ℕ) : ℚ) ≤ ((L * den : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast at hc
    have hpow : (2 : ℚ) ^ j = (2 : ℚ) ^ E * (2 : ℚ) ^ (j - E) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hpow]
    have : (Unum : ℚ) / den * (2 : ℚ) ^ (j - E) ≤ (L : ℚ) / B := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hdenq hBq]
      linarith
    have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ E)
    linarith
  · have hlt : j ≤ E := by omega
    have hc : ((Unum * B : ℕ) : ℚ) ≤ ((L * den * 2 ^ (E - j) : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast at hc
    have hpow : (2 : ℚ) ^ E = (2 : ℚ) ^ j * (2 : ℚ) ^ (E - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hlt]
    rw [hpow]
    have : (Unum : ℚ) / den ≤ (L : ℚ) / B * (2 : ℚ) ^ (E - j) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hdenq hBq]
      linarith
    have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ j)
    linarith

private theorem gap_fixed_point {Lnum Unum den max_j c_target h m c : ℕ}
    (B : ℕ) (tbl : List (ℕ × ℕ × ℕ)) (ks : List ℕ)
    (hB : 0 < B) (hden : 0 < den) (hU : Unum < den) (hmax : 1 ≤ max_j)
    (htbl_len : tbl.length = 17)
    (h0 : tbl[0]'(by omega) = (257 * 2 ^ 72, 257 * 2 ^ 72, 0))
    (hBval : B = 2 ^ 80)
    (htbl_rec : ∀ i : Fin (tbl.length - 1),
      let e := tbl[i.val]'(by omega)
      let L1 := (e.1 * e.1) / B
      let U1 := (e.2.1 * e.2.1 + B - 1) / B
      let E1 := e.2.2 + e.2.2
      tbl[i.val + 1]'(by omega) = if 2 * B ≤ L1 then (L1 / 2, (U1 + 1) / 2, E1 + 1) else (L1, U1, E1))
    (hc_lt : c_target < 2 ^ 17)
    (hlen : ks.length = max_j - 1)
    (hcheck :
      let ev := fun x : ℕ => (tbl.foldl (fun (p : (ℕ × ℕ × ℕ) × ℕ) (ent : ℕ × ℕ × ℕ) =>
        let st' := if p.2 % 2 = 1 then
          let L1 := (p.1.1 * ent.1) / B
          let U1 := (p.1.2.1 * ent.2.1 + B - 1) / B
          let E1 := p.1.2.2 + ent.2.2
          if 2 * B ≤ L1 then (L1 / 2, (U1 + 1) / 2, E1 + 1) else (L1, U1, E1)
        else p.1
        (st', p.2 / 2)) ((B, B, 0), x)).1
      let last := ev (c_target - 1)
      (if last.2.2 ≤ max_j then last.2.1 * den ≤ Lnum * B * 2 ^ (max_j - last.2.2)
       else last.2.1 * den * 2 ^ (last.2.2 - max_j) ≤ Lnum * B) ∧
      ∀ idx : Fin ks.length,
        let j := idx.val + 1
        let k := ks[idx]
        let r1 := ev k
        let r2 := ev (k + 1)
        k + 1 < 2 ^ 17 ∧
        (if r1.2.2 ≤ j then r1.2.1 * den ≤ Lnum * B * 2 ^ (j - r1.2.2)
         else r1.2.1 * den * 2 ^ (r1.2.2 - j) ≤ Lnum * B) ∧
        (if r2.2.2 ≤ j then Unum * B * 2 ^ (j - r2.2.2) ≤ r2.1 * den
         else Unum * B ≤ r2.1 * den * 2 ^ (r2.2.2 - j)))
    (low : ((Lnum : ℚ) / den) * 2 ^ m < 2 ^ h * (257 / 256 : ℚ) ^ c)
    (high : 2 ^ h * (257 / 256 : ℚ) ^ c < ((Unum : ℚ) / den) * 2 ^ m) : c_target ≤ c := by
  by_contra! tiny
  have mono {u v : ℕ} (hh : u ≤ v) : (257 / 256 : ℚ) ^ u ≤ (257 / 256 : ℚ) ^ v :=
    pow_le_pow_right₀ (by norm_num) hh
  have one : 1 ≤ (257 / 256 : ℚ) ^ c := one_le_pow₀ (by norm_num)
  have hU1 : (Unum : ℚ) / den < 1 := by
    rw [div_lt_one (by exact_mod_cast hden)]
    exact_mod_cast hU
  have lt : h < m := by
    by_contra! rev
    have mh : (2 : ℚ) ^ m ≤ (2 : ℚ) ^ h := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) rev
    have ch : (2 : ℚ) ^ h ≤ (2 : ℚ) ^ h * (257 / 256 : ℚ) ^ c :=
      le_mul_of_one_le_right (by positivity) one
    nlinarith only [high, mh, ch, hU1, show (0 : ℚ) < 2 ^ m by positivity]
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le lt.le
  rw [hj, pow_add] at low high
  have ab : ((Lnum : ℚ) / den) * 2 ^ j < (257 / 256 : ℚ) ^ c :=
    (mul_lt_mul_iff_right₀ (by positivity : (0 : ℚ) < 2 ^ h)).mp
      (by simpa only [mul_comm, mul_left_comm, mul_assoc] using low)
  have ba : (257 / 256 : ℚ) ^ c < ((Unum : ℚ) / den) * 2 ^ j :=
    (mul_lt_mul_iff_right₀ (by positivity : (0 : ℚ) < 2 ^ h)).mp
      (by simpa only [mul_comm, mul_left_comm, mul_assoc] using high)
  have hbase : ((tbl[0]'(by omega)).1 : ℚ) / B ≤ (257 / 256 : ℚ) / 2 ^ (tbl[0]'(by omega)).2.2 ∧
      (257 / 256 : ℚ) / 2 ^ (tbl[0]'(by omega)).2.2 ≤ ((tbl[0]'(by omega)).2.1 : ℚ) / B := by
    rw [h0, hBval]
    constructor <;> norm_num
  have htbl := sqTable_sound B hB (257 / 256 : ℚ) tbl (by omega) hbase htbl_rec
  have hst0 : (B : ℚ) / B ≤ (1 : ℚ) / 2 ^ 0 ∧ (1 : ℚ) / 2 ^ 0 ≤ (B : ℚ) / B := by
    have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
    simp [div_self hBq]
  have hev_sound : ∀ x < 2 ^ 17,
      let res := (tbl.foldl (fun (p : (ℕ × ℕ × ℕ) × ℕ) (ent : ℕ × ℕ × ℕ) =>
        let st' := if p.2 % 2 = 1 then
          let L1 := (p.1.1 * ent.1) / B
          let U1 := (p.1.2.1 * ent.2.1 + B - 1) / B
          let E1 := p.1.2.2 + ent.2.2
          if 2 * B ≤ L1 then (L1 / 2, (U1 + 1) / 2, E1 + 1) else (L1, U1, E1)
        else p.1
        (st', p.2 / 2)) ((B, B, 0), x)).1
      (res.1 : ℚ) / B ≤ (257 / 256 : ℚ) ^ x / 2 ^ res.2.2 ∧
      (257 / 256 : ℚ) ^ x / 2 ^ res.2.2 ≤ (res.2.1 : ℚ) / B := by
    intro x hx
    have := evalBits_sound B hB tbl x (257 / 256 : ℚ) (B, B, 0) 1 hst0 htbl (by rwa [htbl_len])
    simpa only [one_mul] using this
  by_cases hjbig : max_j ≤ j
  · have hs := hev_sound (c_target - 1) (by omega)
    have hup := cmp_upper_of_nat hB hden hs.2 hcheck.1
    have hpowj : (2 : ℚ) ^ max_j ≤ (2 : ℚ) ^ j := pow_le_pow_right₀ (by norm_num) hjbig
    have hLnn : (0 : ℚ) ≤ (Lnum : ℚ) / den := by positivity
    have h2 : ((Lnum : ℚ) / den) * (2 : ℚ) ^ max_j ≤ ((Lnum : ℚ) / den) * (2 : ℚ) ^ j :=
      mul_le_mul_of_nonneg_left hpowj hLnn
    have hcm : (257 / 256 : ℚ) ^ c ≤ (257 / 256 : ℚ) ^ (c_target - 1) := mono (by omega)
    linarith
  · have hjpos : 1 ≤ j := by omega
    let idx : Fin ks.length := ⟨j - 1, by omega⟩
    have hjidx : idx.val + 1 = j := by dsimp [idx]; omega
    obtain ⟨hklt, hc1, hc2⟩ := hcheck.2 idx
    rw [hjidx] at hc1 hc2
    let k := ks[idx]
    by_cases hck : c ≤ k
    · have hs := hev_sound k (by omega)
      have hup := cmp_upper_of_nat hB hden hs.2 hc1
      exact ab.not_ge ((mono hck).trans hup)
    · have hs := hev_sound (k + 1) hklt
      have hlo := cmp_lower_of_nat hB hden hs.1 hc2
      exact ba.not_ge (hlo.trans (mono (by omega)))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem gap_40180 {h m c : ℕ}
    (low : (9961087 / 10000000 : ℚ) * 2 ^ m < 2 ^ h * (257 / 256 : ℚ) ^ c)
    (high : 2 ^ h * (257 / 256 : ℚ) ^ c < (9961281 / 10000000 : ℚ) * 2 ^ m) : 40180 ≤ c := by
  let tbl : List (ℕ × ℕ × ℕ) :=
    [(1213648186097498819919872, 1213648186097498819919872, 0),
    (1218388999324442174685184, 1218388999324442174685184, 0),
    (1227926254522401141293056, 1227926254522401141293056, 0),
    (1247225315301857742094336, 1247225315301857742094336, 0),
    (1286738162003761163325273, 1286738162003761163325274, 0),
    (1369558884998093221773115, 1369558884998093221773118, 0),
    (1551535676585298607514050, 1551535676585298607514058, 0),
    (1991241246286200256791049, 1991241246286200256791071, 0),
    (1639902811479103584569356, 1639902811479103584569393, 1),
    (2224521296066233376642743, 2224521296066233376642845, 2),
    (2046649561273177534883861, 2046649561273177534884050, 5),
    (1732436498045409870891277, 1732436498045409870891597, 11),
    (1241323566369267890176210, 1241323566369267890176669, 23),
    (1274589533471051056752701, 1274589533471051056753645, 46),
    (1343819821262333974866313, 1343819821262333974868304, 92),
    (1493765525326595212147529, 1493765525326595212151956, 184),
    (1845717419920375765944553, 1845717419920375765955494, 368)]
  exact gap_fixed_point (Lnum := 9961087) (Unum := 9961281) (den := 10000000) (max_j := 226)
    (c_target := 40180) (1208925819614629174706176) tbl ([176,354,532,710,887,1065,1243,1421,1599,1776,1954,2132,2310,2488,2665,2843,3021,3199,3377,3554,3732,3910,4088,4266,4443,4621,4799,4977,5154,5332,5510,5688,5866,6043,6221,6399,6577,6755,6932,7110,7288,7466,7644,7821,7999,8177,8355,8533,8710,8888,9066,9244,9421,9599,9777,9955,10133,10310,10488,10666,10844,11022,11199,11377,11555,11733,11911,12088,12266,12444,12622,12800,12977,13155,13333,13511,13688,13866,14044,14222,14400,14577,14755,14933,15111,15289,15466,15644,15822,16000,16178,16355,16533,16711,16889,17067,17244,17422,17600,17778,17955,18133,18311,18489,18667,18844,19022,19200,19378,19556,19733,19911,20089,20267,20445,20622,20800,20978,21156,21334,21511,21689,21867,22045,22223,22400,22578,22756,22934,23111,23289,23467,23645,23823,24000,24178,24356,24534,24712,24889,25067,25245,25423,25601,25778,25956,26134,26312,26490,26667,26845,27023,27201,27378,27556,27734,27912,28090,28267,28445,28623,28801,28979,29156,29334,29512,29690,29868,30045,30223,30401,30579,30757,30934,31112,31290,31468,31645,31823,32001,32179,32357,32534,32712,32890,33068,33246,33423,33601,33779,33957,34135,34312,34490,34668,34846,35024,35201,35379,35557,35735,35912,36090,36268,36446,36624,36801,36979,37157,37335,37513,37690,37868,38046,38224,38402,38579,38757,38935,39113,39291,39468,39646,39824,40002])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) low high

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem gap_102585 {h m c : ℕ}
    (low : (9961087 / 10000000 : ℚ) * 2 ^ m < 2 ^ h * (257 / 256 : ℚ) ^ c)
    (high : 2 ^ h * (257 / 256 : ℚ) ^ c < (9961165 / 10000000 : ℚ) * 2 ^ m) : 102585 ≤ c := by
  let tbl : List (ℕ × ℕ × ℕ) :=
    [(1213648186097498819919872, 1213648186097498819919872, 0),
    (1218388999324442174685184, 1218388999324442174685184, 0),
    (1227926254522401141293056, 1227926254522401141293056, 0),
    (1247225315301857742094336, 1247225315301857742094336, 0),
    (1286738162003761163325273, 1286738162003761163325274, 0),
    (1369558884998093221773115, 1369558884998093221773118, 0),
    (1551535676585298607514050, 1551535676585298607514058, 0),
    (1991241246286200256791049, 1991241246286200256791071, 0),
    (1639902811479103584569356, 1639902811479103584569393, 1),
    (2224521296066233376642743, 2224521296066233376642845, 2),
    (2046649561273177534883861, 2046649561273177534884050, 5),
    (1732436498045409870891277, 1732436498045409870891597, 11),
    (1241323566369267890176210, 1241323566369267890176669, 23),
    (1274589533471051056752701, 1274589533471051056753645, 46),
    (1343819821262333974866313, 1343819821262333974868304, 92),
    (1493765525326595212147529, 1493765525326595212151956, 184),
    (1845717419920375765944553, 1845717419920375765955494, 368)]
  exact gap_fixed_point (Lnum := 9961087) (Unum := 9961165) (den := 10000000) (max_j := 577)
    (c_target := 102585) (1208925819614629174706176) tbl ([176,354,532,710,887,1065,1243,1421,1599,1776,1954,2132,2310,2488,2665,2843,3021,3199,3377,3554,3732,3910,4088,4266,4443,4621,4799,4977,5154,5332,5510,5688,5866,6043,6221,6399,6577,6755,6932,7110,7288,7466,7644,7821,7999,8177,8355,8533,8710,8888,9066,9244,9421,9599,9777,9955,10133,10310,10488,10666,10844,11022,11199,11377,11555,11733,11911,12088,12266,12444,12622,12800,12977,13155,13333,13511,13688,13866,14044,14222,14400,14577,14755,14933,15111,15289,15466,15644,15822,16000,16178,16355,16533,16711,16889,17067,17244,17422,17600,17778,17955,18133,18311,18489,18667,18844,19022,19200,19378,19556,19733,19911,20089,20267,20445,20622,20800,20978,21156,21334,21511,21689,21867,22045,22223,22400,22578,22756,22934,23111,23289,23467,23645,23823,24000,24178,24356,24534,24712,24889,25067,25245,25423,25601,25778,25956,26134,26312,26490,26667,26845,27023,27201,27378,27556,27734,27912,28090,28267,28445,28623,28801,28979,29156,29334,29512,29690,29868,30045,30223,30401,30579,30757,30934,31112,31290,31468,31645,31823,32001,32179,32357,32534,32712,32890,33068,33246,33423,33601,33779,33957,34135,34312,34490,34668,34846,35024,35201,35379,35557,35735,35912,36090,36268,36446,36624,36801,36979,37157,37335,37513,37690,37868,38046,38224,38402,38579,38757,38935,39113,39291,39468,39646,39824,40002,40179,40357,40535,40713,40891,41068,41246,41424,41602,41780,41957,42135,42313,42491,42669,42846,43024,43202,43380,43558,43735,43913,44091,44269,44447,44624,44802,44980,45158,45335,45513,45691,45869,46047,46224,46402,46580,46758,46936,47113,47291,47469,47647,47825,48002,48180,48358,48536,48714,48891,49069,49247,49425,49602,49780,49958,50136,50314,50491,50669,50847,51025,51203,51380,51558,51736,51914,52092,52269,52447,52625,52803,52981,53158,53336,53514,53692,53869,54047,54225,54403,54581,54758,54936,55114,55292,55470,55647,55825,56003,56181,56359,56536,56714,56892,57070,57248,57425,57603,57781,57959,58136,58314,58492,58670,58848,59025,59203,59381,59559,59737,59914,60092,60270,60448,60626,60803,60981,61159,61337,61515,61692,61870,62048,62226,62404,62581,62759,62937,63115,63292,63470,63648,63826,64004,64181,64359,64537,64715,64893,65070,65248,65426,65604,65782,65959,66137,66315,66493,66671,66848,67026,67204,67382,67559,67737,67915,68093,68271,68448,68626,68804,68982,69160,69337,69515,69693,69871,70049,70226,70404,70582,70760,70938,71115,71293,71471,71649,71826,72004,72182,72360,72538,72715,72893,73071,73249,73427,73604,73782,73960,74138,74316,74493,74671,74849,75027,75205,75382,75560,75738,75916,76093,76271,76449,76627,76805,76982,77160,77338,77516,77694,77871,78049,78227,78405,78583,78760,78938,79116,79294,79472,79649,79827,80005,80183,80360,80538,80716,80894,81072,81249,81427,81605,81783,81961,82138,82316,82494,82672,82850,83027,83205,83383,83561,83739,83916,84094,84272,84450,84628,84805,84983,85161,85339,85516,85694,85872,86050,86228,86405,86583,86761,86939,87117,87294,87472,87650,87828,88006,88183,88361,88539,88717,88895,89072,89250,89428,89606,89783,89961,90139,90317,90495,90672,90850,91028,91206,91384,91561,91739,91917,92095,92273,92450,92628,92806,92984,93162,93339,93517,93695,93873,94050,94228,94406,94584,94762,94939,95117,95295,95473,95651,95828,96006,96184,96362,96540,96717,96895,97073,97251,97429,97606,97784,97962,98140,98317,98495,98673,98851,99029,99206,99384,99562,99740,99918,100095,100273,100451,100629,100807,100984,101162,101340,101518,101696,101873,102051,102229,102407])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) low high

private theorem window_floor_gen {X i c m c_min Unum : ℕ} {T : Finset ℕ} {Mbound : ℚ}
    (xl : (9961087 / 10000000 : ℚ) * (2 : ℚ) ^ m < X)
    (xu : (X : ℚ) < (9961092 / 10000000 : ℚ) * (2 : ℚ) ^ m)
    (pr : ∀ q ∈ T, q.Prime)
    (mass : (∏ q ∈ T, (1 + 1 / (q : ℚ))) ≤ Mbound)
    (hmul : (9961092 / 10000000 : ℚ) * Mbound ≤ (Unum : ℚ) / 10000000)
    (hgap : ∀ h m c : ℕ, (9961087 / 10000000 : ℚ) * 2 ^ m < 2 ^ h * (257 / 256 : ℚ) ^ c →
      2 ^ h * (257 / 256 : ℚ) ^ c < ((Unum : ℚ) / 10000000) * 2 ^ m → c_min ≤ c)
    (bal : X * (∏ q ∈ T, (q + 1)) = 2 ^ i * 257 ^ c * (∏ q ∈ T, q)) : c_min ≤ c := by
  let F := ∏ q ∈ T, (1 + 1 / (q : ℚ))
  change F ≤ _ at mass
  have lower : (1 : ℚ) ≤ F :=
    Finset.one_le_prod (fun q _ => le_add_of_nonneg_right (one_div_nonneg.mpr (Nat.cast_nonneg q)))
  have den : 0 < ∏ q ∈ T, (q : ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (pr q hq).pos)
  have ratios : F * (∏ q ∈ T, (q : ℚ)) = ∏ q ∈ T, ((q : ℚ) + 1) := by
    dsimp only [F]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q hq
    have n : (q : ℚ) ≠ 0 := by exact_mod_cast (pr q hq).ne_zero
    field_simp [n]
  have eq : (X : ℚ) * F = (2 : ℚ) ^ i * 257 ^ c := by
    apply mul_right_cancel₀ den.ne'
    rw [mul_assoc, ratios]
    have cast := congrArg (Nat.cast : ℕ → ℚ) bal
    push_cast at cast
    exact cast
  have hl := xl.trans_le (le_mul_of_one_le_right (by positivity : (0 : ℚ) ≤ X) lower)
  have hu : (X : ℚ) * F < ((Unum : ℚ) / 10000000) * (2 : ℚ) ^ m := by
    have h1 : (X : ℚ) * F ≤ (X : ℚ) * Mbound := mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg X)
    have hMpos : 0 < Mbound := lt_of_lt_of_le (by norm_num) (lower.trans mass)
    have h2 : (X : ℚ) * Mbound < ((9961092 / 10000000 : ℚ) * (2 : ℚ) ^ m) * Mbound :=
      mul_lt_mul_of_pos_right xu hMpos
    have h3 : ((9961092 / 10000000 : ℚ) * (2 : ℚ) ^ m) * Mbound ≤ ((Unum : ℚ) / 10000000) * (2 : ℚ) ^ m := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hmul (by positivity)
    exact (h1.trans_lt h2).trans_le h3
  have split : (2 : ℚ) ^ i * 257 ^ c = 2 ^ (i + 8 * c) * (257 / 256 : ℚ) ^ c := by
    rw [pow_add, pow_mul, show (2 : ℚ) ^ 8 = 256 by norm_num, mul_assoc, ← mul_pow]
    norm_num
  rw [eq, split] at hl hu
  exact hgap (i + 8 * c) m c hl hu

private theorem list_windows_gen (xs : List ℕ) {Y a e D c_min Unum : ℕ} {R : Finset ℕ} {Mbound : ℚ}
    (positive : 0 < D) (pr : ∀ q ∈ R, q.Prime ∧ 2 < q)
    (mass : ∀ T ⊆ R, (∏ q ∈ T, (1 + 1 / (q : ℚ))) ≤ Mbound)
    (hmul : (9961092 / 10000000 : ℚ) * Mbound ≤ (Unum : ℚ) / 10000000)
    (hgap : ∀ h m c : ℕ, (9961087 / 10000000 : ℚ) * 2 ^ m < 2 ^ h * (257 / 256 : ℚ) ^ c →
      2 ^ h * (257 / 256 : ℚ) ^ c < ((Unum : ℚ) / 10000000) * 2 ^ m → c_min ≤ c)
    (of_layer : ∀ X ∈ xs, ∃ m : ℕ,
      (9961087 / 10000000 : ℚ) * (2 : ℚ) ^ m < X ∧ (X : ℚ) < (9961092 / 10000000 : ℚ) * (2 : ℚ) ^ m)
    (bal : (xs.prod * Y) * (∏ q ∈ R, (q + 1)) = 2 ^ a * 257 ^ e * D * (∏ q ∈ R, q)) :
    c_min * xs.length ≤ e + c_min * D.primeFactorsList.length := by
  induction xs generalizing R a e D with
  | nil => simp
  | cons X xs ih =>
    obtain ⟨m, hl, hu⟩ := of_layer X (by simp)
    have eq : X * (xs.prod * Y) * (∏ q ∈ R, (q + 1)) = (2 ^ a * 257 ^ e * D) * (∏ q ∈ R, q) := by
      simpa only [List.prod_cons, mul_assoc] using bal
    obtain ⟨A, AR, B, BR, x, y, xy, ex, ey⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers.split_sources R pr eq
    obtain ⟨i, c, t, v, ce, dv, xx, yy⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers.cost_factors positive xy
    have tp : 0 < t := by by_contra! z; have := Nat.eq_zero_of_le_zero z; simp_all
    have vp : 0 < v := by by_contra! z; have := Nat.eq_zero_of_le_zero z; simp_all
    have count : D.primeFactorsList.length = t.primeFactorsList.length + v.primeFactorsList.length := by
      rw [dv]
      simpa using (Nat.perm_primeFactorsList_mul tp.ne' vp.ne').length_eq
    have step : c_min ≤ c + c_min * t.primeFactorsList.length := by
      by_cases t1 : t = 1
      · rw [xx, t1, mul_one] at ex
        exact (window_floor_gen hl hu (fun q hq => (pr q (AR hq)).1) (mass A AR) hmul hgap ex).trans
          (Nat.le_add_right _ _)
      · have ne : t.primeFactorsList ≠ [] := fun h => ((Nat.primeFactorsList_eq_nil t).mp h).elim tp.ne' t1
        have len := List.length_pos_iff.mpr ne
        have : c_min * 1 ≤ c_min * t.primeFactorsList.length := Nat.mul_le_mul_left c_min len
        omega
    rw [yy] at ey
    have other := ih vp (fun q hq => pr q (BR hq)) (fun T hT => mass T (hT.trans BR))
      (fun W hW => of_layer W (List.mem_cons_of_mem _ hW)) ey
    simp only [List.length_cons]
    have hdist1 : c_min * (xs.length + 1) = c_min * xs.length + c_min := by ring
    have hdist2 : c_min * D.primeFactorsList.length = c_min * t.primeFactorsList.length + c_min * v.primeFactorsList.length := by
      rw [count, mul_add]
    omega

private theorem exp_bound_of_subset {a e g num_r den_r c_min Unum k_max : ℕ} {P S : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (sub : S ⊆ P)
    (bal : (2 ^ a + 1) * (1 + 257 ^ e) * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 257 ^ e * (∏ p ∈ P, p))
    (ha : a % 16 = 8) (hg : 0 < g) (hnum_pos : 0 < num_r) (hden_pos : 0 < den_r) (hk1 : 1 ≤ k_max)
    (hS1 : (∏ p ∈ S, (p + 1)) = g * num_r)
    (hS2 : (∏ p ∈ S, p) = g * den_r)
    (hSQ : (∏ p ∈ S, (1 + 1 / (p : ℚ))) = (num_r : ℚ) / den_r)
    (hmul : (9961092 / 10000000 : ℚ) * ((2 * (den_r : ℚ)) / num_r) ≤ (Unum : ℚ) / 10000000)
    (hgap : ∀ h m c : ℕ, (9961087 / 10000000 : ℚ) * 2 ^ m < 2 ^ h * (257 / 256 : ℚ) ^ c →
      2 ^ h * (257 / 256 : ℚ) ^ c < ((Unum : ℚ) / 10000000) * 2 ^ m → c_min ≤ c)
    (hlen : den_r.primeFactorsList.length ≤ k_max) :
    c_min * 2 ^ (a / 8).primeFactors.card ≤ 2 * (e + c_min * k_max) := by
  classical
  let u := a / 8
  have ou : Odd u := ⟨u / 2, by dsimp [u]; omega⟩
  let f := fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-256)).natAbs
  by_cases unit : u = 1
  · have small : (a / 8).primeFactors.card = 0 := by change u.primeFactors.card = 0; simp [unit]
    rw [small, pow_zero, mul_one]
    have : c_min * 1 ≤ c_min * k_max := Nat.mul_le_mul_left c_min hk1
    omega
  let I := u.divisors.filter (fun d => ArithmeticFunction.moebius d = -1)
  let xs := I.toList.map f
  have subI : I ⊆ u.divisors := Finset.filter_subset _ _
  have dv := Finset.prod_dvd_prod_of_subset _ _ f subI
  have total : (∏ d ∈ u.divisors, f d) = 2 ^ a + 1 := by
    rw [show a = 8 * u by dsimp [u]; omega, pow_mul]; exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers.all_blocks ou
  rw [total] at dv
  have listEq : xs.prod = ∏ d ∈ I, f d := I.prod_map_toList f
  obtain ⟨Y, y⟩ := listEq ▸ dv
  have data : ∀ X ∈ xs, ∃ m : ℕ,
      (9961087 / 10000000 : ℚ) * (2 : ℚ) ^ m < X ∧ (X : ℚ) < (9961092 / 10000000 : ℚ) * (2 : ℚ) ^ m := by
    intro X hX
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hX
    obtain ⟨mem, neg⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hd)
    exact ⟨8 * d.totient, negative_window_tight (ou.of_dvd_nat (Nat.dvd_of_mem_divisors mem)) neg⟩
  let R := P \ S
  have eqR : (2 ^ a + 1) * (1 + 257 ^ e) * num_r * (∏ p ∈ R, (p + 1)) =
      2 ^ (a + 1) * 257 ^ e * den_r * (∏ p ∈ R, p) := by
    have e1 := Finset.prod_sdiff (f := fun p : ℕ => p + 1) sub
    have e2 := Finset.prod_sdiff (f := fun p : ℕ => p) sub
    change (∏ p ∈ R, (p + 1)) * (∏ p ∈ S, (p + 1)) = _ at e1
    change (∏ p ∈ R, p) * (∏ p ∈ S, p) = _ at e2
    rw [← e1, ← e2, hS1, hS2] at bal
    apply Nat.eq_of_mul_eq_mul_left hg
    linear_combination bal
  have massR : ∀ T ⊆ R, (∏ q ∈ T, (1 + 1 / (q : ℚ))) ≤ (2 * (den_r : ℚ)) / num_r := by
    intro T hT
    have hwhole := balance_q pr (show 0 < 257 ^ e by positivity) bal
    have z : (1 : ℚ) ≤ (↑(1 + 257 ^ e : ℕ) : ℚ) / (↑(257 ^ e : ℕ) : ℚ) := by
      apply (le_div_iff₀ (by positivity)).mpr; push_cast; linarith
    let w := fun p : ℕ => 1 + 1 / (p : ℚ)
    have wone (p : ℕ) : 1 ≤ w p := by dsimp [w]; linarith [show (0 : ℚ) ≤ 1 / (p : ℚ) by positivity]
    have term := one_le_mul_of_one_le_of_one_le
      (show (1 : ℚ) ≤ 1 + 1 / (2 : ℚ) ^ a by linarith [show (0 : ℚ) ≤ 1 / (2 : ℚ) ^ a by positivity]) z
    have tot : (∏ p ∈ P, w p) ≤ 2 :=
      (le_mul_of_one_le_left (Finset.prod_nonneg fun q _ => zero_le_one.trans (wone q)) term).trans hwhole.le
    have dis : Disjoint S T :=
      Finset.disjoint_left.mpr (fun p hp ht => (Finset.mem_sdiff.mp (hT ht)).2 hp)
    have subi : S ∪ T ⊆ P := Finset.union_subset sub (fun p hp => (Finset.mem_sdiff.mp (hT hp)).1)
    have both := (Finset.prod_le_prod_of_subset_of_one_le (f := w) subi
      (fun p _ => zero_le_one.trans (wone p)) (fun p _ _ => wone p)).trans tot
    rw [Finset.prod_union dis] at both
    change ((∏ p ∈ S, (1 + 1 / (p : ℚ))) * (∏ q ∈ T, w q)) ≤ 2 at both
    rw [hSQ] at both
    have hnq : (0 : ℚ) < num_r := by exact_mod_cast hnum_pos
    have hdq : (0 : ℚ) < den_r := by exact_mod_cast hden_pos
    rw [le_div_iff₀ hnq]
    have hmul_den := mul_le_mul_of_nonneg_right both hdq.le
    have hsimp : (num_r : ℚ) / den_r * (∏ q ∈ T, w q) * den_r = (∏ q ∈ T, w q) * num_r := by
      field_simp [hdq.ne']
    linarith
  have lb : (xs.prod * (Y * (1 + 257 ^ e) * num_r)) * (∏ q ∈ R, (q + 1)) =
      2 ^ (a + 1) * 257 ^ e * den_r * (∏ q ∈ R, q) := by
    rw [y] at eqR
    simpa only [mul_assoc] using eqR
  have got := list_windows_gen xs hden_pos (fun q hq => by
    have pp := pr q (Finset.mem_sdiff.mp hq).1
    exact ⟨pp.1, lt_of_le_of_ne pp.1.two_le (Ne.symm pp.2)⟩) massR hmul hgap data lb
  have len : xs.length = I.card := by simp [xs]
  rw [len] at got
  have cnt := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers.mobius_count unit ou.pos.ne'
  change 2 * I.card = 2 ^ u.primeFactors.card at cnt
  have hle_k : c_min * den_r.primeFactorsList.length ≤ c_min * k_max := Nat.mul_le_mul_left c_min hlen
  change c_min * 2 ^ u.primeFactors.card ≤ _
  have h2 : c_min * (2 * I.card) = 2 * (c_min * I.card) := by ring
  rw [← cnt, h2]
  omega

private theorem residual_ratio_of_subset {a e num_r den_r : ℕ} {P S : Finset ℕ}
    (pr : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (bal : (2 ^ a + 1) * (1 + 257 ^ e) * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 257 ^ e * (∏ q ∈ P, q))
    (sub : S ⊆ P) (hnum : 0 < num_r) (hden : 0 < den_r)
    (hSQ : (∏ q ∈ S, (1 + 1 / (q : ℚ))) = (num_r : ℚ) / den_r) :
    (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) * (∏ q ∈ P \ S, (1 + 1 / (q : ℚ))) =
      (2 * (den_r : ℚ)) / num_r := by
  classical
  let w (q : ℕ) : ℚ := 1 + 1 / (q : ℚ)
  have decomp := Finset.prod_sdiff (f := w) sub
  change (∏ q ∈ P \ S, w q) * (∏ q ∈ S, w q) = ∏ q ∈ P, w q at decomp
  rw [hSQ] at decomp
  have whole := balance_q pr (by positivity : 0 < 257 ^ e) bal
  have cor : (((1 + 257 ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ)) = 1 + 1 / (257 : ℚ) ^ e := by
    push_cast; field_simp; ring
  rw [cor] at whole
  change (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) * (∏ q ∈ P, w q) = 2 at whole
  rw [← decomp] at whole
  have hnq : (0 : ℚ) < num_r := by exact_mod_cast hnum
  have hdq : (0 : ℚ) < den_r := by exact_mod_cast hden
  rw [eq_div_iff hnq.ne']
  have h1 := congrArg (fun x => x * (den_r : ℚ)) whole
  have h2 : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) * ((∏ q ∈ P \ S, w q) * ((num_r : ℚ) / den_r)) * den_r =
      (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) * (∏ q ∈ P \ S, w q) * num_r := by
    field_simp [hdq.ne']
  linarith

private theorem primeFactorsList_len_mul_prime {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    (n * p).primeFactorsList.length = n.primeFactorsList.length + 1 := by
  have h := (Nat.perm_primeFactorsList_mul hn hp.ne_zero).length_eq
  rw [List.length_append, Nat.primeFactorsList_prime hp] at h
  simpa using h

/-- Bound the binary exponent when 8221 is first outside K (forcing 37657 in P, 1024 | e, and the 40180 binary-layer bound). -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 257
    let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({257}:Finset ℕ))
    let S := ({3,5,7,19,31,223,991,1783,4111,8191,8221,37657}:Finset ℕ)
    Erdos1052.IsUnitaryPerfect n → (∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257) →
    e%1024=0 → (∀ k∈({11,12,14,16}:Finset ℕ), e%(2*2^k)≠2^k) →
    a%16=8 → 24≤a → ¬607∣n → S⊆P →
    (∀ d∈({3,7,11,17,19,29,31,37,43,53,67,89,97,101,103,113,163,173,191,193}:Finset ℕ), ¬d∣a) →
    (∀ q∈P, q<1000000 → q∈({3,5,7,19,31,223,991,1783,4111,8191,8221,16381,16447,19531,32887,37657,131071,156217,228223,262111,263071,263167,312397,524221,524287,528391,622477}:Finset ℕ)) →
    (∀ q∈P, q∉S → 76150≤q) →
    (1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)*(∏ q ∈ P \ S,(1+1/(q:ℚ))) = (4521251185730941/4521191813414912:ℚ) →
    40180*2^(a/8).primeFactors.card ≤ 2*(e+160720) → a≤A

/-- Bound the binary exponent when 16447 is first outside K (forcing 19531 and 32887 in P, 1024 | e, and the 40180 binary-layer bound). -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 257
    let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({257}:Finset ℕ))
    let S := ({3,5,7,19,31,223,991,1783,4111,8191,16447,19531,32887}:Finset ℕ)
    Erdos1052.IsUnitaryPerfect n → (∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257) →
    e%1024=0 → (∀ k∈({11,12,14,16}:Finset ℕ), e%(2*2^k)≠2^k) →
    a%16=8 → 24≤a → ¬607∣n → S⊆P → 8221∉P → 16381∉P →
    (∀ d∈({3,7,11,17,19,29,31,37,43,53,67,89,97,101,103,113,163,173,191,193}:Finset ℕ), ¬d∣a) →
    (∀ q∈P, q<1000000 → q∈({3,5,7,19,31,223,991,1783,4111,8191,8221,16381,16447,19531,32887,37657,131071,156217,228223,262111,263071,263167,312397,524221,524287,528391,622477}:Finset ℕ)) →
    (∀ q∈P, q∉S → 52871≤q) →
    (1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)*(∏ q ∈ P \ S,(1+1/(q:ℚ))) = (152896433246234342469157/152893541419131659616256:ℚ) →
    40180*2^(a/8).primeFactors.card ≤ 2*(e+241080) → a≤A

/-- Bound the binary exponent when 16381 is first outside K and 16447 divides n (forcing 32887 or 37657 in P, 1024 | e, and the 40180 bound). -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 257
    let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({257}:Finset ℕ))
    let K1 := ({3,5,7,19,31,223,991,1783,4111,8191,16381,16447}:Finset ℕ)
    Erdos1052.IsUnitaryPerfect n → (∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257) →
    e%1024=0 → (∀ k∈({11,12,14,16}:Finset ℕ), e%(2*2^k)≠2^k) →
    a%16=8 → 24≤a → ¬607∣n → K1⊆P → 8221∉P →
    (∀ d∈({3,7,11,17,19,29,31,37,43,53,67,89,97,101,103,113,163,173,191,193}:Finset ℕ), ¬d∣a) →
    (∀ q∈P, q<1000000 → q∈({3,5,7,19,31,223,991,1783,4111,8191,8221,16381,16447,19531,32887,37657,131071,156217,228223,262111,263071,263167,312397,524221,524287,528391,622477}:Finset ℕ)) →
    ∀ t∈({32887,37657}:Finset ℕ), t∈P → (∀ q∈P, q∉insert t K1 → 77398≤q) →
    (1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)*(∏ q ∈ P \ insert t K1,(1+1/(q:ℚ))) = (37183749287021672239/37182281473524236288:ℚ)/(1+1/(t:ℚ)) →
    40180*2^(a/8).primeFactors.card ≤ 2*(e+241080) → a≤A

/-- Bound the binary exponent when 16381 is first outside K and 16447 is absent (forcing 19531, 32887, 131071, and 228223 or 263167, plus the 102585 bound). -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 257
    let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({257}:Finset ℕ))
    let K2 := ({3,5,7,19,31,223,991,1783,4111,8191,16381,19531,32887,131071}:Finset ℕ)
    Erdos1052.IsUnitaryPerfect n → (∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257) →
    e%1024=0 → (∀ k∈({11,12,14,16}:Finset ℕ), e%(2*2^k)≠2^k) →
    a%16=8 → 24≤a → ¬607∣n → K2⊆P → 8221∉P → 16447∉P →
    (∀ d∈({3,7,11,17,19,29,31,37,43,53,67,89,97,101,103,113,163,173,191,193}:Finset ℕ), ¬d∣a) →
    (∀ q∈P, q<1000000 → q∈({3,5,7,19,31,223,991,1783,4111,8191,8221,16381,16447,19531,32887,37657,131071,156217,228223,262111,263071,263167,312397,524221,524287,528391,622477}:Finset ℕ)) →
    ∀ u∈({228223,263167}:Finset ℕ), u∈P → (∀ q∈P, q∉insert u K2 → 138130≤q) →
    (1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)*(∏ q ∈ P \ insert u K2,(1+1/(q:ℚ))) = (2436804899441023485638191/2436777998648884349370368:ℚ)/(1+1/(u:ℚ)) →
    102585*2^(a/8).primeFactors.card ≤ 2*(e+718095) → a≤A

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨B1, h1⟩ ⟨B2, h2⟩ ⟨B3, h3⟩ ⟨B4, h4⟩
  refine ⟨max B1 (max B2 (max B3 B4)), ?_⟩
  intro n
  dsimp only
  intro h rep em am large no607 hK sieve _ s hs sp _ sleast _ _
  let a := padicValNat 2 n
  let e := n.factorization 257
  let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({257} : Finset ℕ))
  let K : Finset ℕ := {3,5,7,19,31,223,991,1783,4111,8191}
  have hKe : K = insert 8191 ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) := by decide +kernel
  have subK : K ⊆ P := hKe ▸ hK
  have nz : n ≠ 0 := h.2.ne'
  obtain ⟨hd257, simple⟩ := simple_of_unique_repeated nz rep
  have z257 : Nat.Prime 257 := by norm_num
  have zm : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨z257, hd257, nz⟩
  obtain ⟨pr, bal⟩ := kernel_balance_one h zm (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at bal
  have zP : 257 ∉ P := by simp [P]
  have he2 : 2 ≤ e := (z257.pow_dvd_iff_le_factorization nz).mp ((rep 257).mpr rfl).2.2
  have he4 : 4 ≤ e := by omega
  have hs_ge : 8221 ≤ s :=
    (by decide : ∀ x ∈ ({8221,16381,16447,19531,32887,37657,131071,156217} : Finset ℕ), 8221 ≤ x) s hs
  have gap8221 : ∀ q ∈ P, q ∉ K → 8221 ≤ q := fun q hq hqK => hs_ge.trans (sleast q hq (hKe ▸ hqK))
  have cov := universal_cover pr bal subK gap8221
  obtain ⟨e1024, eforb⟩ := e_upgrade pr bal cov em
  have aexcl := a_divisors_upgrade pr bal cov am sieve
  have hs_small : s ∈ ({8221,16381,16447} : Finset ℕ) := by
    by_contra hnot
    have hs19531 : 19531 ≤ s :=
      (by decide : ∀ x ∈ ({8221,16381,16447,19531,32887,37657,131071,156217} : Finset ℕ),
        x ∉ ({8221,16381,16447} : Finset ℕ) → 19531 ≤ x) s hs hnot
    exact no_ge_19531 pr zP large he4 bal subK (fun q hq hqK => hs19531.trans (sleast q hq (hKe ▸ hqK)))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs_small
  rcases hs_small with rfl | rfl | rfl
  · -- Branch H1: s = 8221
    have hK8221 : ({3,5,7,19,31,223,991,1783,4111,8191,8221} : Finset ℕ) ⊆ P :=
      (by decide +kernel : ({3,5,7,19,31,223,991,1783,4111,8191,8221} : Finset ℕ) ⊆ insert 8221 K).trans
        (Finset.insert_subset_iff.mpr ⟨sp, subK⟩)
    have h37657 : 37657 ∈ P := by
      by_contra hno
      apply force_37657_of_8221 pr zP large he4 bal hK8221
      · intro q hq hqnot
        exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset
          (R := 4521191813414912/2260685624880577) pr bal hK8221 (by decide +kernel) (by norm_num) (by decide) (by norm_num) hq hqnot
      · intro q hq; simp only [Finset.mem_singleton] at hq; exact hq ▸ hno
    let S1 : Finset ℕ := {3,5,7,19,31,223,991,1783,4111,8191,8221,37657}
    have hS1 : S1 ⊆ P :=
      (by decide +kernel : S1 ⊆ insert 37657 ({3,5,7,19,31,223,991,1783,4111,8191,8221} : Finset ℕ)).trans
        (Finset.insert_subset_iff.mpr ⟨h37657, hK8221⟩)
    have hgap1 : ∀ q ∈ P, q ∉ S1 → 76150 ≤ q := fun q hq hqnot =>
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset
        (R := 9042383626829824/4521251185730941) pr bal hS1 (by decide +kernel) (by norm_num) (by decide) (by norm_num) hq hqnot
    have hrr1 : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) * (∏ q ∈ P \ S1, (1 + 1 / (q : ℚ))) =
        (4521251185730941 / 4521191813414912 : ℚ) := by
      have := residual_ratio_of_subset (num_r := 9042383626829824) (den_r := 4521251185730941) pr bal hS1
        (by decide) (by decide) (by decide +kernel)
      convert this using 1; norm_num
    have hlen1 : (4521251185730941 : ℕ).primeFactorsList.length ≤ 4 := by
      have hf : (4521251185730941 : ℕ) = ((1783 * 8191) * 8221) * 37657 := by decide
      rw [hf, primeFactorsList_len_mul_prime (by decide) (by norm_num),
        primeFactorsList_len_mul_prime (by decide) (by norm_num),
        primeFactorsList_len_mul_prime (by decide) (by norm_num),
        Nat.primeFactorsList_prime (by norm_num)]
      simp
    have hexp1 : 40180 * 2 ^ (a / 8).primeFactors.card ≤ 2 * (e + 160720) :=
      exp_bound_of_subset (g := 56186319981435) (num_r := 9042383626829824) (den_r := 4521251185730941)
        (c_min := 40180) (Unum := 9961281) (k_max := 4) pr hS1 bal am (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (fun _ _ _ l u => gap_40180 l u) hlen1
    exact (h1 n h rep e1024 eforb am large no607 hS1 aexcl cov hgap1 hrr1 hexp1).trans (le_max_left _ _)
  · -- Branches H3 and H4: s = 16381
    have hno8221 : 8221 ∉ P := fun yes =>
      (by decide : ¬ 16381 ≤ 8221) (sleast 8221 yes (by decide))
    have hK16381 : ({3,5,7,19,31,223,991,1783,4111,8191,16381} : Finset ℕ) ⊆ P :=
      (by decide +kernel : ({3,5,7,19,31,223,991,1783,4111,8191,16381} : Finset ℕ) ⊆ insert 16381 K).trans
        (Finset.insert_subset_iff.mpr ⟨sp, subK⟩)
    by_cases h16447 : 16447 ∈ P
    · -- Branch H3: s = 16381, 16447 in P
      let K1 : Finset ℕ := {3,5,7,19,31,223,991,1783,4111,8191,16381,16447}
      have hK1 : K1 ⊆ P :=
        (by decide +kernel : K1 ⊆ insert 16447 ({3,5,7,19,31,223,991,1783,4111,8191,16381} : Finset ℕ)).trans
          (Finset.insert_subset_iff.mpr ⟨h16447, hK16381⟩)
      have ht_ex : 32887 ∈ P ∨ 37657 ∈ P := by
        by_contra hno
        have hno1 : 32887 ∉ P := fun yes => hno (Or.inl yes)
        have hno2 : 37657 ∉ P := fun yes => hno (Or.inr yes)
        apply force_32887_or_37657_of_16381_16447 pr zP large he4 bal hK1
        · intro q hq hqnot
          exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset
            (R := 74364562947048472576/37183749287021672239) pr bal hK1 (by decide +kernel) (by norm_num) (by decide) (by norm_num) hq hqnot
        · intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> assumption
      have hrrK1 : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) * (∏ q ∈ P \ K1, (1 + 1 / (q : ℚ))) =
          (37183749287021672239 / 37182281473524236288 : ℚ) := by
        have := residual_ratio_of_subset (num_r := 74364562947048472576) (den_r := 37183749287021672239) pr bal hK1
          (by decide) (by decide) (by decide +kernel)
        convert this using 1; norm_num
      have peel_K1 : ∀ t ∈ ({32887,37657} : Finset ℕ), t ∈ P →
          (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) * (∏ q ∈ P \ insert t K1, (1 + 1 / (q : ℚ))) =
            (37183749287021672239 / 37182281473524236288 : ℚ) / (1 + 1 / (t : ℚ)) := by
        intro t ht htp
        have htnot : t ∉ K1 := (by decide : ∀ x ∈ ({32887,37657} : Finset ℕ), x ∉ K1) t ht
        have hts : t ∈ P \ K1 := Finset.mem_sdiff.mpr ⟨htp, htnot⟩
        have hsd : P \ insert t K1 = (P \ K1).erase t := by
          ext q; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [hsd]
        have hmul := Finset.mul_prod_erase (P \ K1) (fun q : ℕ => (1 + 1 / (q : ℚ))) hts
        have hpos : (0 : ℚ) < 1 + 1 / (t : ℚ) := by positivity
        rw [eq_div_iff hpos.ne']
        calc _ = (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) *
                ((1 + 1 / (t : ℚ)) * ∏ q ∈ (P \ K1).erase t, (1 + 1 / (q : ℚ))) := by ring
             _ = (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) * (∏ q ∈ P \ K1, (1 + 1 / (q : ℚ))) := by rw [hmul]
             _ = _ := hrrK1
      rcases ht_ex with h32887 | h37657
      · let S3a : Finset ℕ := insert 32887 K1
        have hS3a : S3a ⊆ P := Finset.insert_subset h32887 hK1
        have hgap3a : ∀ q ∈ P, q ∉ S3a → 77398 ≤ q := fun q hq hqnot =>
          (by decide : 77398 ≤ 110270).trans
            (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset
              (R := 594916503576387780608/297460949355943015063) pr bal hS3a (by decide +kernel) (by norm_num) (by decide) (by norm_num) hq hqnot)
        have hlen3a : (297460949355943015063 : ℕ).primeFactorsList.length ≤ 6 := by
          have hf : (297460949355943015063 : ℕ) = (((((19 * 991) * 1783) * 16381) * 16447) * 32887) := by decide
          rw [hf, primeFactorsList_len_mul_prime (by decide) (by norm_num),
            primeFactorsList_len_mul_prime (by decide) (by norm_num),
            primeFactorsList_len_mul_prime (by decide) (by norm_num),
            primeFactorsList_len_mul_prime (by decide) (by norm_num),
            primeFactorsList_len_mul_prime (by decide) (by norm_num),
            Nat.primeFactorsList_prime (by norm_num)]
          simp
        have hexp3a : 40180 * 2 ^ (a / 8).primeFactors.card ≤ 2 * (e + 241080) :=
          exp_bound_of_subset (g := 24442198043865) (num_r := 594916503576387780608) (den_r := 297460949355943015063)
            (c_min := 40180) (Unum := 9961281) (k_max := 6) pr hS3a bal am (by decide) (by decide) (by decide) (by decide)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (fun _ _ _ l u => gap_40180 l u) hlen3a
        exact (h3 n h rep e1024 eforb am large no607 hK1 hno8221 aexcl cov 32887 (by decide) h32887 hgap3a (peel_K1 32887 (by decide) h32887) hexp3a).trans
          ((le_max_left B3 B4).trans ((le_max_right B2 _).trans (le_max_right B1 _)))
      · let S3b : Finset ℕ := insert 37657 K1
        have hS3b : S3b ⊆ P := Finset.insert_subset h37657 hK1
        have hgap3b : ∀ q ∈ P, q ∉ S3b → 77398 ≤ q := fun q hq hqnot =>
          OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset
            (R := 148729125894096945152/74365523761292427187) pr bal hS3b (by decide +kernel) (by norm_num) (by decide) (by norm_num) hq hqnot
        have hlen3b : (74365523761292427187 : ℕ).primeFactorsList.length ≤ 6 := by
          have hf : (74365523761292427187 : ℕ) = ((((1783 * 4111) * 16381) * 16447) * 37657) := by decide
          rw [hf, primeFactorsList_len_mul_prime (by decide) (by norm_num),
            primeFactorsList_len_mul_prime (by decide) (by norm_num),
            primeFactorsList_len_mul_prime (by decide) (by norm_num),
            primeFactorsList_len_mul_prime (by decide) (by norm_num),
            Nat.primeFactorsList_prime (by norm_num)]
          simp
        have hexp3b : 40180 * 2 ^ (a / 8).primeFactors.card ≤ 2 * (e + 241080) :=
          exp_bound_of_subset (g := 111948953288235) (num_r := 148729125894096945152) (den_r := 74365523761292427187)
            (c_min := 40180) (Unum := 9961281) (k_max := 6) pr hS3b bal am (by decide) (by decide) (by decide) (by decide)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (fun _ _ _ l u => gap_40180 l u) hlen3b
        exact (h3 n h rep e1024 eforb am large no607 hK1 hno8221 aexcl cov 37657 (by decide) h37657 hgap3b (peel_K1 37657 (by decide) h37657) hexp3b).trans
          ((le_max_left B3 B4).trans ((le_max_right B2 _).trans (le_max_right B1 _)))
    · -- Branch H4: s = 16381, 16447 not in P
      have h19531 : 19531 ∈ P := by
        by_contra hno
        apply force_19531_of_16381_no16447 pr zP large he4 bal hK16381
        · intro q hq hqnot
          have hqK : q ∉ K := fun hqK => hqnot (by
            have : K ⊆ ({3,5,7,19,31,223,991,1783,4111,8191,16381} : Finset ℕ) := by decide +kernel
            exact this hqK)
          have hqne : q ≠ 16381 := fun eq => by subst eq; exact hqnot (by decide)
          have hle := sleast q hq (hKe ▸ hqK)
          omega
        · intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> assumption
      have hK16381_19531 : ({3,5,7,19,31,223,991,1783,4111,8191,16381,19531} : Finset ℕ) ⊆ P :=
        (by decide +kernel : ({3,5,7,19,31,223,991,1783,4111,8191,16381,19531} : Finset ℕ) ⊆ insert 19531 ({3,5,7,19,31,223,991,1783,4111,8191,16381} : Finset ℕ)).trans
          (Finset.insert_subset_iff.mpr ⟨h19531, hK16381⟩)
      have h32887 : 32887 ∈ P := by
        by_contra hno
        apply force_32887_of_16381_no16447 pr zP large he4 bal hK16381_19531
        · intro q hq hqnot
          exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset
            (R := 4647785184190529536/2324006641188187513) pr bal hK16381_19531 (by decide +kernel) (by norm_num) (by decide) (by norm_num) hq hqnot
        · intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> assumption
      have hK16381_32887 : ({3,5,7,19,31,223,991,1783,4111,8191,16381,19531,32887} : Finset ℕ) ⊆ P :=
        (by decide +kernel : ({3,5,7,19,31,223,991,1783,4111,8191,16381,19531,32887} : Finset ℕ) ⊆ insert 32887 ({3,5,7,19,31,223,991,1783,4111,8191,16381,19531} : Finset ℕ)).trans
          (Finset.insert_subset_iff.mpr ⟨h32887, hK16381_19531⟩)
      have h131071 : 131071 ∈ P := by
        by_contra hno
        apply force_131071_of_16381_no16447 pr zP large he4 bal hK16381_32887
        · intro q hq hqnot
          exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset
            (R := 37182281473524236288/18591487815314016721) pr bal hK16381_32887 (by decide +kernel) (by norm_num) (by decide) (by norm_num) hq hqnot
        · intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> assumption
      let K2 : Finset ℕ := {3,5,7,19,31,223,991,1783,4111,8191,16381,19531,32887,131071}
      have hK2 : K2 ⊆ P :=
        (by decide +kernel : K2 ⊆ insert 131071 ({3,5,7,19,31,223,991,1783,4111,8191,16381,19531,32887} : Finset ℕ)).trans
          (Finset.insert_subset_iff.mpr ⟨h131071, hK16381_32887⟩)
      have hu_ex : 228223 ∈ P ∨ 263167 ∈ P := by
        by_contra hno
        have hno1 : 228223 ∉ P := fun yes => hno (Or.inl yes)
        have hno2 : 263167 ∉ P := fun yes => hno (Or.inr yes)
        apply force_228223_or_263167_of_16381_no16447 pr zP large he4 bal hK2
        · intro q hq hqnot
          exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset
            (R := 4873555997297768698740736/2436804899441023485638191) pr bal hK2 (by decide +kernel) (by norm_num) (by decide) (by norm_num) hq hqnot
        · intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> assumption
      have hrrK2 : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) * (∏ q ∈ P \ K2, (1 + 1 / (q : ℚ))) =
          (2436804899441023485638191 / 2436777998648884349370368 : ℚ) := by
        have := residual_ratio_of_subset (num_r := 4873555997297768698740736) (den_r := 2436804899441023485638191) pr bal hK2
          (by decide) (by decide) (by decide +kernel)
        convert this using 1; norm_num
      have peel_K2 : ∀ u ∈ ({228223,263167} : Finset ℕ), u ∈ P →
          (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) * (∏ q ∈ P \ insert u K2, (1 + 1 / (q : ℚ))) =
            (2436804899441023485638191 / 2436777998648884349370368 : ℚ) / (1 + 1 / (u : ℚ)) := by
        intro u hu hup
        have hunot : u ∉ K2 := (by decide : ∀ x ∈ ({228223,263167} : Finset ℕ), x ∉ K2) u hu
        have hus : u ∈ P \ K2 := Finset.mem_sdiff.mpr ⟨hup, hunot⟩
        have hsd : P \ insert u K2 = (P \ K2).erase u := by
          ext q; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [hsd]
        have hmul := Finset.mul_prod_erase (P \ K2) (fun q : ℕ => (1 + 1 / (q : ℚ))) hus
        have hpos : (0 : ℚ) < 1 + 1 / (u : ℚ) := by positivity
        rw [eq_div_iff hpos.ne']
        calc _ = (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) *
                ((1 + 1 / (u : ℚ)) * ∏ q ∈ (P \ K2).erase u, (1 + 1 / (q : ℚ))) := by ring
             _ = (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) * (∏ q ∈ P \ K2, (1 + 1 / (q : ℚ))) := by rw [hmul]
             _ = _ := hrrK2
      rcases hu_ex with h228223 | h263167
      · let S4a : Finset ℕ := insert 228223 K2
        have hS4a : S4a ⊆ P := Finset.insert_subset h228223 hK2
        have hgap4a : ∀ q ∈ P, q ∉ S4a → 138130 ≤ q := fun q hq hqnot =>
          (by decide : 138130 ≤ 150201).trans
            (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset
              (R := 623815167654114393438814208/311909660440341392575886071) pr bal hS4a (by decide +kernel) (by norm_num) (by decide) (by norm_num) hq hqnot)
        have hlen4a : (311909660440341392575886071 : ℕ).primeFactorsList.length ≤ 7 := by
          have hf : (311909660440341392575886071 : ℕ) = (((((991 * 16381) * 19531) * 32887) * 131071) * 228223) := by decide
          rw [hf, primeFactorsList_len_mul_prime (by decide) (by norm_num),
            primeFactorsList_len_mul_prime (by decide) (by norm_num),
            primeFactorsList_len_mul_prime (by decide) (by norm_num),
            primeFactorsList_len_mul_prime (by decide) (by norm_num),
            primeFactorsList_len_mul_prime (by decide) (by norm_num),
            Nat.primeFactorsList_prime (by norm_num)]
          simp
        have hexp4a : 102585 * 2 ^ (a / 8).primeFactors.card ≤ 2 * (e + 718095) :=
          exp_bound_of_subset (g := 828028343132014605) (num_r := 623815167654114393438814208) (den_r := 311909660440341392575886071)
            (c_min := 102585) (Unum := 9961165) (k_max := 7) pr hS4a bal am (by decide) (by decide) (by decide) (by decide)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (fun _ _ _ l u => gap_102585 l u) hlen4a
        exact (h4 n h rep e1024 eforb am large no607 hK2 hno8221 h16447 aexcl cov 228223 (by decide) h228223 hgap4a (peel_K2 228223 (by decide) h228223) hexp4a).trans
          ((le_max_right B3 B4).trans ((le_max_right B2 _).trans (le_max_right B1 _)))
      · let S4b : Finset ℕ := insert 263167 K2
        have hS4b : S4b ⊆ P := Finset.insert_subset h263167 hK2
        have hgap4b : ∀ q ∈ P, q ∉ S4b → 138130 ≤ q := fun q hq hqnot =>
          OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset
            (R := 1282563984696859192910202011648/641286634971195827644945810897) pr bal hS4b (by decide +kernel) (by norm_num) (by decide) (by norm_num) hq hqnot
        have hlen4b : (641286634971195827644945810897 : ℕ).primeFactorsList.length ≤ 7 := by
          have hf : (641286634971195827644945810897 : ℕ) = ((((((991 * 1783) * 16381) * 19531) * 32887) * 131071) * 263167) := by decide
          rw [hf, primeFactorsList_len_mul_prime (by decide) (by norm_num),
            primeFactorsList_len_mul_prime (by decide) (by norm_num),
            primeFactorsList_len_mul_prime (by decide) (by norm_num),
            primeFactorsList_len_mul_prime (by decide) (by norm_num),
            primeFactorsList_len_mul_prime (by decide) (by norm_num),
            primeFactorsList_len_mul_prime (by decide) (by norm_num),
            Nat.primeFactorsList_prime (by norm_num)]
          simp
        have hexp4b : 102585 * 2 ^ (a / 8).primeFactors.card ≤ 2 * (e + 718095) :=
          exp_bound_of_subset (g := 464401762833435) (num_r := 1282563984696859192910202011648) (den_r := 641286634971195827644945810897)
            (c_min := 102585) (Unum := 9961165) (k_max := 7) pr hS4b bal am (by decide) (by decide) (by decide) (by decide)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (fun _ _ _ l u => gap_102585 l u) hlen4b
        exact (h4 n h rep e1024 eforb am large no607 hK2 hno8221 h16447 aexcl cov 263167 (by decide) h263167 hgap4b (peel_K2 263167 (by decide) h263167) hexp4b).trans
          ((le_max_right B3 B4).trans ((le_max_right B2 _).trans (le_max_right B1 _)))
  · -- Branch H2: s = 16447
    have hno8221 : 8221 ∉ P := fun yes =>
      (by decide : ¬ 16447 ≤ 8221) (sleast 8221 yes (by decide))
    have hno16381 : 16381 ∉ P := fun yes =>
      (by decide : ¬ 16447 ≤ 16381) (sleast 16381 yes (by decide))
    have hK16447 : ({3,5,7,19,31,223,991,1783,4111,8191,16447} : Finset ℕ) ⊆ P :=
      (by decide +kernel : ({3,5,7,19,31,223,991,1783,4111,8191,16447} : Finset ℕ) ⊆ insert 16447 K).trans
        (Finset.insert_subset_iff.mpr ⟨sp, subK⟩)
    have h19531 : 19531 ∈ P := by
      by_contra hno
      apply force_19531_of_16447 pr zP large he4 bal hK16447
      · intro q hq hqnot
        have hqK : q ∉ K := fun hqK => hqnot (by
          have : K ⊆ ({3,5,7,19,31,223,991,1783,4111,8191,16447} : Finset ℕ) := by decide +kernel
          exact this hqK)
        have hqne : q ≠ 16447 := fun eq => by subst eq; exact hqnot (by decide)
        have hle := sleast q hq (hKe ▸ hqK)
        omega
      · intro q hq; simp only [Finset.mem_singleton] at hq; exact hq ▸ hno
    have hK16447_19531 : ({3,5,7,19,31,223,991,1783,4111,8191,16447,19531} : Finset ℕ) ⊆ P :=
      (by decide +kernel : ({3,5,7,19,31,223,991,1783,4111,8191,16447,19531} : Finset ℕ) ⊆ insert 19531 ({3,5,7,19,31,223,991,1783,4111,8191,16447} : Finset ℕ)).trans
        (Finset.insert_subset_iff.mpr ⟨h19531, hK16447⟩)
    have h32887 : 32887 ∈ P := by
      by_contra hno
      apply force_32887_of_16447 pr zP large he4 bal hK16447_19531
      · intro q hq hqnot
        exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset
          (R := 38223385354782914904064/19112635298910492957421) pr bal hK16447_19531 (by decide +kernel) (by norm_num) (by decide) (by norm_num) hq hqnot
      · intro q hq; simp only [Finset.mem_singleton] at hq; exact hq ▸ hno
    let S2 : Finset ℕ := {3,5,7,19,31,223,991,1783,4111,8191,16447,19531,32887}
    have hS2 : S2 ⊆ P :=
      (by decide +kernel : S2 ⊆ insert 32887 ({3,5,7,19,31,223,991,1783,4111,8191,16447,19531} : Finset ℕ)).trans
        (Finset.insert_subset_iff.mpr ⟨h32887, hK16447_19531⟩)
    have hgap2 : ∀ q ∈ P, q ∉ S2 → 52871 ≤ q := fun q hq hqnot =>
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset
        (R := 305787082838263319232512/152896433246234342469157) pr bal hS2 (by decide +kernel) (by norm_num) (by decide) (by norm_num) hq hqnot
    have hrr2 : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) * (∏ q ∈ P \ S2, (1 + 1 / (q : ℚ))) =
        (152896433246234342469157 / 152893541419131659616256 : ℚ) := by
      have := residual_ratio_of_subset (num_r := 305787082838263319232512) (den_r := 152896433246234342469157) pr bal hS2
        (by decide) (by decide) (by decide +kernel)
      convert this using 1; norm_num
    have hlen2 : (152896433246234342469157 : ℕ).primeFactorsList.length ≤ 6 := by
      have hf : (152896433246234342469157 : ℕ) = (((((991 * 1783) * 8191) * 16447) * 19531) * 32887) := by decide
      rw [hf, primeFactorsList_len_mul_prime (by decide) (by norm_num),
        primeFactorsList_len_mul_prime (by decide) (by norm_num),
        primeFactorsList_len_mul_prime (by decide) (by norm_num),
        primeFactorsList_len_mul_prime (by decide) (by norm_num),
        primeFactorsList_len_mul_prime (by decide) (by norm_num),
        Nat.primeFactorsList_prime (by norm_num)]
      simp
    have hexp2 : 40180 * 2 ^ (a / 8).primeFactors.card ≤ 2 * (e + 241080) :=
      exp_bound_of_subset (g := 56696589285) (num_r := 305787082838263319232512) (den_r := 152896433246234342469157)
        (c_min := 40180) (Unum := 9961281) (k_max := 6) pr hS2 bal am (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (fun _ _ _ l u => gap_40180 l u) hlen2
    exact (h2 n h rep e1024 eforb am large no607 hS2 hno8221 hno16381 aexcl cov hgap2 hrr2 hexp2).trans
      ((le_max_left B2 _).trans (le_max_right B1 _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
