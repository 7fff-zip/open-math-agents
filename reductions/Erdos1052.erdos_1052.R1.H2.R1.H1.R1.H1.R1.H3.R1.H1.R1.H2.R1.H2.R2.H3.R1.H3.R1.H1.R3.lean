import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H3.R1.H3.R1.H1.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H3.R1.H3.R1.H1
-- Credit: @athenasgarden
-- Split on the height t: the statement itself singles out t=0 (fixed seed 257, with its long
-- exclusion list for p) and t=11 (its own p!=3 premise); the third case is every other height.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R3

def H1 : Prop :=
  ∀ t p : ℕ, t=0 → p.Prime → p≠2 → (t≠0 ∨ p∉({5,23}:Finset ℕ)) →
  ¬p∣2^(8*2^t)+1 → t+3∉({4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,21,23,25,26,27,29,30,32,36,38,39,42,52,55,58}:Finset ℕ) → (t=0 → p∉({3,7,11,13,17,19,29,31,37,43,47,59,67,71,73,79,89,97,101,103,107,131,137,163,173,179,193,197,199,211,223,227,233,239,257,263,277,307,317,331,353,383,389,397,409,419,443,449,463,479,487,503,523,547,571,613,641,673,701,751,757,769,821,827,857,881,907,941,953,1013,1091,1151,1193,1223,1229,1237,1283,1289,1303,1319,1427,1471,1483,1499,1511,1553,1559,1567,1571,1583,1621,1627,1657,1667,1693,1721,1733,1777,1789,1831,1873,1879,1907,1913,1933,1951,1993,2003,2063,2089,2099,2137,2207,2243,2281,2293,2297,2309,2311,2339,2347,2371,2381,2393,2411,2417,2459,2467,2473}:Finset ℕ)) → (t=11 → p≠3) →
  let D := fun j : ℕ => 2^(8*2^t*p^j)+1
  let Q := fun j : ℕ => D (j+1)/D j
  let B : ℕ := 3^764+1
  let C := fun d : ℕ =>
    let U := (Finset.Icc 4 d).filter Nat.Prime
    U.filter (fun r => ∀ S∈U.powerset, d.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S, (q+1).primeFactors.filter (3<·) ⊆ S) → r∈S)
  let L := fun d : ℕ => d*∏q∈C d,(q+1)
  (∀ i j : ℕ, i < j → Disjoint (C (Q i)) (C (Q j))) →
  (∀ n : ℕ, ((Finset.range n).filter (fun j => 0<(L (Q j)).factorization 3)).card≤763) →
  (∀ M : ℕ, ∃ N, ∀ j≥N, (∀ r∈C (Q j), M<r ∧ r%3=1) ∧
    ∃ h : (C (Q j)).Nonempty, ∃ e : ℕ,e.Prime ∧ (C (Q j)).min' h+1=2^e) →
  (∃ K, ∀ j≥K,(Q j).Prime) →
  ∃ j : ℕ, 0<j ∧ ¬ (Disjoint (C (D j)) (C B) ∧ (L (D j)).factorization 3+(L B).factorization 3≤764 ∧
    (∀ r∈C (D j),(L (D j)).factorization r≤1) ∧ (∀ r∈C B,(L B).factorization r≤1))

def H2 : Prop :=
  ∀ t p : ℕ, t=11 → p.Prime → p≠2 → (t≠0 ∨ p∉({5,23}:Finset ℕ)) →
  ¬p∣2^(8*2^t)+1 → t+3∉({4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,21,23,25,26,27,29,30,32,36,38,39,42,52,55,58}:Finset ℕ) → (t=0 → p∉({3,7,11,13,17,19,29,31,37,43,47,59,67,71,73,79,89,97,101,103,107,131,137,163,173,179,193,197,199,211,223,227,233,239,257,263,277,307,317,331,353,383,389,397,409,419,443,449,463,479,487,503,523,547,571,613,641,673,701,751,757,769,821,827,857,881,907,941,953,1013,1091,1151,1193,1223,1229,1237,1283,1289,1303,1319,1427,1471,1483,1499,1511,1553,1559,1567,1571,1583,1621,1627,1657,1667,1693,1721,1733,1777,1789,1831,1873,1879,1907,1913,1933,1951,1993,2003,2063,2089,2099,2137,2207,2243,2281,2293,2297,2309,2311,2339,2347,2371,2381,2393,2411,2417,2459,2467,2473}:Finset ℕ)) → (t=11 → p≠3) →
  let D := fun j : ℕ => 2^(8*2^t*p^j)+1
  let Q := fun j : ℕ => D (j+1)/D j
  let B : ℕ := 3^764+1
  let C := fun d : ℕ =>
    let U := (Finset.Icc 4 d).filter Nat.Prime
    U.filter (fun r => ∀ S∈U.powerset, d.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S, (q+1).primeFactors.filter (3<·) ⊆ S) → r∈S)
  let L := fun d : ℕ => d*∏q∈C d,(q+1)
  (∀ i j : ℕ, i < j → Disjoint (C (Q i)) (C (Q j))) →
  (∀ n : ℕ, ((Finset.range n).filter (fun j => 0<(L (Q j)).factorization 3)).card≤763) →
  (∀ M : ℕ, ∃ N, ∀ j≥N, (∀ r∈C (Q j), M<r ∧ r%3=1) ∧
    ∃ h : (C (Q j)).Nonempty, ∃ e : ℕ,e.Prime ∧ (C (Q j)).min' h+1=2^e) →
  (∃ K, ∀ j≥K,(Q j).Prime) →
  ∃ j : ℕ, 0<j ∧ ¬ (Disjoint (C (D j)) (C B) ∧ (L (D j)).factorization 3+(L B).factorization 3≤764 ∧
    (∀ r∈C (D j),(L (D j)).factorization r≤1) ∧ (∀ r∈C B,(L B).factorization r≤1))

def H3 : Prop :=
  ∀ t p : ℕ, t≠0 → t≠11 → p.Prime → p≠2 → (t≠0 ∨ p∉({5,23}:Finset ℕ)) →
  ¬p∣2^(8*2^t)+1 → t+3∉({4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,21,23,25,26,27,29,30,32,36,38,39,42,52,55,58}:Finset ℕ) → (t=0 → p∉({3,7,11,13,17,19,29,31,37,43,47,59,67,71,73,79,89,97,101,103,107,131,137,163,173,179,193,197,199,211,223,227,233,239,257,263,277,307,317,331,353,383,389,397,409,419,443,449,463,479,487,503,523,547,571,613,641,673,701,751,757,769,821,827,857,881,907,941,953,1013,1091,1151,1193,1223,1229,1237,1283,1289,1303,1319,1427,1471,1483,1499,1511,1553,1559,1567,1571,1583,1621,1627,1657,1667,1693,1721,1733,1777,1789,1831,1873,1879,1907,1913,1933,1951,1993,2003,2063,2089,2099,2137,2207,2243,2281,2293,2297,2309,2311,2339,2347,2371,2381,2393,2411,2417,2459,2467,2473}:Finset ℕ)) → (t=11 → p≠3) →
  let D := fun j : ℕ => 2^(8*2^t*p^j)+1
  let Q := fun j : ℕ => D (j+1)/D j
  let B : ℕ := 3^764+1
  let C := fun d : ℕ =>
    let U := (Finset.Icc 4 d).filter Nat.Prime
    U.filter (fun r => ∀ S∈U.powerset, d.primeFactors.filter (3<·) ⊆ S →
      (∀ q∈S, (q+1).primeFactors.filter (3<·) ⊆ S) → r∈S)
  let L := fun d : ℕ => d*∏q∈C d,(q+1)
  (∀ i j : ℕ, i < j → Disjoint (C (Q i)) (C (Q j))) →
  (∀ n : ℕ, ((Finset.range n).filter (fun j => 0<(L (Q j)).factorization 3)).card≤763) →
  (∀ M : ℕ, ∃ N, ∀ j≥N, (∀ r∈C (Q j), M<r ∧ r%3=1) ∧
    ∃ h : (C (Q j)).Nonempty, ∃ e : ℕ,e.Prime ∧ (C (Q j)).min' h+1=2^e) →
  (∃ K, ∀ j≥K,(Q j).Prime) →
  ∃ j : ℕ, 0<j ∧ ¬ (Disjoint (C (D j)) (C B) ∧ (L (D j)).factorization 3+(L B).factorization 3≤764 ∧
    (∀ r∈C (D j),(L (D j)).factorization r≤1) ∧ (∀ r∈C B,(L B).factorization r≤1))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 t p hp hn2 guard hram hrow hmix hspec
  refine fun separated budget escape prime => ?_
  by_cases ht0 : t=0
  · exact h1 t p ht0 hp hn2 guard hram hrow hmix hspec separated budget escape prime
  by_cases ht11 : t=11
  · exact h2 t p ht11 hp hn2 guard hram hrow hmix hspec separated budget escape prime
  · exact h3 t p ht0 ht11 hp hn2 guard hram hrow hmix hspec separated budget escape prime

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R3
