import OMAStatements.S_oeis_a341541
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Finset.Basic

/-! An explicit island of 13 composite cells, enclosed by 12 primes.
Each primality certificate factors p-1 and verifies multiplicative order
in ZMod p. All modular exponentiations are checked by the kernel. -/

namespace OMA.S_oeis_a341541.Island

def modPow (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | t+1, k =>
    let h := modPow p a t (k/2)
    (h*h*(if k%2 = 0 then 1 else a%p)) % p

lemma cast_modPow (p a t k : ℕ) (hk : k < 2^t) :
    ((modPow p a t k : ℕ) : ZMod p) = (a : ZMod p)^k := by
  induction t generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this, modPow, ZMod.natCast_mod]
  | succ t ih =>
    rw [pow_succ] at hk
    have half := ih (k/2) (by omega)
    have decomp : k = k/2*2+k%2 := by omega
    conv_rhs => rw [decomp, pow_add, pow_mul]
    simp only [modPow, ZMod.natCast_mod, Nat.cast_mul, half]
    rcases (show k%2=0 ∨ k%2=1 by omega) with h | h <;>
      simp [h, pow_two, ZMod.natCast_mod]

def test (p a k : ℕ) : Bool := modPow p a 64 k % p == 1 % p

lemma test_iff (p a k : ℕ) (hk : k < 2^64) :
    test p a k = true ↔ (a : ZMod p)^k = 1 := by
  rw [← cast_modPow p a 64 k hk]
  simpa only [test, beq_iff_eq, Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff' (modPow p a 64 k) 1 p).symm

lemma listed {q : ℕ} (hq : q.Prime) (fs : List ℕ)
    (hp : ∀ b ∈ fs, Nat.Prime b) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons b bs ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hp b (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun k hk => hp k (by simp [hk])) h))

set_option maxRecDepth 4096 in
lemma certificate (p g : ℕ) (fs : List ℕ) (size : p-1 < 2^64)
    (factorization : fs.prod = p-1) (primes : ∀ b ∈ fs, Nat.Prime b)
    (full : test p g (p-1) = true)
    (proper : fs.all (fun b => !(test p g ((p-1)/b))) = true) : p.Prime := by
  apply lucas_primality p (g : ZMod p) ((test_iff _ _ _ size).mp full)
  intro q hq hd he
  rw [← factorization] at hd
  have h := List.all_eq_true.mp proper q (listed hq fs primes hd)
  have k := (test_iff p g ((p-1)/q) (lt_of_le_of_lt (Nat.div_le_self _ _) size)).mpr he
  simp [k] at h

lemma cert (p g : ℕ) (fs : List ℕ) (primes : ∀ b ∈ fs, Nat.Prime b)
    (size : p-1 < 2^64 := by decide) (factorization : fs.prod = p-1 := by decide)
    (full : test p g (p-1) = true := by decide)
    (proper : fs.all (fun b => !(test p g ((p-1)/b))) = true := by decide) : p.Prime :=
  certificate p g fs size factorization primes full proper

lemma prime_2 : Nat.Prime 2 := by norm_num

lemma prime_3 : Nat.Prime 3 := by norm_num

lemma prime_139 : Nat.Prime 139 := by norm_num

lemma prime_47 : Nat.Prime 47 := by norm_num

lemma prime_7 : Nat.Prime 7 := by norm_num

set_option maxRecDepth 4096 in
lemma prime_91463 : Nat.Prime 91463 := by
  apply cert 91463 5 [2, 7, 47, 139] _
  simp [prime_2, prime_7, prime_47, prime_139]

lemma prime_26539 : Nat.Prime 26539 := by norm_num

lemma prime_857 : Nat.Prime 857 := by norm_num

set_option maxRecDepth 4096 in
lemma prime_99850916608753 : Nat.Prime 99850916608753 := by
  apply cert 99850916608753 5 [2, 2, 2, 2, 3, 857, 26539, 91463] _
  simp [prime_2, prime_3, prime_857, prime_26539, prime_91463]

lemma prime_13 : Nat.Prime 13 := by norm_num

set_option maxRecDepth 4096 in
lemma prime_1017680542076410577 : Nat.Prime 1017680542076410577 := by
  apply cert 1017680542076410577 3 [2, 2, 2, 2, 7, 7, 13, 99850916608753] _
  simp [prime_2, prime_7, prime_13, prime_99850916608753]

lemma prime_419 : Nat.Prime 419 := by norm_num

lemma prime_67 : Nat.Prime 67 := by norm_num

lemma prime_5 : Nat.Prime 5 := by norm_num

lemma prime_41 : Nat.Prime 41 := by norm_num

lemma prime_2243 : Nat.Prime 2243 := by norm_num

lemma prime_29 : Nat.Prime 29 := by norm_num

lemma prime_31 : Nat.Prime 31 := by norm_num

set_option maxRecDepth 4096 in
lemma prime_12098743 : Nat.Prime 12098743 := by
  apply cert 12098743 3 [2, 3, 29, 31, 2243] _
  simp [prime_2, prime_3, prime_29, prime_31, prime_2243]

set_option maxRecDepth 4096 in
lemma prime_6979401874411 : Nat.Prime 6979401874411 := by
  apply cert 6979401874411 3 [2, 3, 5, 7, 41, 67, 12098743] _
  simp [prime_2, prime_3, prime_5, prime_7, prime_41, prime_67, prime_12098743]

set_option maxRecDepth 4096 in
lemma prime_1017680546111616733 : Nat.Prime 1017680546111616733 := by
  apply cert 1017680546111616733 2 [2, 2, 3, 29, 419, 6979401874411] _
  simp [prime_2, prime_3, prime_29, prime_419, prime_6979401874411]

lemma prime_9829 : Nat.Prime 9829 := by norm_num

set_option maxRecDepth 4096 in
lemma prime_530767 : Nat.Prime 530767 := by
  apply cert 530767 3 [2, 3, 3, 3, 9829] _
  simp [prime_2, prime_3, prime_9829]

set_option maxRecDepth 4096 in
lemma prime_50953633 : Nat.Prime 50953633 := by
  apply cert 50953633 7 [2, 2, 2, 2, 2, 3, 530767] _
  simp [prime_2, prime_3, prime_530767]

lemma prime_37 : Nat.Prime 37 := by norm_num

lemma prime_113 : Nat.Prime 113 := by norm_num

lemma prime_9749 : Nat.Prime 9749 := by norm_num

set_option maxRecDepth 4096 in
lemma prime_1017680546111616731 : Nat.Prime 1017680546111616731 := by
  apply cert 1017680546111616731 2 [2, 5, 7, 7, 37, 113, 9749, 50953633] _
  simp [prime_2, prime_5, prime_7, prime_37, prime_113, prime_9749, prime_50953633]

lemma prime_11657 : Nat.Prime 11657 := by norm_num

lemma prime_5693 : Nat.Prime 5693 := by norm_num

lemma prime_53 : Nat.Prime 53 := by norm_num

set_option maxRecDepth 4096 in
lemma prime_7241497 : Nat.Prime 7241497 := by
  apply cert 7241497 5 [2, 2, 2, 3, 53, 5693] _
  simp [prime_2, prime_3, prime_53, prime_5693]

set_option maxRecDepth 4096 in
lemma prime_675313044233 : Nat.Prime 675313044233 := by
  apply cert 675313044233 3 [2, 2, 2, 11657, 7241497] _
  simp [prime_2, prime_11657, prime_7241497]

set_option maxRecDepth 4096 in
lemma prime_1350626088467 : Nat.Prime 1350626088467 := by
  apply cert 1350626088467 2 [2, 675313044233] _
  simp [prime_2, prime_675313044233]

lemma prime_47093 : Nat.Prime 47093 := by norm_num

set_option maxRecDepth 4096 in
lemma prime_1017680550146822897 : Nat.Prime 1017680550146822897 := by
  apply cert 1017680550146822897 3 [2, 2, 2, 2, 47093, 1350626088467] _
  simp [prime_2, prime_47093, prime_1350626088467]

lemma prime_83 : Nat.Prime 83 := by norm_num

lemma prime_5273 : Nat.Prime 5273 := by norm_num

lemma prime_11 : Nat.Prime 11 := by norm_num

set_option maxRecDepth 4096 in
lemma prime_580031 : Nat.Prime 580031 := by
  apply cert 580031 7 [2, 5, 11, 5273] _
  simp [prime_2, prime_5, prime_11, prime_5273]

set_option maxRecDepth 4096 in
lemma prime_122966573 : Nat.Prime 122966573 := by
  apply cert 122966573 2 [2, 2, 53, 580031] _
  simp [prime_2, prime_53, prime_580031]

set_option maxRecDepth 4096 in
lemma prime_653198435777 : Nat.Prime 653198435777 := by
  apply cert 653198435777 3 [2, 2, 2, 2, 2, 2, 83, 122966573] _
  simp [prime_2, prime_83, prime_122966573]

set_option maxRecDepth 4096 in
lemma prime_1017680550146822893 : Nat.Prime 1017680550146822893 := by
  apply cert 1017680550146822893 5 [2, 2, 3, 11, 11, 29, 37, 653198435777] _
  simp [prime_2, prime_3, prime_11, prime_29, prime_37, prime_653198435777]

lemma prime_353 : Nat.Prime 353 := by norm_num

lemma prime_9203 : Nat.Prime 9203 := by norm_num

set_option maxRecDepth 4096 in
lemma prime_110437 : Nat.Prime 110437 := by
  apply cert 110437 2 [2, 2, 3, 9203] _
  simp [prime_2, prime_3, prime_9203]

lemma prime_2803 : Nat.Prime 2803 := by norm_num

set_option maxRecDepth 4096 in
lemma prime_112121 : Nat.Prime 112121 := by
  apply cert 112121 3 [2, 2, 2, 5, 2803] _
  simp [prime_2, prime_5, prime_2803]

lemma prime_89 : Nat.Prime 89 := by norm_num

lemma prime_109 : Nat.Prime 109 := by norm_num

set_option maxRecDepth 4096 in
lemma prime_58207 : Nat.Prime 58207 := by
  apply cert 58207 5 [2, 3, 89, 109] _
  simp [prime_2, prime_3, prime_89, prime_109]

set_option maxRecDepth 4096 in
lemma prime_1017680554182029069 : Nat.Prime 1017680554182029069 := by
  apply cert 1017680554182029069 2 [2, 2, 353, 58207, 110437, 112121] _
  simp [prime_2, prime_353, prime_58207, prime_110437, prime_112121]

lemma prime_199 : Nat.Prime 199 := by norm_num

lemma prime_3079 : Nat.Prime 3079 := by norm_num

set_option maxRecDepth 4096 in
lemma prime_120093317 : Nat.Prime 120093317 := by
  apply cert 120093317 2 [2, 2, 7, 7, 199, 3079] _
  simp [prime_2, prime_7, prime_199, prime_3079]

lemma prime_487 : Nat.Prime 487 := by norm_num

set_option maxRecDepth 4096 in
lemma prime_51481 : Nat.Prime 51481 := by
  apply cert 51481 17 [2, 2, 2, 3, 3, 5, 11, 13] _
  simp [prime_2, prime_3, prime_5, prime_11, prime_13]

set_option maxRecDepth 4096 in
lemma prime_1017680554182029063 : Nat.Prime 1017680554182029063 := by
  apply cert 1017680554182029063 5 [2, 13, 13, 487, 51481, 120093317] _
  simp [prime_2, prime_13, prime_487, prime_51481, prime_120093317]

set_option maxRecDepth 4096 in
lemma prime_1065601 : Nat.Prime 1065601 := by
  apply cert 1065601 14 [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 37] _
  simp [prime_2, prime_3, prime_5, prime_37]

lemma prime_24571 : Nat.Prime 24571 := by norm_num

lemma prime_683 : Nat.Prime 683 := by norm_num

lemma prime_347 : Nat.Prime 347 := by norm_num

set_option maxRecDepth 4096 in
lemma prime_477514828823 : Nat.Prime 477514828823 := by
  apply cert 477514828823 5 [2, 41, 347, 683, 24571] _
  simp [prime_2, prime_41, prime_347, prime_683, prime_24571]

set_option maxRecDepth 4096 in
lemma prime_1017680558217235247 : Nat.Prime 1017680558217235247 := by
  apply cert 1017680558217235247 5 [2, 1065601, 477514828823] _
  simp [prime_2, prime_1065601, prime_477514828823]

lemma prime_12379 : Nat.Prime 12379 := by norm_num

set_option maxRecDepth 4096 in
lemma prime_7353127 : Nat.Prime 7353127 := by
  apply cert 7353127 5 [2, 3, 3, 3, 11, 12379] _
  simp [prime_2, prime_3, prime_11, prime_12379]

lemma prime_32059 : Nat.Prime 32059 := by norm_num

set_option maxRecDepth 4096 in
lemma prime_320591 : Nat.Prime 320591 := by
  apply cert 320591 17 [2, 5, 32059] _
  simp [prime_2, prime_5, prime_32059]

lemma prime_211 : Nat.Prime 211 := by norm_num

set_option maxRecDepth 4096 in
lemma prime_1017680558217235243 : Nat.Prime 1017680558217235243 := by
  apply cert 1017680558217235243 2 [2, 3, 11, 31, 211, 320591, 7353127] _
  simp [prime_2, prime_3, prime_11, prime_31, prime_211, prime_320591, prime_7353127]

lemma prime_971 : Nat.Prime 971 := by norm_num

lemma prime_79 : Nat.Prime 79 := by norm_num

lemma prime_467 : Nat.Prime 467 := by norm_num

lemma prime_32869 : Nat.Prime 32869 := by norm_num

set_option maxRecDepth 4096 in
lemma prime_131477 : Nat.Prime 131477 := by
  apply cert 131477 2 [2, 2, 32869] _
  simp [prime_2, prime_32869]

lemma prime_3001 : Nat.Prime 3001 := by norm_num

set_option maxRecDepth 4096 in
lemma prime_1017680562252441433 : Nat.Prime 1017680562252441433 := by
  apply cert 1017680562252441433 5 [2, 2, 2, 3, 3, 79, 467, 971, 3001, 131477] _
  simp [prime_2, prime_3, prime_79, prime_467, prime_971, prime_3001, prime_131477]

lemma prime_179 : Nat.Prime 179 := by norm_num

lemma prime_27103 : Nat.Prime 27103 := by norm_num

set_option maxRecDepth 4096 in
lemma prime_3523391 : Nat.Prime 3523391 := by
  apply cert 3523391 7 [2, 5, 13, 27103] _
  simp [prime_2, prime_5, prime_13, prime_27103]

set_option maxRecDepth 4096 in
lemma prime_2522747957 : Nat.Prime 2522747957 := by
  apply cert 2522747957 2 [2, 2, 179, 3523391] _
  simp [prime_2, prime_179, prime_3523391]

set_option maxRecDepth 4096 in
lemma prime_544913558713 : Nat.Prime 544913558713 := by
  apply cert 544913558713 5 [2, 2, 2, 3, 3, 3, 2522747957] _
  simp [prime_2, prime_3, prime_2522747957]

lemma prime_23 : Nat.Prime 23 := by norm_num

set_option maxRecDepth 4096 in
lemma prime_25066023700799 : Nat.Prime 25066023700799 := by
  apply cert 25066023700799 7 [2, 23, 544913558713] _
  simp [prime_2, prime_23, prime_544913558713]

set_option maxRecDepth 4096 in
lemma prime_501320474015981 : Nat.Prime 501320474015981 := by
  apply cert 501320474015981 2 [2, 2, 5, 25066023700799] _
  simp [prime_2, prime_5, prime_25066023700799]

set_option maxRecDepth 4096 in
lemma prime_1017680562252441431 : Nat.Prime 1017680562252441431 := by
  apply cert 1017680562252441431 7 [2, 5, 7, 29, 501320474015981] _
  simp [prime_2, prime_5, prime_7, prime_29, prime_501320474015981]

lemma prime_1889 : Nat.Prime 1889 := by norm_num

lemma prime_6287 : Nat.Prime 6287 := by norm_num

set_option maxRecDepth 4096 in
lemma prime_100049 : Nat.Prime 100049 := by
  apply cert 100049 6 [2, 2, 2, 2, 13, 13, 37] _
  simp [prime_2, prime_13, prime_37]

lemma prime_181 : Nat.Prime 181 := by norm_num

set_option maxRecDepth 4096 in
lemma prime_5591651463118943 : Nat.Prime 5591651463118943 := by
  apply cert 5591651463118943 5 [2, 13, 181, 1889, 6287, 100049] _
  simp [prime_2, prime_13, prime_181, prime_1889, prime_6287, prime_100049]

set_option maxRecDepth 4096 in
lemma prime_1017680566287647627 : Nat.Prime 1017680566287647627 := by
  apply cert 1017680566287647627 5 [2, 7, 13, 5591651463118943] _
  simp [prime_2, prime_7, prime_13, prime_5591651463118943]


def pt (x y : ℤ) : Point := (490354099+x,504400772+y)
def center := pt 0 0

def interior : List Point := [
    pt 0 0, pt 0 (-1), pt (-1) 0, pt 1 0, pt 0 1, pt 0 (-2), pt (-1) (-1), pt 1 (-1), pt (-2) 0, pt 2 0, pt (-1) 1, pt 1 1, pt 0 2]

def wall : List Point := [
    pt 0 (-3), pt (-1) (-2), pt 1 (-2), pt (-2) (-1), pt 2 (-1), pt (-3) 0, pt 3 0, pt (-2) 1, pt 2 1, pt (-1) 2, pt 1 2, pt 0 3]

def wallValues : List ℕ := [1017680542076410577, 1017680546111616733, 1017680546111616731, 1017680550146822897, 1017680550146822893, 1017680554182029069, 1017680554182029063, 1017680558217235247, 1017680558217235243, 1017680562252441433, 1017680562252441431, 1017680566287647627]

lemma wall_prime (q : Point) (hq : q ∈ wall) : (label q).Prime := by
  have hm := List.mem_map_of_mem (f := label) hq
  rw [show wall.map label = wallValues by decide] at hm
  have h : ∀ v ∈ wallValues, Nat.Prime v := by
    simp [wallValues, prime_1017680542076410577, prime_1017680546111616733, prime_1017680546111616731, prime_1017680550146822897, prime_1017680550146822893, prime_1017680554182029069, prime_1017680554182029063, prime_1017680558217235247, prime_1017680558217235243, prime_1017680562252441433, prime_1017680562252441431, prime_1017680566287647627]
  exact h _ hm

lemma safe (q : Point) (hq : q ∈ interior) : ¬ (label q).Prime := by
  have small : ∀ p ∈ interior, 5 < label p ∧ (2 ∣ label p ∨ 3 ∣ label p ∨ 5 ∣ label p) := by decide
  obtain ⟨bound, h | h | h⟩ := small q hq <;>
    exact Nat.not_prime_of_dvd_of_lt h (by decide) (by omega)

lemma stays {p q : Point} (hp : p ∈ interior) (h : step p q) : q ∈ interior := by
  have fence : ∀ a ∈ interior, ∀ b ∈ neighbors a, b ∈ interior ∨ b ∈ wall := by decide
  exact (fence p hp q h.1).resolve_right (fun hw => h.2.2 (wall_prime q hw))

lemma can_reach {q : Point} (hq : q ∈ interior) : q ∈ component center := by
  have h : ∀ c ∈ interior, c = center ∨ c ∈ neighbors center ∨
      ∃ b ∈ neighbors center, b ∈ interior ∧ c ∈ neighbors b := by decide
  have hc : center ∈ interior := by decide
  rcases h q hq with he | hd | ⟨b, hb, hi, hq'⟩
  · exact he ▸ Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨hd, safe _ hc, safe _ hq⟩
  · exact (Relation.ReflTransGen.single (show step center b from ⟨hb, safe _ hc, safe _ hi⟩)).tail
      ⟨hq', safe _ hi, safe _ hq⟩

lemma trapped {q : Point} (hq : q ∈ component center) : q ∈ interior := by
  change Relation.ReflTransGen step center q at hq
  induction hq with
  | refl => decide
  | tail _ h ih => exact stays ih h

lemma component_has_thirteen :
    component center = (interior.toFinset : Set Point) ∧ interior.toFinset.card = 13 := by
  constructor
  · ext q
    simpa using (show q ∈ component center ↔ q ∈ interior from ⟨trapped, can_reach⟩)
  · decide

lemma counterexample : ¬ (type_of% @OMA.S_oeis_a341541.main) := by
  intro conjecture
  have hf : (component center).Finite := component_has_thirteen.1 ▸ interior.toFinset.finite_toSet
  have outside : (0,0) ∉ component center :=
    fun h => (show (0,0) ∉ interior by decide) (trapped h)
  have bad := conjecture center (safe _ (by decide)) hf outside (pt 1 0) (can_reach (by decide))
  exact (show pt 1 0 ≠ center by decide) bad

end OMA.S_oeis_a341541.Island

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a341541.main) :=
  OMA.S_oeis_a341541.Island.counterexample
