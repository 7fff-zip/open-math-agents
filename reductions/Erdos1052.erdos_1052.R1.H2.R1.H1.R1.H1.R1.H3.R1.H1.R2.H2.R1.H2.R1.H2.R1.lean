import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R2.H2.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R2.H2.R1.H2.R1.H2
-- Credit: @7fff-zip
/-!
Duality between the two trees of the squarefree part.  Let D be the simple primes reachable
from a prime of 1 + 3^e and D' the others (all reachable from a prime of 2^a + 1).  Every
prime of D divides (1 + 3^e) * prod_(p in D) (p + 1), so after cancelling prod_(q in D) q in
the balance, (2^a + 1) * prod_(q in D') (q + 1) divides 2^(a+1) * 3^e * prod_(q in D') q.
Comparing sizes gives 2^(1+s) < 3^u, where s is the number of factors 2 produced by D and
u = v_3(2^a + 1) + (the number of factors 3 produced by D').  The sieve on a gives
v_3(2^a + 1) <= 3.  Hence the factors 2 of the 3-tree are bounded as soon as the factors 3
of the 2-tree are: H1 bounds those of its roots, H2 those of its strict descendants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1 (source_cover valuation_eq)

def H1 : Prop :=
  ∃ B : ℕ, ∀ (a e : ℕ) (P : Finset ℕ), 0 < a → 500 < e → e % 4 = 1 →
    (∀ p ∈ P, p.Prime ∧ 3 < p) →
    (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38,
        39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73, 74,
        76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116, 118,
        121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199,
        202, 206, 209, 211, 212, 214, 218, 223, 226, 227, 229, 233, 236, 239, 241, 244, 247,
        251, 254, 256, 257, 262, 263, 268, 269, 271, 274, 277, 278, 281, 283, 284, 292, 293,
        298, 302, 307, 311, 313, 314, 316, 317, 326, 331, 332, 334, 337, 346, 347, 349, 353,
        356, 358, 361, 367, 373, 379, 382, 383, 386, 388, 389, 394, 397, 398, 401, 404, 409,
        412, 419, 421, 422, 428, 431, 433, 436, 439, 443, 449, 452, 454, 457, 461, 463, 466,
        467, 478, 479, 482, 491} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    (¬ ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ 1 + 3 ^ e ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x + 1) r 7) →
    (∀ d ∈ ({3, 11, 17, 19, 31, 47, 59, 71, 101, 107} : Finset ℕ), ¬ d ∣ e) →
    ∀ T ⊆ P, (∀ q ∈ T, q ∣ 2 ^ a + 1) →
    ∑ q ∈ T, (q + 1).factorization 3 ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ (a e : ℕ) (P : Finset ℕ), 0 < a → 500 < e → e % 4 = 1 →
    (∀ p ∈ P, p.Prime ∧ 3 < p) →
    (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38,
        39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73, 74,
        76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116, 118,
        121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199,
        202, 206, 209, 211, 212, 214, 218, 223, 226, 227, 229, 233, 236, 239, 241, 244, 247,
        251, 254, 256, 257, 262, 263, 268, 269, 271, 274, 277, 278, 281, 283, 284, 292, 293,
        298, 302, 307, 311, 313, 314, 316, 317, 326, 331, 332, 334, 337, 346, 347, 349, 353,
        356, 358, 361, 367, 373, 379, 382, 383, 386, 388, 389, 394, 397, 398, 401, 404, 409,
        412, 419, 421, 422, 428, 431, 433, 436, 439, 443, 449, 452, 454, 457, 461, 463, 466,
        467, 478, 479, 482, 491} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    (¬ ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ 1 + 3 ^ e ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x + 1) r 7) →
    (∀ d ∈ ({3, 11, 17, 19, 31, 47, 59, 71, 101, 107} : Finset ℕ), ¬ d ∣ e) →
    ∀ T ⊆ P, (∀ q ∈ T, ¬ q ∣ 2 ^ a + 1 ∧ ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ 2 ^ a + 1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x + 1) r q) →
    ∑ q ∈ T, (q + 1).factorization 3 ≤ B

-- Any prime above 3 dividing the left side of the balance is one of the simple primes.
theorem mem_of_dvd_left {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p)
    {q : ℕ} (hq : q.Prime) (h3 : 3 < q)
    (hd : q ∣ (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1)) : q ∈ P := by
  rw [balance] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h)
      omega
  · obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h
    rw [(Nat.prime_dvd_prime_iff_eq hq (hP p hp).1).mp hqp]
    exact hp

-- Everything reachable from a prime of 1 + 3^e is one of the simple primes.
theorem reach_mem {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p)
    {r q : ℕ} (hr : r.Prime) (h3 : 3 < r) (root : r ∣ 1 + 3 ^ e)
    (path : Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x + 1) r q) :
    q ∈ P := by
  induction path with
  | refl =>
    exact mem_of_dvd_left hP balance hr h3
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right root _) _)
  | tail _ edge ih =>
    exact mem_of_dvd_left hP balance edge.1 edge.2.1
      (dvd_mul_of_dvd_right (edge.2.2.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p + 1) ih)) _)

-- The size inequality: the tree hanging from 2^a + 1 must supply enough factors 3
-- to pay for every factor 2 produced by a subfamily D closed under predecessors.
theorem dual_bound {a e : ℕ} {P : Finset ℕ} (ha : 0 < a) (he : e % 4 = 1)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p)
    (D : Finset ℕ) (hD : D ⊆ P)
    (hdiv : ∀ q ∈ D, q ∣ (1 + 3 ^ e) * ∏ p ∈ D, (p + 1)) :
    2 ^ (1 + ∑ q ∈ D, (q + 1).factorization 2) <
      3 ^ ((2 ^ a + 1).factorization 3 + ∑ q ∈ P \ D, (q + 1).factorization 3) := by
  classical
  have hval := valuation_eq ha he hP balance
  rw [← Finset.sum_sdiff hD] at hval
  obtain ⟨Y0, hY0⟩ : ∏ q ∈ D, q ∣ (1 + 3 ^ e) * ∏ p ∈ D, (p + 1) :=
    Finset.prod_primes_dvd _ (fun q hq => (hP q (hD hq)).1.prime) hdiv
  have hNpos : 0 < ∏ q ∈ D, q := Finset.prod_pos fun q hq => (hP q (hD hq)).1.pos
  have hMpos : 0 < ∏ q ∈ P \ D, q :=
    Finset.prod_pos fun q hq => (hP q (Finset.mem_sdiff.mp hq).1).1.pos
  rw [← Finset.prod_sdiff hD, ← Finset.prod_sdiff hD] at balance
  have nonzero : ∏ p ∈ P \ D, (p + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by simp)
  have first : ¬ 2 ∣ 2 ^ a + 1 := by
    have := dvd_pow_self 2 ha.ne'
    omega
  have f2 : ((2 ^ a + 1) * ∏ p ∈ P \ D, (p + 1)).factorization 2 =
      ∑ q ∈ P \ D, (q + 1).factorization 2 := by
    rw [Nat.factorization_mul (by positivity) nonzero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd first, zero_add,
      Nat.factorization_prod_apply (g := fun p => p + 1) (fun p _ => Nat.succ_ne_zero p)]
  have f3 : ((2 ^ a + 1) * ∏ p ∈ P \ D, (p + 1)).factorization 3 =
      (2 ^ a + 1).factorization 3 + ∑ q ∈ P \ D, (q + 1).factorization 3 := by
    rw [Nat.factorization_mul (by positivity) nonzero, Finsupp.add_apply,
      Nat.factorization_prod_apply (g := fun p => p + 1) (fun p _ => Nat.succ_ne_zero p)]
  have hMle : ∏ q ∈ P \ D, q ≤ ∏ p ∈ P \ D, (p + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
  generalize hX : (2 ^ a + 1) * ∏ p ∈ P \ D, (p + 1) = X at f2 f3
  generalize ∏ q ∈ P \ D, q = M at hMpos hMle balance
  generalize ∏ q ∈ D, q = N at hNpos hY0 balance
  have hXne : X ≠ 0 := by
    rw [← hX]
    exact mul_ne_zero (by positivity) nonzero
  have hXdvd : X ∣ 2 ^ (a + 1) * 3 ^ e * M := by
    refine ⟨Y0, Nat.eq_of_mul_eq_mul_right hNpos ?_⟩
    calc 2 ^ (a + 1) * 3 ^ e * M * N = 2 ^ (a + 1) * 3 ^ e * (M * N) := by ring
      _ = (2 ^ a + 1) * (1 + 3 ^ e) * ((∏ p ∈ P \ D, (p + 1)) * ∏ p ∈ D, (p + 1)) := balance.symm
      _ = (2 ^ a + 1) * (∏ p ∈ P \ D, (p + 1)) * ((1 + 3 ^ e) * ∏ p ∈ D, (p + 1)) := by ring
      _ = X * Y0 * N := by rw [hY0, hX]; ring
  obtain ⟨i, X1, h2X1, hi⟩ := Nat.exists_eq_pow_mul_and_not_dvd hXne 2 (by norm_num)
  have hX1ne : X1 ≠ 0 := by
    rintro rfl
    simp at hi
    exact hXne hi
  obtain ⟨j, m, h3m, hj⟩ := Nat.exists_eq_pow_mul_and_not_dvd hX1ne 3 (by norm_num)
  have hmX1 : m ∣ X1 := ⟨3 ^ j, by rw [hj]; ring⟩
  have hX1X : X1 ∣ X := ⟨2 ^ i, by rw [hi]; ring⟩
  have cop2 : Nat.Coprime m 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h => h2X1 (h.trans hmX1)).symm
  have cop3 : Nat.Coprime m 3 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3m).symm
  have cop : Nat.Coprime m (2 ^ (a + 1) * 3 ^ e) :=
    Nat.Coprime.mul_right (cop2.pow_right _) (cop3.pow_right _)
  have hmM : m ≤ M :=
    Nat.le_of_dvd hMpos (cop.dvd_of_dvd_mul_left ((hmX1.trans hX1X).trans hXdvd))
  have hi' : i ≤ ∑ q ∈ P \ D, (q + 1).factorization 2 := by
    rw [← f2]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hXne).mp ⟨X1, hi⟩
  have hj' : j ≤ (2 ^ a + 1).factorization 3 + ∑ q ∈ P \ D, (q + 1).factorization 3 := by
    rw [← f3]
    exact (Nat.prime_three.pow_dvd_iff_le_factorization hXne).mp
      ((Dvd.intro _ hj.symm).trans hX1X)
  generalize ∑ q ∈ P \ D, (q + 1).factorization 2 = s' at hval hi'
  generalize (2 ^ a + 1).factorization 3 + ∑ q ∈ P \ D, (q + 1).factorization 3 = u at hj' ⊢
  generalize ∑ q ∈ D, (q + 1).factorization 2 = s at hval ⊢
  have upper : X ≤ 2 ^ s' * 3 ^ u * M := by
    rw [hi, hj, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hi')
      (Nat.pow_le_pow_right (by norm_num) hj')) hmM
  have lower : 2 ^ a * M < X := by
    rw [← hX]
    calc 2 ^ a * M < (2 ^ a + 1) * M := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hMpos
      _ ≤ _ := Nat.mul_le_mul_left _ hMle
  have key : 2 ^ a < 2 ^ s' * 3 ^ u := Nat.lt_of_mul_lt_mul_right (lower.trans_le upper)
  have split : 2 ^ a = 2 ^ s' * 2 ^ (1 + s) := by
    rw [hval, ← pow_add]
    congr 1
    omega
  rw [split] at key
  exact Nat.lt_of_mul_lt_mul_left key

theorem pow_two_mod (a : ℕ) : 2 ^ a % 81 = 2 ^ (a % 54) % 81 := by
  conv_lhs => rw [← Nat.div_add_mod a 54, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

-- 81 divides 2^a + 1 only when a is an odd multiple of 27.
theorem three_adic_bound {a : ℕ} (h : a % (2 * 27) ≠ 27) : (2 ^ a + 1).factorization 3 ≤ 3 := by
  by_contra big
  have hd : 3 ^ 4 ∣ 2 ^ a + 1 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)
  have hmod : (2 ^ (a % 54) % 81 + 1) % 81 = 0 := by
    rw [← pow_two_mod a]
    omega
  have table : ∀ r < 54, r ≠ 27 → (2 ^ r % 81 + 1) % 81 ≠ 0 := by decide
  exact table (a % 54) (Nat.mod_lt _ (by norm_num)) (by omega) hmod

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1.H2 := by
  classical
  rintro ⟨B1, h1⟩ ⟨B2, h2⟩
  refine ⟨2 * (3 + B1 + B2), ?_⟩
  intro a e P ha high parity hP balance sieveE sieveA miss sieve T hT hreach
  let reach (q : ℕ) := ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ 1 + 3 ^ e ∧
    Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x + 1) r q
  let D := P.filter reach
  have hTD : T ⊆ D := fun q hq => Finset.mem_filter.mpr ⟨hT hq, hreach q hq⟩
  have hDP : D ⊆ P := Finset.filter_subset _ _
  have hdiv : ∀ q ∈ D, q ∣ (1 + 3 ^ e) * ∏ p ∈ D, (p + 1) := by
    intro q hq
    obtain ⟨r, pr, gr, root, path⟩ := (Finset.mem_filter.mp hq).2
    rcases Relation.ReflTransGen.cases_tail path with rfl | ⟨c, pc, edge⟩
    · exact dvd_mul_of_dvd_left root _
    · have hc : c ∈ D := Finset.mem_filter.mpr
        ⟨reach_mem hP balance pr gr root pc, r, pr, gr, root, pc⟩
      exact dvd_mul_of_dvd_right
        (edge.2.2.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p + 1) hc)) _
  have key := dual_bound ha parity hP balance D hDP hdiv
  have j3 := three_adic_bound (sieveA 27 (by simp))
  have roots := h1 a e P ha high parity hP balance sieveE sieveA miss sieve
    ((P \ D).filter (fun q => q ∣ 2 ^ a + 1)) ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
    (fun q hq => (Finset.mem_filter.mp hq).2)
  have rest := h2 a e P ha high parity hP balance sieveE sieveA miss sieve
    ((P \ D).filter (fun q => ¬ q ∣ 2 ^ a + 1)) ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
    (by
      intro q hq
      obtain ⟨hqs, hroot⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqP, hqD⟩ := Finset.mem_sdiff.mp hqs
      refine ⟨hroot, ?_⟩
      obtain ⟨r, pr, gr, hr | hr, path⟩ := source_cover hP balance q hqP
      · exact ⟨r, pr, gr, hr, path⟩
      · exact (hqD (Finset.mem_filter.mpr ⟨hqP, r, pr, gr, hr, path⟩)).elim)
  have partition := Finset.sum_filter_add_sum_filter_not (P \ D) (fun q => q ∣ 2 ^ a + 1)
    (fun q => (q + 1).factorization 3)
  have mono := Finset.sum_le_sum_of_subset (f := fun q => (q + 1).factorization 2) hTD
  have hu : (2 ^ a + 1).factorization 3 + ∑ q ∈ P \ D, (q + 1).factorization 3 ≤
      3 + B1 + B2 := by
    rw [← partition]
    omega
  have chain : 2 ^ (1 + ∑ q ∈ D, (q + 1).factorization 2) < 2 ^ (2 * (3 + B1 + B2)) :=
    calc 2 ^ (1 + ∑ q ∈ D, (q + 1).factorization 2)
        < 3 ^ ((2 ^ a + 1).factorization 3 + ∑ q ∈ P \ D, (q + 1).factorization 3) := key
      _ ≤ 3 ^ (3 + B1 + B2) := Nat.pow_le_pow_right (by norm_num) hu
      _ ≤ 4 ^ (3 + B1 + B2) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (2 * (3 + B1 + B2)) := by rw [pow_mul]; norm_num
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp chain
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1
