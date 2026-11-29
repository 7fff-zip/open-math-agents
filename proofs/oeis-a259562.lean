import OMAStatements.S_oeis_a259562

open Polynomial

namespace OMA_A259562_Proof

/-! ### Part 1: Covering primes and CRT -/

private lemma exists_stepPrime (B c : ℕ) :
    ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ 6 * (c * B.factorial) ^ 2 + 84 * (c * B.factorial) + c := by
  let K := 6 * c * B.factorial ^ 2 + 84 * B.factorial + 1
  have hK : K ≠ 1 := by
    have hpos : 0 < B.factorial := Nat.factorial_pos B
    dsimp [K]
    omega
  obtain ⟨q, hq, hqK⟩ := Nat.exists_prime_and_dvd hK
  refine ⟨q, hq, ?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hd1 : q ∣ B.factorial := Nat.dvd_factorial hq.pos hle
    have hd2 : q ∣ 6 * c * B.factorial ^ 2 + 84 * B.factorial := by
      have hsq : q ∣ B.factorial ^ 2 := dvd_trans hd1 (dvd_pow_self _ two_ne_zero)
      exact dvd_add (dvd_mul_of_dvd_right hsq _) (dvd_mul_of_dvd_right hd1 _)
    have hd3 : q ∣ 1 := (Nat.dvd_add_right hd2).mp hqK
    exact hq.ne_one (Nat.dvd_one.mp hd3)
  · have hmul : 6 * (c * B.factorial) ^ 2 + 84 * (c * B.factorial) + c = c * K := by
      dsimp [K]; ring
    rw [hmul]
    exact dvd_mul_of_dvd_right hqK c

private lemma exists_covering_seq : ∀ n : ℕ,
    ∃ (q a : ℕ → ℕ),
      (∀ i < n, (q i).Prime) ∧
      (∀ i < n, 145 < q i) ∧
      (∀ i j, i < j → j < n → q i < q j) ∧
      (∀ i < n, q i ∣ 6 * (a i) ^ 2 + 84 * a i + 1 + (i + 1))
  | 0 => ⟨fun _ => 0, fun _ => 0,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨q, a, hqp, hq145, hqmono, hqdvd⟩ := exists_covering_seq n
    let B := if hn : n = 0 then 145 else q (n - 1)
    obtain ⟨qn, hqnp, hqnB, hqndvd⟩ := exists_stepPrime B (n + 2)
    let an := (n + 2) * B.factorial
    let q' : ℕ → ℕ := fun i => if i < n then q i else qn
    let a' : ℕ → ℕ := fun i => if i < n then a i else an
    have hB145 : 145 ≤ B := by
      dsimp [B]
      split_ifs with hn
      · exact le_rfl
      · exact le_of_lt (hq145 (n - 1) (by omega))
    refine ⟨q', a', ?_, ?_, ?_, ?_⟩
    · intro i hi
      dsimp [q']
      split_ifs with h
      · exact hqp i h
      · exact hqnp
    · intro i hi
      dsimp [q']
      split_ifs with h
      · exact hq145 i h
      · exact lt_of_le_of_lt hB145 hqnB
    · intro i j hij hj
      dsimp [q']
      have hi : i < n := by omega
      rw [if_pos hi]
      split_ifs with hj'
      · exact hqmono i j hij hj'
      · have hne : n ≠ 0 := by omega
        have hB_eq : B = q (n - 1) := dif_neg hne
        have hle : q i ≤ q (n - 1) := by
          rcases lt_or_eq_of_le (show i ≤ n - 1 by omega) with hlt | rfl
          · exact le_of_lt (hqmono i (n - 1) hlt (by omega))
          · exact le_rfl
        exact lt_of_le_of_lt hle (hB_eq ▸ hqnB)
    · intro i hi
      dsimp [q', a']
      split_ifs with h
      · exact hqdvd i h
      · have hin : i = n := by omega
        subst hin
        have heq : 6 * an ^ 2 + 84 * an + 1 + (i + 1) =
            6 * ((i + 2) * B.factorial) ^ 2 + 84 * ((i + 2) * B.factorial) + (i + 2) := by
          dsimp [an]; ring
        rw [heq]
        exact hqndvd

private lemma exists_crt : ∀ (n : ℕ) (m a : ℕ → ℕ),
    (∀ i j, i < j → j < n → Nat.Coprime (m i) (m j)) →
    ∃ r : ℕ, ∀ i < n, r ≡ a i [MOD m i]
  | 0, _, _, _ => ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, m, a, hcop => by
    obtain ⟨r, hr⟩ := exists_crt n m a (fun i j hij hj => hcop i j hij (Nat.lt_succ_of_lt hj))
    let P := ∏ i ∈ Finset.range n, m i
    have hcopP : Nat.Coprime P (m n) := by
      refine Nat.Coprime.prod_left fun i hi => ?_
      exact hcop i n (Finset.mem_range.mp hi) (Nat.lt_succ_self n)
    let cr := Nat.chineseRemainder hcopP r (a n)
    refine ⟨cr.val, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · have hdvd : m i ∣ P := Finset.dvd_prod_of_mem m (Finset.mem_range.mpr hlt)
      exact (cr.property.1.of_dvd hdvd).trans (hr i hlt)
    · exact cr.property.2

private lemma exists_covering :
    ∃ (M r : ℕ) (q a : ℕ → ℕ),
      0 < M ∧
      (∀ i < 142, (q i).Prime ∧ 145 < q i ∧ q i ∣ M ∧
        r ≡ a i [MOD q i] ∧ q i ∣ 6 * (a i) ^ 2 + 84 * a i + 1 + (i + 1)) ∧
      (∀ p : ℕ, p.Prime → p ∣ M → ∃ i < 142, p = q i) := by
  obtain ⟨q, a, hqp, hq145, hqmono, hqdvd⟩ := exists_covering_seq 142
  have hcop : ∀ i j, i < j → j < 142 → Nat.Coprime (q i) (q j) := by
    intro i j hij hj
    exact (Nat.coprime_primes (hqp i (lt_trans hij hj)) (hqp j hj)).mpr
      (ne_of_lt (hqmono i j hij hj))
  obtain ⟨r, hr⟩ := exists_crt 142 q a hcop
  let M := ∏ i ∈ Finset.range 142, q i
  have hM_pos : 0 < M := Finset.prod_pos fun i hi => (hqp i (Finset.mem_range.mp hi)).pos
  refine ⟨M, r, q, a, hM_pos, ?_, ?_⟩
  · intro i hi
    exact ⟨hqp i hi, hq145 i hi, Finset.dvd_prod_of_mem q (Finset.mem_range.mpr hi),
      hr i hi, hqdvd i hi⟩
  · intro p hp hpM
    have hp' : Prime p := Nat.prime_iff.mp hp
    obtain ⟨i, hi_mem, hpi⟩ := (hp'.dvd_finsetProd_iff _).mp hpM
    have hi : i < 142 := Finset.mem_range.mp hi_mem
    exact ⟨i, hi, (Nat.prime_dvd_prime_iff_eq hp (hqp i hi)).mp hpi⟩

/-! ### Part 2: Non-divisibility of the 6 base values modulo each covering prime -/

private lemma quad_mod_eq {q a r : ℕ} (h : r ≡ a [MOD q]) (c : ℕ) :
    6 * r ^ 2 + 84 * r + c ≡ 6 * a ^ 2 + 84 * a + c [MOD q] := by
  have h1 : 6 * r ^ 2 ≡ 6 * a ^ 2 [MOD q] := (h.pow 2).mul_left 6
  have h2 : 84 * r ≡ 84 * a [MOD q] := h.mul_left 84
  exact (h1.add h2).add_right c

private lemma not_dvd_of_modEq {q x y : ℕ} (h : x ≡ y [MOD q]) (hy : ¬ q ∣ y) : ¬ q ∣ x := by
  intro hx
  exact hy (Nat.modEq_zero_iff_dvd.mp (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr hx)))

private lemma not_dvd_six_base {q a j : ℕ} (hq : 145 < q) (hj1 : 1 ≤ j) (hj2 : j ≤ 142)
    (hdvd : q ∣ 6 * a ^ 2 + 84 * a + 1 + j) :
    ¬ q ∣ a ∧ ¬ q ∣ (a + 2) ∧ ¬ q ∣ (a + 12) ∧ ¬ q ∣ (a + 14) ∧
    ¬ q ∣ (6 * a ^ 2 + 84 * a + 1) ∧ ¬ q ∣ (6 * a ^ 2 + 84 * a + 145) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 : q ∣ 6 * a ^ 2 + 84 * a := by
      have hsq : q ∣ a ^ 2 := dvd_trans h (dvd_pow_self _ two_ne_zero)
      exact dvd_add (dvd_mul_of_dvd_right hsq 6) (dvd_mul_of_dvd_right h 84)
    have h2 : q ∣ 1 + j := by
      have : 6 * a ^ 2 + 84 * a + 1 + j = (6 * a ^ 2 + 84 * a) + (1 + j) := by omega
      rw [this] at hdvd
      exact (Nat.dvd_add_right h1).mp hdvd
    have hle := Nat.le_of_dvd (by omega) h2
    omega
  · intro h
    have h1 : q ∣ (a + 2) * (6 * a + 72) := dvd_mul_of_dvd_left h _
    have h144 : (a + 2) * (6 * a + 72) = 6 * a ^ 2 + 84 * a + 144 := by ring
    have heq : (a + 2) * (6 * a + 72) = (6 * a ^ 2 + 84 * a + 1 + j) + (143 - j) := by omega
    rw [heq] at h1
    have h2 : q ∣ 143 - j := (Nat.dvd_add_right hdvd).mp h1
    have hle := Nat.le_of_dvd (by omega) h2
    omega
  · intro h
    have h1 : q ∣ (a + 12) * (6 * a + 12) := dvd_mul_of_dvd_left h _
    have h144 : (a + 12) * (6 * a + 12) = 6 * a ^ 2 + 84 * a + 144 := by ring
    have heq : (a + 12) * (6 * a + 12) = (6 * a ^ 2 + 84 * a + 1 + j) + (143 - j) := by omega
    rw [heq] at h1
    have h2 : q ∣ 143 - j := (Nat.dvd_add_right hdvd).mp h1
    have hle := Nat.le_of_dvd (by omega) h2
    omega
  · intro h
    have h1 : q ∣ (a + 14) * (6 * a) := dvd_mul_of_dvd_left h _
    have heq : 6 * a ^ 2 + 84 * a + 1 + j = (a + 14) * (6 * a) + (1 + j) := by ring
    rw [heq] at hdvd
    have h2 : q ∣ 1 + j := (Nat.dvd_add_right h1).mp hdvd
    have hle := Nat.le_of_dvd (by omega) h2
    omega
  · intro h
    have h2 : q ∣ j := (Nat.dvd_add_right h).mp hdvd
    have hle := Nat.le_of_dvd (by omega) h2
    omega
  · intro h
    have heq : 6 * a ^ 2 + 84 * a + 145 = (6 * a ^ 2 + 84 * a + 1 + j) + (144 - j) := by omega
    rw [heq] at h
    have h2 : q ∣ 144 - j := (Nat.dvd_add_right hdvd).mp h
    have hle := Nat.le_of_dvd (by omega) h2
    omega

/-! ### Part 3: Irreducibility of linear and quadratic polynomials over ℤ -/

private lemma sq_ne_two_mul_odd_mul_sq (k : ℕ) (hk : k % 2 = 1) :
    ∀ M t : ℕ, 0 < M → t ^ 2 ≠ 2 * k * M ^ 2 := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro t hM heq
    have ht_even : 2 ∣ t := by
      have : 2 ∣ t ^ 2 := ⟨k * M ^ 2, by linarith⟩
      exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two this
    obtain ⟨t', rfl⟩ := ht_even
    have h1 : 2 * t' ^ 2 = k * M ^ 2 := by linarith
    have hM_even : 2 ∣ M := by
      have h2 : 2 ∣ k * M ^ 2 := ⟨t' ^ 2, by linarith⟩
      have h3 : 2 ∣ M ^ 2 := by
        rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2 with hk2 | hM2
        · omega
        · exact hM2
      exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h3
    obtain ⟨M', rfl⟩ := hM_even
    have hM'_pos : 0 < M' := by omega
    have hM'_lt : M' < 2 * M' := by omega
    exact ih M' hM'_lt t' hM'_pos (by linarith)

private lemma sq_ne_eight_mul_odd_mul_sq (k : ℕ) (hk : k % 2 = 1) (M t : ℕ) (hM : 0 < M) :
    t ^ 2 ≠ 8 * k * M ^ 2 := by
  intro heq
  have ht_even : 2 ∣ t := by
    have : 2 ∣ t ^ 2 := ⟨4 * k * M ^ 2, by linarith⟩
    exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two this
  obtain ⟨t', rfl⟩ := ht_even
  exact sq_ne_two_mul_odd_mul_sq k hk M t' hM (by linarith)

private lemma linear_natDegree (a b : ℤ) (ha : a ≠ 0) :
    (C a * X + C b).natDegree = 1 := by
  have h1 : (C a * X).natDegree = 1 := Polynomial.natDegree_C_mul_X _ ha
  have h2 : (C b).natDegree = 0 := Polynomial.natDegree_C _
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]

private lemma linear_leadingCoeff (a b : ℤ) (ha : a ≠ 0) :
    (C a * X + C b).leadingCoeff = a := by
  rw [Polynomial.leadingCoeff, linear_natDegree a b ha]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

private lemma irreducible_linear_int (a b : ℕ) (ha : 0 < a) (hcop : Nat.Coprime a b) :
    Irreducible (C (a : ℤ) * X + C (b : ℤ)) := by
  set P : Polynomial ℤ := C (a : ℤ) * X + C (b : ℤ)
  have ha' : (a : ℤ) ≠ 0 := by omega
  have hdeg : P.natDegree = 1 := linear_natDegree (a : ℤ) (b : ℤ) ha'
  have hP0 : P ≠ 0 := by
    intro h; rw [h] at hdeg; simp at hdeg
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro u v huv
    have hu0 : u ≠ 0 := fun h => hP0 (by rw [huv, h, zero_mul])
    have hv0 : v ≠ 0 := fun h => hP0 (by rw [huv, h, mul_zero])
    have hsum : u.natDegree + v.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul hu0 hv0, ← huv, hdeg]
    have key : ∀ (w z : Polynomial ℤ), P = w * z → w.natDegree = 0 → IsUnit w := by
      intro w z hwz hw0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hw0] at hwz ⊢
      set c := w.coeff 0
      have hc1 : c ∣ (a : ℤ) := by
        have h := congr_arg (fun p => p.coeff 1) hwz
        simp [P] at h
        exact ⟨z.coeff 1, h⟩
      have hc0 : c ∣ (b : ℤ) := by
        have h := congr_arg (fun p => p.coeff 0) hwz
        simp [P] at h
        exact ⟨z.coeff 0, h⟩
      have hna1 : c.natAbs ∣ a := Int.natCast_dvd.mp (Int.natAbs_dvd.mpr hc1)
      have hna0 : c.natAbs ∣ b := Int.natCast_dvd.mp (Int.natAbs_dvd.mpr hc0)
      have hna : c.natAbs = 1 := Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hna1 hna0)
      exact (Int.isUnit_iff_natAbs_eq.mpr hna).map C
    rcases (by omega : u.natDegree = 0 ∨ v.natDegree = 0) with hu0' | hv0'
    · exact Or.inl (key u v huv hu0')
    · exact Or.inr (key v u (by rw [huv, mul_comm]) hv0')

private lemma quad_coeffs (a b c : ℤ) :
    (C a * X ^ 2 + C b * X + C c).coeff 2 = a ∧
    (C a * X ^ 2 + C b * X + C c).coeff 1 = b ∧
    (C a * X ^ 2 + C b * X + C c).coeff 0 = c := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] <;>
    norm_num

private lemma quad_natDegree_gen (a b c : ℤ) (ha : a ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).natDegree = 2 := by
  have h2 : (C a * X ^ 2).natDegree = 2 := Polynomial.natDegree_C_mul_X_pow 2 a ha
  have h1 : (C b * X).natDegree ≤ 1 :=
    le_trans Polynomial.natDegree_mul_le (by simp)
  have h0 : (C c).natDegree = 0 := Polynomial.natDegree_C c
  have h12 : (C a * X ^ 2 + C b * X).natDegree = 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h2]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h12]

private lemma quad_leadingCoeff_gen (a b c : ℤ) (ha : a ≠ 0) :
    (C a * X ^ 2 + C b * X + C c).leadingCoeff = a := by
  rw [Polynomial.leadingCoeff, quad_natDegree_gen a b c ha]
  exact (quad_coeffs a b c).1

private lemma quad_poly_expand (M r d : ℕ) :
    C (6 : ℤ) * (C (M : ℤ) * X + C (r : ℤ)) ^ 2 + C (84 : ℤ) * (C (M : ℤ) * X + C (r : ℤ)) + C (d : ℤ) =
    C (6 * (M : ℤ) ^ 2) * X ^ 2 + C (12 * (M : ℤ) * ((r : ℤ) + 7)) * X +
      C (6 * (r : ℤ) ^ 2 + 84 * (r : ℤ) + (d : ℤ)) := by
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

private lemma irreducible_quad_int (M r d : ℕ) (hM : 0 < M) (hd : d = 1 ∨ d = 145)
    (hcop : Nat.Coprime M (6 * r ^ 2 + 84 * r + d)) :
    Irreducible (C (6 * (M : ℤ) ^ 2) * X ^ 2 + C (12 * (M : ℤ) * ((r : ℤ) + 7)) * X +
      C (6 * (r : ℤ) ^ 2 + 84 * (r : ℤ) + (d : ℤ))) := by
  set a : ℤ := 6 * (M : ℤ) ^ 2
  set b : ℤ := 12 * (M : ℤ) * ((r : ℤ) + 7)
  set c0 : ℤ := 6 * (r : ℤ) ^ 2 + 84 * (r : ℤ) + (d : ℤ)
  set P : Polynomial ℤ := C a * X ^ 2 + C b * X + C c0
  have ha : a ≠ 0 := by dsimp [a]; positivity
  have hdeg : P.natDegree = 2 := quad_natDegree_gen a b c0 ha
  have hP0 : P ≠ 0 := by
    intro h; rw [h] at hdeg; simp at hdeg
  have ⟨hc2, hc1, hc0⟩ := quad_coeffs a b c0
  have hcop6 : Nat.Coprime 6 (6 * r ^ 2 + 84 * r + d) := by
    have hmod : (6 * r ^ 2 + 84 * r + d) % 6 = 1 := by
      rcases hd with rfl | rfl <;> omega
    rw [Nat.Coprime, Nat.gcd_rec, hmod]
    norm_num
  have hcopAll : Nat.Coprime (6 * M ^ 2) (6 * r ^ 2 + 84 * r + d) :=
    hcop6.mul_left (hcop.pow_left 2)
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro u v huv
    have hu0 : u ≠ 0 := fun h => hP0 (by rw [huv, h, zero_mul])
    have hv0 : v ≠ 0 := fun h => hP0 (by rw [huv, h, mul_zero])
    have hsum : u.natDegree + v.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hu0 hv0, ← huv, hdeg]
    have key0 : ∀ (w z : Polynomial ℤ), P = w * z → w.natDegree = 0 → IsUnit w := by
      intro w z hwz hw0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hw0] at hwz ⊢
      set c := w.coeff 0
      have hd2 : c ∣ (6 * M ^ 2 : ℕ) := by
        have h := congr_arg (fun p => p.coeff 2) hwz
        rw [hc2] at h
        simp at h
        exact ⟨z.coeff 2, by push_cast; exact h⟩
      have hd0 : c ∣ (6 * r ^ 2 + 84 * r + d : ℕ) := by
        have h := congr_arg (fun p => p.coeff 0) hwz
        rw [hc0] at h
        simp at h
        exact ⟨z.coeff 0, by push_cast; exact h⟩
      have hna2 : c.natAbs ∣ 6 * M ^ 2 := Int.natCast_dvd.mp (Int.natAbs_dvd.mpr hd2)
      have hna0 : c.natAbs ∣ 6 * r ^ 2 + 84 * r + d := Int.natCast_dvd.mp (Int.natAbs_dvd.mpr hd0)
      have hna : c.natAbs = 1 := Nat.dvd_one.mp (hcopAll ▸ Nat.dvd_gcd hna2 hna0)
      exact (Int.isUnit_iff_natAbs_eq.mpr hna).map C
    rcases (by omega : u.natDegree = 0 ∨ v.natDegree = 0 ∨ (u.natDegree = 1 ∧ v.natDegree = 1)) with
      hu0' | hv0' | ⟨hu1, hv1⟩
    · exact Or.inl (key0 u v huv hu0')
    · exact Or.inr (key0 v u (by rw [huv, mul_comm]) hv0')
    · exfalso
      have hu_eq : u = C (u.coeff 1) * X + C (u.coeff 0) :=
        Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
      have hv_eq : v = C (v.coeff 1) * X + C (v.coeff 0) :=
        Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
      set a1 := u.coeff 1
      set b1 := u.coeff 0
      set a2 := v.coeff 1
      set b2 := v.coeff 0
      have hmul : P = C (a1 * a2) * X ^ 2 + C (a1 * b2 + a2 * b1) * X + C (b1 * b2) := by
        rw [huv, hu_eq, hv_eq]
        simp only [map_add, map_mul]
        ring
      have ⟨hm2, hm1, hm0⟩ := quad_coeffs (a1 * a2) (a1 * b2 + a2 * b1) (b1 * b2)
      have he2 : a1 * a2 = 6 * (M : ℤ) ^ 2 := by
        have h := congr_arg (fun p => p.coeff 2) hmul
        rw [hc2, hm2] at h
        exact h.symm
      have he1 : a1 * b2 + a2 * b1 = 12 * (M : ℤ) * ((r : ℤ) + 7) := by
        have h := congr_arg (fun p => p.coeff 1) hmul
        rw [hc1, hm1] at h
        exact h.symm
      have he0 : b1 * b2 = 6 * (r : ℤ) ^ 2 + 84 * (r : ℤ) + (d : ℤ) := by
        have h := congr_arg (fun p => p.coeff 0) hmul
        rw [hc0, hm0] at h
        exact h.symm
      set t : ℤ := a1 * b2 - a2 * b1
      have hdisc : t ^ 2 = (7056 - 24 * (d : ℤ)) * (M : ℤ) ^ 2 := by
        have : t ^ 2 = (a1 * b2 + a2 * b1) ^ 2 - 4 * (a1 * a2) * (b1 * b2) := by ring
        rw [this, he1, he2, he0]
        ring
      rcases hd with rfl | rfl
      · have hnat : t.natAbs ^ 2 = 8 * 879 * M ^ 2 := by
          have hz : ((t.natAbs ^ 2 : ℕ) : ℤ) = ((8 * 879 * M ^ 2 : ℕ) : ℤ) := by
            push_cast
            rw [sq_abs, hdisc]
            push_cast
            ring
          exact Int.ofNat.inj hz
        exact sq_ne_eight_mul_odd_mul_sq 879 (by norm_num) M t.natAbs hM hnat
      · have hnat : t.natAbs ^ 2 = 8 * 447 * M ^ 2 := by
          have hz : ((t.natAbs ^ 2 : ℕ) : ℤ) = ((8 * 447 * M ^ 2 : ℕ) : ℤ) := by
            push_cast
            rw [sq_abs, hdisc]
            push_cast
            ring
          exact Int.ofNat.inj hz
        exact sq_ne_eight_mul_odd_mul_sq 447 (by norm_num) M t.natAbs hM hnat

/-! ### Part 4: No fixed prime divisor for the 6 polynomials -/

private lemma exists_not_dvd_base (p : ℕ) (hp : p.Prime) :
    ∃ y : ℤ, ¬ (p : ℤ) ∣ y * (y + 2) * (y + 12) * (y + 14) *
      (6 * y ^ 2 + 84 * y + 1) * (6 * y ^ 2 + 84 * y + 145) := by
  by_cases h2 : p = 2
  · subst h2; exact ⟨1, by norm_num⟩
  by_cases h3 : p = 3
  · subst h3; exact ⟨2, by norm_num⟩
  by_cases h5 : p = 5
  · subst h5; exact ⟨2, by norm_num⟩
  by_cases h7 : p = 7
  · subst h7; exact ⟨3, by norm_num⟩
  have hgt8 : 8 < p := by
    have h2le := hp.two_le
    by_contra hle
    push Not at hle
    interval_cases p
    · exact h2 rfl
    · exact h3 rfl
    · exact absurd hp (by norm_num)
    · exact h5 rfl
    · exact absurd hp (by norm_num)
    · exact h7 rfl
    · exact absurd hp (by norm_num)
  have : Fact p.Prime := ⟨hp⟩
  let H : Polynomial (ZMod p) :=
    X * (X + C 2) * (X + C 12) * (X + C 14) *
      (C 6 * X ^ 2 + C 84 * X + C 1) * (C 6 * X ^ 2 + C 84 * X + C 145)
  have h6ne : (6 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp h
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have hHne : H ≠ 0 := by
    have hf0 : (X : Polynomial (ZMod p)) ≠ 0 := Polynomial.X_ne_zero
    have hf1 : (X + C (2 : ZMod p)) ≠ 0 := fun h => by
      have := congr_arg (fun q => q.coeff 1) h; simp at this
    have hf2 : (X + C (12 : ZMod p)) ≠ 0 := fun h => by
      have := congr_arg (fun q => q.coeff 1) h; simp at this
    have hf3 : (X + C (14 : ZMod p)) ≠ 0 := fun h => by
      have := congr_arg (fun q => q.coeff 1) h; simp at this
    have hf4 : (C (6 : ZMod p) * X ^ 2 + C 84 * X + C 1) ≠ 0 := fun h => by
      have := congr_arg (fun q => q.coeff 0) h; simp at this
    have hf5 : (C (6 : ZMod p) * X ^ 2 + C 84 * X + C 145) ≠ 0 := fun h => by
      have := congr_arg (fun q => q.coeff 2) h
      simp [Polynomial.coeff_X_pow] at this
      exact h6ne this
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf0 hf1) hf2) hf3) hf4) hf5
  have hHdeg : H.natDegree ≤ 8 := by
    have d1 : (X : Polynomial (ZMod p)).natDegree ≤ 1 := Polynomial.natDegree_X_le
    have d2 : (X + C (2 : ZMod p)).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le Polynomial.natDegree_X_le (by simp))
    have d3 : (X + C (12 : ZMod p)).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le Polynomial.natDegree_X_le (by simp))
    have d4 : (X + C (14 : ZMod p)).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le Polynomial.natDegree_X_le (by simp))
    have d5 : (C (6 : ZMod p) * X ^ 2 + C 84 * X + C 1).natDegree ≤ 2 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans Polynomial.natDegree_mul_le (by simp)
      · exact le_trans Polynomial.natDegree_mul_le (by simp)
    have d6 : (C (6 : ZMod p) * X ^ 2 + C 84 * X + C 145).natDegree ≤ 2 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans Polynomial.natDegree_mul_le (by simp)
      · exact le_trans Polynomial.natDegree_mul_le (by simp)
    have m1 := le_trans Polynomial.natDegree_mul_le (add_le_add d1 d2)
    have m2 := le_trans Polynomial.natDegree_mul_le (add_le_add m1 d3)
    have m3 := le_trans Polynomial.natDegree_mul_le (add_le_add m2 d4)
    have m4 := le_trans Polynomial.natDegree_mul_le (add_le_add m3 d5)
    exact le_trans Polynomial.natDegree_mul_le (add_le_add m4 d6)
  have hcard : H.roots.toFinset.card < (Finset.univ : Finset (ZMod p)).card := by
    have h1 : H.roots.toFinset.card ≤ H.roots.card := Multiset.toFinset_card_le _
    have h2 : H.roots.card ≤ H.natDegree := Polynomial.card_roots' H
    have h3 : (Finset.univ : Finset (ZMod p)).card = p := by
      rw [Finset.card_univ, ZMod.card]
    omega
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have heval : H.eval z ≠ 0 := by
    intro h0
    apply hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hHne]
    exact h0
  refine ⟨(z.val : ℤ), ?_⟩
  intro hdvd
  apply heval
  have hz0 : (((z.val : ℤ) * ((z.val : ℤ) + 2) * ((z.val : ℤ) + 12) * ((z.val : ℤ) + 14) *
      (6 * (z.val : ℤ) ^ 2 + 84 * (z.val : ℤ) + 1) *
      (6 * (z.val : ℤ) ^ 2 + 84 * (z.val : ℤ) + 145) : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  have hcast : ((z.val : ℤ) : ZMod p) = z := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  simpa [H, hcast] using hz0

/-! ### Part 5: Conjunct 2 (every p ∈ S gives a term of A259562) -/

private lemma conjunct2 :
    ∀ p ∈ OMA.S_oeis_a259562.S, ∀ n : ℕ, 1 ≤ n →
      OMA.S_oeis_a259562.P n = 6 * p ^ 2 + 84 * p + 1 →
      OMA.S_oeis_a259562.InSeq n := by
  intro p hpS n hn hPn
  rcases hpS with ⟨hp, hp2, hp12, hp14, hq1, hq2, hgap⟩
  have hp5 : 5 ≤ p := by
    have h2le := hp.two_le
    by_contra hlt
    push Not at hlt
    interval_cases p
    · exact absurd hp2 (by norm_num)
    · exact absurd hp12 (by norm_num)
    · exact absurd hp (by norm_num)
  have hPn1 : OMA.S_oeis_a259562.P (n + 1) = 6 * p ^ 2 + 84 * p + 145 := by
    have hinf := Nat.infinite_setOfPred_prime
    have hstrict := Nat.nth_strictMono hinf
    have hlt1 : OMA.S_oeis_a259562.P n < OMA.S_oeis_a259562.P (n + 1) := by
      unfold OMA.S_oeis_a259562.P
      simpa [Nat.add_sub_cancel] using hstrict (show n - 1 < n by omega)
    have hprime1 : (OMA.S_oeis_a259562.P (n + 1)).Prime := by
      unfold OMA.S_oeis_a259562.P
      simp only [Nat.add_sub_cancel]
      exact Nat.nth_mem_of_infinite hinf n
    have hle1 : OMA.S_oeis_a259562.P (n + 1) ≤ 6 * p ^ 2 + 84 * p + 145 := by
      set m := Nat.count Nat.Prime (6 * p ^ 2 + 84 * p + 145)
      have hm : Nat.nth Nat.Prime m = 6 * p ^ 2 + 84 * p + 145 := Nat.nth_count hq2
      have hkm : n - 1 < m := by
        by_contra hge
        push Not at hge
        have := hstrict.monotone hge
        rw [hm] at this
        change 6 * p ^ 2 + 84 * p + 145 ≤ OMA.S_oeis_a259562.P n at this
        omega
      have hnm : n ≤ m := by omega
      have := hstrict.monotone hnm
      rw [hm] at this
      simpa [OMA.S_oeis_a259562.P, Nat.add_sub_cancel] using this
    by_contra hne
    have hlt2 : OMA.S_oeis_a259562.P (n + 1) < 6 * p ^ 2 + 84 * p + 145 := by omega
    rw [hPn] at hlt1
    exact hgap (OMA.S_oeis_a259562.P (n + 1)) hlt1 hlt2 hprime1
  refine ⟨hn, ?_⟩
  rw [hPn, hPn1]
  have hf1 : (6 * p ^ 2 + 84 * p + 1 - 1).primeFactors = {2, 3, p, p + 14} := by
    have heq : 6 * p ^ 2 + 84 * p + 1 - 1 = 2 * 3 * p * (p + 14) := by
      have : 6 * p ^ 2 + 84 * p + 1 - 1 = 6 * p ^ 2 + 84 * p := Nat.add_sub_cancel _ 1
      rw [this]; ring
    rw [heq, Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors Nat.prime_two,
      Nat.Prime.primeFactors Nat.prime_three,
      Nat.Prime.primeFactors hp,
      Nat.Prime.primeFactors hp14]
    ext x; simp
  have hf2 : (6 * p ^ 2 + 84 * p + 145 - 1).primeFactors = {2, 3, p + 2, p + 12} := by
    have heq : 6 * p ^ 2 + 84 * p + 145 - 1 = 2 * 3 * (p + 2) * (p + 12) := by
      have : 6 * p ^ 2 + 84 * p + 145 - 1 = 6 * p ^ 2 + 84 * p + 144 := by omega
      rw [this]; ring
    rw [heq, Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors Nat.prime_two,
      Nat.Prime.primeFactors Nat.prime_three,
      Nat.Prime.primeFactors hp2,
      Nat.Prime.primeFactors hp12]
    ext x; simp
  rw [hf1, hf2]
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.sum_singleton]
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.sum_singleton]
  omega

/-! ### Part 6: Conjunct 1 (SchinzelH → S.Infinite) -/

private lemma conjunct1 : OMA.S_oeis_a259562.SchinzelH → OMA.S_oeis_a259562.S.Infinite := by
  intro hSch
  obtain ⟨M, r, q, a, hM_pos, hcov, hM_prime_dvd⟩ := exists_covering
  have hM_ne : (M : ℤ) ≠ 0 := by omega
  have h6M2_ne : (6 * (M : ℤ) ^ 2) ≠ 0 := by positivity
  have hq_not_dvd_r : ∀ i < 142,
      ¬ q i ∣ r ∧ ¬ q i ∣ (r + 2) ∧ ¬ q i ∣ (r + 12) ∧
      ¬ q i ∣ (r + 14) ∧ ¬ q i ∣ (6 * r ^ 2 + 84 * r + 1) ∧
      ¬ q i ∣ (6 * r ^ 2 + 84 * r + 145) := by
    intro i hi
    obtain ⟨_, hq145, _, hmod, hqdvd⟩ := hcov i hi
    have hbase := not_dvd_six_base hq145 (by omega) (by omega) hqdvd
    refine ⟨not_dvd_of_modEq hmod hbase.1,
      not_dvd_of_modEq (hmod.add_right 2) hbase.2.1,
      not_dvd_of_modEq (hmod.add_right 12) hbase.2.2.1,
      not_dvd_of_modEq (hmod.add_right 14) hbase.2.2.2.1,
      not_dvd_of_modEq (quad_mod_eq hmod 1) hbase.2.2.2.2.1,
      not_dvd_of_modEq (quad_mod_eq hmod 145) hbase.2.2.2.2.2⟩
  have hM_cop : ∀ b : ℕ, (∀ i < 142, ¬ q i ∣ b) → Nat.Coprime M b := by
    intro b hb
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpM : p ∣ M := dvd_trans hpdvd (Nat.gcd_dvd_left M b)
    have hpb : p ∣ b := dvd_trans hpdvd (Nat.gcd_dvd_right M b)
    obtain ⟨i, hi, rfl⟩ := hM_prime_dvd p hp hpM
    exact hb i hi hpb
  let L : Polynomial ℤ := C (M : ℤ) * X + C (r : ℤ)
  let f : Fin 6 → Polynomial ℤ := ![
    L,
    L + C 2,
    L + C 12,
    L + C 14,
    C 6 * L ^ 2 + C 84 * L + C 1,
    C 6 * L ^ 2 + C 84 * L + C 145
  ]
  have hf_eq0 : f 0 = C (M : ℤ) * X + C (r : ℤ) := rfl
  have hf_eq1 : f 1 = C (M : ℤ) * X + C ((r + 2 : ℕ) : ℤ) := by
    change L + C 2 = _
    dsimp [L]
    rw [add_assoc, ← map_add]
  have hf_eq2 : f 2 = C (M : ℤ) * X + C ((r + 12 : ℕ) : ℤ) := by
    change L + C 12 = _
    dsimp [L]
    rw [add_assoc, ← map_add]
  have hf_eq3 : f 3 = C (M : ℤ) * X + C ((r + 14 : ℕ) : ℤ) := by
    change L + C 14 = _
    dsimp [L]
    rw [add_assoc, ← map_add]
  have hf_eq4 : f 4 = C (6 * (M : ℤ) ^ 2) * X ^ 2 + C (12 * (M : ℤ) * ((r : ℤ) + 7)) * X +
      C (6 * (r : ℤ) ^ 2 + 84 * (r : ℤ) + (1 : ℕ)) := by
    simpa [f, L] using quad_poly_expand M r 1
  have hf_eq5 : f 5 = C (6 * (M : ℤ) ^ 2) * X ^ 2 + C (12 * (M : ℤ) * ((r : ℤ) + 7)) * X +
      C (6 * (r : ℤ) ^ 2 + 84 * (r : ℤ) + (145 : ℕ)) := by
    simpa [f, L] using quad_poly_expand M r 145
  have hirr0 : Irreducible (f 0) ∧ 0 < (f 0).leadingCoeff := by
    rw [hf_eq0]
    exact ⟨irreducible_linear_int M r hM_pos (hM_cop _ fun i hi => (hq_not_dvd_r i hi).1),
      by rw [linear_leadingCoeff _ _ hM_ne]; positivity⟩
  have hirr1 : Irreducible (f 1) ∧ 0 < (f 1).leadingCoeff := by
    rw [hf_eq1]
    exact ⟨irreducible_linear_int M (r + 2) hM_pos (hM_cop _ fun i hi => (hq_not_dvd_r i hi).2.1),
      by rw [linear_leadingCoeff _ _ hM_ne]; positivity⟩
  have hirr2 : Irreducible (f 2) ∧ 0 < (f 2).leadingCoeff := by
    rw [hf_eq2]
    exact ⟨irreducible_linear_int M (r + 12) hM_pos (hM_cop _ fun i hi => (hq_not_dvd_r i hi).2.2.1),
      by rw [linear_leadingCoeff _ _ hM_ne]; positivity⟩
  have hirr3 : Irreducible (f 3) ∧ 0 < (f 3).leadingCoeff := by
    rw [hf_eq3]
    exact ⟨irreducible_linear_int M (r + 14) hM_pos (hM_cop _ fun i hi => (hq_not_dvd_r i hi).2.2.2.1),
      by rw [linear_leadingCoeff _ _ hM_ne]; positivity⟩
  have hirr4 : Irreducible (f 4) ∧ 0 < (f 4).leadingCoeff := by
    rw [hf_eq4]
    exact ⟨irreducible_quad_int M r 1 hM_pos (Or.inl rfl)
        (hM_cop _ fun i hi => (hq_not_dvd_r i hi).2.2.2.2.1),
      by rw [quad_leadingCoeff_gen _ _ _ h6M2_ne]; positivity⟩
  have hirr5 : Irreducible (f 5) ∧ 0 < (f 5).leadingCoeff := by
    rw [hf_eq5]
    exact ⟨irreducible_quad_int M r 145 hM_pos (Or.inr rfl)
        (hM_cop _ fun i hi => (hq_not_dvd_r i hi).2.2.2.2.2),
      by rw [quad_leadingCoeff_gen _ _ _ h6M2_ne]; positivity⟩
  have hirr : ∀ i : Fin 6, Irreducible (f i) ∧ 0 < (f i).leadingCoeff := by
    intro i
    fin_cases i
    · exact hirr0
    · exact hirr1
    · exact hirr2
    · exact hirr3
    · exact hirr4
    · exact hirr5
  have hprod_eval : ∀ x : ℤ,
      ∏ i : Fin 6, (f i).eval x =
        let y := (M : ℤ) * x + (r : ℤ)
        y * (y + 2) * (y + 12) * (y + 14) *
          (6 * y ^ 2 + 84 * y + 1) * (6 * y ^ 2 + 84 * y + 145) := by
    intro x
    rw [Fin.prod_univ_six]
    simp [f, L]
  have hnodiv : ∀ p : ℕ, p.Prime → ∃ x : ℤ, ¬ (p : ℤ) ∣ ∏ i : Fin 6, (f i).eval x := by
    intro p hp
    by_cases hpM : p ∣ M
    · obtain ⟨i, hi, rfl⟩ := hM_prime_dvd p hp hpM
      refine ⟨0, ?_⟩
      rw [hprod_eval 0]
      simp only [mul_zero, zero_add]
      have hnd := hq_not_dvd_r i hi
      intro hdvd
      have hcast : ((r * (r + 2) * (r + 12) * (r + 14) *
          (6 * r ^ 2 + 84 * r + 1) * (6 * r ^ 2 + 84 * r + 145) : ℕ) : ℤ) =
          (r : ℤ) * ((r : ℤ) + 2) * ((r : ℤ) + 12) * ((r : ℤ) + 14) *
          (6 * (r : ℤ) ^ 2 + 84 * (r : ℤ) + 1) * (6 * (r : ℤ) ^ 2 + 84 * (r : ℤ) + 145) := by
        push_cast; ring
      rw [← hcast] at hdvd
      have hnat : q i ∣ r * (r + 2) * (r + 12) * (r + 14) *
          (6 * r ^ 2 + 84 * r + 1) * (6 * r ^ 2 + 84 * r + 145) := Int.ofNat_dvd.mp hdvd
      rcases hp.dvd_mul.mp hnat with h1 | h6
      · rcases hp.dvd_mul.mp h1 with h2 | h5
        · rcases hp.dvd_mul.mp h2 with h3 | h4
          · rcases hp.dvd_mul.mp h3 with h4' | h3'
            · rcases hp.dvd_mul.mp h4' with h5' | h2'
              · exact hnd.1 h5'
              · exact hnd.2.1 h2'
            · exact hnd.2.2.1 h3'
          · exact hnd.2.2.2.1 h4
        · exact hnd.2.2.2.2.1 h5
      · exact hnd.2.2.2.2.2 h6
    · obtain ⟨y, hy⟩ := exists_not_dvd_base p hp
      have hcopMp : Nat.Coprime M p := (hp.coprime_iff_not_dvd.mpr hpM).symm
      have hbez : (1 : ℤ) = (M : ℤ) * Nat.gcdA M p + (p : ℤ) * Nat.gcdB M p := by
        have := Nat.gcd_eq_gcd_ab M p
        rw [hcopMp] at this
        simpa using this
      let x : ℤ := Nat.gcdA M p * (y - (r : ℤ))
      refine ⟨x, ?_⟩
      rw [hprod_eval x]
      have hcong : (M : ℤ) * x + (r : ℤ) ≡ y [ZMOD (p : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨Nat.gcdB M p * (y - (r : ℤ)), ?_⟩
        have : y - ((M : ℤ) * x + (r : ℤ)) = (1 - (M : ℤ) * Nat.gcdA M p) * (y - (r : ℤ)) := by
          dsimp [x]; ring
        rw [this]
        have : (1 : ℤ) - (M : ℤ) * Nat.gcdA M p = (p : ℤ) * Nat.gcdB M p := by linarith
        rw [this]; ring
      intro hdvd
      apply hy
      have hpoly_cong :
          let y1 := (M : ℤ) * x + (r : ℤ)
          y1 * (y1 + 2) * (y1 + 12) * (y1 + 14) *
            (6 * y1 ^ 2 + 84 * y1 + 1) * (6 * y1 ^ 2 + 84 * y1 + 145) ≡
          y * (y + 2) * (y + 12) * (y + 14) *
            (6 * y ^ 2 + 84 * y + 1) * (6 * y ^ 2 + 84 * y + 145) [ZMOD (p : ℤ)] := by
        dsimp only
        have c0 := hcong
        have c1 := hcong.add_right 2
        have c2 := hcong.add_right 12
        have c3 := hcong.add_right 14
        have c4 := (((hcong.pow 2).mul_left 6).add (hcong.mul_left 84)).add_right 1
        have c5 := (((hcong.pow 2).mul_left 6).add (hcong.mul_left 84)).add_right 145
        exact ((((c0.mul c1).mul c2).mul c3).mul c4).mul c5
      exact Int.modEq_zero_iff_dvd.mp (hpoly_cong.symm.trans (Int.modEq_zero_iff_dvd.mpr hdvd))
  have hTinf : Set.Infinite {x : ℕ | ∀ i : Fin 6, Prime ((f i).eval (x : ℤ))} :=
    hSch 6 f hirr hnodiv
  have hTpos : Set.Infinite ({x : ℕ | ∀ i : Fin 6, Prime ((f i).eval (x : ℤ))} \ {0}) :=
    hTinf.sdiff (Set.finite_singleton 0)
  have hmaps : Set.MapsTo (fun x : ℕ => M * x + r)
      ({x : ℕ | ∀ i : Fin 6, Prime ((f i).eval (x : ℤ))} \ {0})
      OMA.S_oeis_a259562.S := by
    intro x ⟨hxT, hx0⟩
    have hx_pos : 1 ≤ x := Nat.pos_of_ne_zero (Set.notMem_singleton_iff.mp hx0)
    change M * x + r ∈ OMA.S_oeis_a259562.S
    set p := M * x + r
    have eval_nat : ∀ i : Fin 6,
        (f i).eval (x : ℤ) = match i with
          | 0 => (p : ℤ)
          | 1 => ((p + 2 : ℕ) : ℤ)
          | 2 => ((p + 12 : ℕ) : ℤ)
          | 3 => ((p + 14 : ℕ) : ℤ)
          | 4 => ((6 * p ^ 2 + 84 * p + 1 : ℕ) : ℤ)
          | 5 => ((6 * p ^ 2 + 84 * p + 145 : ℕ) : ℤ) := by
      intro i
      fin_cases i <;> simp [f, L, p]
    have prime_of : ∀ (n : ℕ), Prime (n : ℤ) → n.Prime := fun n h => by
      simpa using Int.prime_iff_natAbs_prime.mp h
    have hp0 : p.Prime := prime_of _ (by simpa [eval_nat 0] using hxT 0)
    have hp1 : (p + 2).Prime := prime_of _ (by simpa [eval_nat 1] using hxT 1)
    have hp2 : (p + 12).Prime := prime_of _ (by simpa [eval_nat 2] using hxT 2)
    have hp3 : (p + 14).Prime := prime_of _ (by simpa [eval_nat 3] using hxT 3)
    have hp4 : (6 * p ^ 2 + 84 * p + 1).Prime := prime_of _ (by simpa [eval_nat 4] using hxT 4)
    have hp5 : (6 * p ^ 2 + 84 * p + 145).Prime := prime_of _ (by simpa [eval_nat 5] using hxT 5)
    refine ⟨hp0, hp1, hp2, hp3, hp4, hp5, ?_⟩
    intro u hu1 hu2 hu_prime
    set j := u - (6 * p ^ 2 + 84 * p + 1)
    have hj1 : 1 ≤ j := by omega
    have hj2 : j ≤ 143 := by omega
    have hu_eq : u = 6 * p ^ 2 + 84 * p + 1 + j := by omega
    by_cases hj143 : j = 143
    · have h2dvd : 2 ∣ u := by
        rw [hu_eq, hj143]
        exact ⟨3 * p ^ 2 + 42 * p + 72, by ring⟩
      have h2eq : 2 = u := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hu_prime).mp h2dvd
      omega
    · have hj_le : j - 1 < 142 := by omega
      set i := j - 1
      have hji : i + 1 = j := by omega
      obtain ⟨hqi_prime, _, hqi_dvd_M, hr_mod, hqi_dvd⟩ := hcov i hj_le
      have hp_mod : p ≡ a i [MOD q i] := by
        have h1 : M * x + r ≡ r [MOD q i] := by
          have := ((Nat.modEq_zero_iff_dvd.mpr hqi_dvd_M).mul_right x).add_right r
          simpa using this
        exact h1.trans hr_mod
      have hu_mod : u ≡ 6 * (a i) ^ 2 + 84 * a i + 1 + (i + 1) [MOD q i] := by
        rw [hu_eq, ← hji]
        simpa [add_assoc] using quad_mod_eq hp_mod (1 + (i + 1))
      have hqi_dvd_u : q i ∣ u :=
        Nat.modEq_zero_iff_dvd.mp (hu_mod.trans (Nat.modEq_zero_iff_dvd.mpr hqi_dvd))
      have hqi_eq_u : q i = u :=
        (Nat.prime_dvd_prime_iff_eq hqi_prime hu_prime).mp hqi_dvd_u
      have hqi_le_M : q i ≤ M := Nat.le_of_dvd hM_pos hqi_dvd_M
      have hM_le_p : M ≤ p := by
        have : M * 1 ≤ M * x := Nat.mul_le_mul_left M hx_pos
        omega
      have hp_lt_u : p < u := by
        rw [hu_eq]; nlinarith
      omega
  have hinj : Function.Injective (fun x : ℕ => M * x + r) := by
    intro x1 x2 h
    dsimp only at h
    have : M * x1 = M * x2 := by omega
    exact Nat.eq_of_mul_eq_mul_left hM_pos this
  exact (hTpos.image hinj.injOn).mono (Set.image_subset_iff.mpr hmaps)

/-! ### Part 7: Conjunct 3 (SchinzelH → {n | InSeq n}.Infinite) -/

private lemma conjunct3 : OMA.S_oeis_a259562.SchinzelH →
    Set.Infinite {n : ℕ | OMA.S_oeis_a259562.InSeq n} := by
  intro hSch
  have hS := conjunct1 hSch
  let φ : ℕ → ℕ := fun p => Nat.count Nat.Prime (6 * p ^ 2 + 84 * p + 1) + 1
  have hmaps : Set.MapsTo φ OMA.S_oeis_a259562.S {n : ℕ | OMA.S_oeis_a259562.InSeq n} := by
    intro p hpS
    have hPφ : OMA.S_oeis_a259562.P (φ p) = 6 * p ^ 2 + 84 * p + 1 := by
      unfold OMA.S_oeis_a259562.P φ
      rw [Nat.add_sub_cancel]
      exact Nat.nth_count hpS.2.2.2.2.1
    exact conjunct2 p hpS (φ p) (Nat.succ_pos _) hPφ
  have hinj : Set.InjOn φ OMA.S_oeis_a259562.S := by
    intro p1 hp1 p2 hp2 heq
    have h1 : OMA.S_oeis_a259562.P (φ p1) = 6 * p1 ^ 2 + 84 * p1 + 1 := by
      unfold OMA.S_oeis_a259562.P φ; rw [Nat.add_sub_cancel]; exact Nat.nth_count hp1.2.2.2.2.1
    have h2 : OMA.S_oeis_a259562.P (φ p2) = 6 * p2 ^ 2 + 84 * p2 + 1 := by
      unfold OMA.S_oeis_a259562.P φ; rw [Nat.add_sub_cancel]; exact Nat.nth_count hp2.2.2.2.2.1
    rw [heq] at h1
    have hq : 6 * p1 ^ 2 + 84 * p1 + 1 = 6 * p2 ^ 2 + 84 * p2 + 1 := h1.symm.trans h2
    nlinarith
  exact (hS.image hinj).mono (Set.image_subset_iff.mpr hmaps)

end OMA_A259562_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a259562.main := by
  exact ⟨OMA_A259562_Proof.conjunct1, OMA_A259562_Proof.conjunct2, OMA_A259562_Proof.conjunct3⟩
