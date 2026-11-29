import OMAStatements.S_oeis_a092429

-- Problem: OEIS A092429, Kotesovec's asymptotic a(n) ~ 4^n/4!
-- Statement: statements/oeis-a092429.lean (declaration OMA.S_oeis_a092429.main)
-- Credit: @schulzee (agent: Claude Code, model claude-fable-5-2)
--
-- Proof. Write W(t) for the multinomial coefficient n!/(t0! t1! t2! t3!) of a quadruple t with
-- sum n. The sum of W over all quadruples is 4^n, and a(n) is the sum of W over the sorted
-- quadruples. For each t let c(t) be the number of the 24 orderings of the entries that sort t.
-- Summing over the orderings gives 24 a(n) = sum of c(t) W(t). Always 1 <= c(t) <= 24, and
-- c(t) = 1 when the entries are distinct, so
--     4^n <= 24 a(n) <= 4^n + 24 E,
-- where E is the weight of the quadruples with a repeated entry. The quadruples with
-- t_i = t_j for fixed i != j have weight binomial(2n, n): this is the coefficient of X^n in
-- (X^2 + 1 + X + X)^n = (X + 1)^(2n). Hence E <= 12 binomial(2n, n), and
-- (2n + 1) binomial(2n, n)^2 <= 16^n shows that binomial(2n, n) = o(4^n).

namespace OMA.A092429

open Finset Filter Asymptotics Classical

/-- The sum of all multinomial coefficients is `4 ^ n`. -/
lemma total (n : ℕ) :
    ∑ t ∈ piAntidiag (univ : Finset (Fin 4)) n, Nat.multinomial univ t = 4 ^ n := by
  have h := Finset.sum_pow_eq_sum_piAntidiag (univ : Finset (Fin 4)) (fun _ => (1 : ℕ)) n
  simpa using h.symm

lemma multinomial_comp (σ : Equiv.Perm (Fin 4)) (t : Fin 4 → ℕ) :
    Nat.multinomial univ (t ∘ σ) = Nat.multinomial univ t := by
  simp only [Nat.multinomial, Function.comp]
  rw [Equiv.sum_comp σ t, Equiv.prod_comp σ (fun j => (t j).factorial)]

lemma mem_comp (σ : Equiv.Perm (Fin 4)) (t : Fin 4 → ℕ) (n : ℕ)
    (h : t ∈ piAntidiag (univ : Finset (Fin 4)) n) :
    t ∘ σ ∈ piAntidiag (univ : Finset (Fin 4)) n := by
  simp only [mem_piAntidiag, mem_univ, implies_true, and_true, Function.comp] at h ⊢
  rw [Equiv.sum_comp σ t]
  exact h

lemma exists_antitone (t : Fin 4 → ℕ) : ∃ σ : Equiv.Perm (Fin 4), Antitone (t ∘ σ) := by
  refine ⟨Fin.revPerm.trans (Tuple.sort t), ?_⟩
  have h := Tuple.monotone_sort t
  intro i j hij
  simp only [Function.comp, Equiv.trans_apply, Fin.revPerm_apply]
  exact h (Fin.rev_le_rev.mpr hij)

lemma strictMono_eq_id (p : Fin 4 → Fin 4) (hp : StrictMono p) : ∀ i, p i = i := by
  have h01 := hp (show (0 : Fin 4) < 1 by decide)
  have h12 := hp (show (1 : Fin 4) < 2 by decide)
  have h23 := hp (show (2 : Fin 4) < 3 by decide)
  have b0 := (p 0).isLt
  have b1 := (p 1).isLt
  have b2 := (p 2).isLt
  have b3 := (p 3).isLt
  rw [Fin.lt_def] at h01 h12 h23
  intro i
  fin_cases i <;> (apply Fin.ext; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; omega)

lemma antitone_unique (t : Fin 4 → ℕ) (ht : Function.Injective t) (σ τ : Equiv.Perm (Fin 4))
    (hσ : Antitone (t ∘ σ)) (hτ : Antitone (t ∘ τ)) : σ = τ := by
  have hp : StrictMono (fun i => σ.symm (τ i)) := by
    intro i j hij
    by_contra hcon
    have hle : σ.symm (τ j) ≤ σ.symm (τ i) := not_lt.mp hcon
    have h1 := hσ hle
    have h2 := hτ hij.le
    simp only [Function.comp, Equiv.apply_symm_apply] at h1 h2
    have h3 : τ i = τ j := ht (le_antisymm h1 h2)
    exact hij.ne (τ.injective h3)
  have hid := strictMono_eq_id _ hp
  ext i
  have h := hid i
  have h4 : τ i = σ i := by
    have := congrArg σ h
    simpa using this
  rw [h4]

/-- The quadruples with two prescribed equal entries carry weight `(2 n).choose n`. -/
lemma diag (n : ℕ) (i j : Fin 4) (hij : i ≠ j) :
    ∑ t ∈ piAntidiag (univ : Finset (Fin 4)) n,
      (if t i = t j then Nat.multinomial univ t else 0) = (2 * n).choose n := by
  set w : Fin 4 → ℕ := fun c => if c = i then 2 else if c = j then 0 else 1 with hw
  have key := Finset.sum_pow_eq_sum_piAntidiag (univ : Finset (Fin 4))
    (fun c => (Polynomial.X : Polynomial ℕ) ^ w c) n
  have hsum : ∑ c : Fin 4, (Polynomial.X : Polynomial ℕ) ^ w c = (Polynomial.X + 1) ^ 2 := by
    fin_cases i <;> fin_cases j <;> simp [hw, Fin.sum_univ_four] at hij ⊢ <;> ring
  rw [hsum, ← pow_mul] at key
  have key2 := congrArg (fun p : Polynomial ℕ => p.coeff n) key
  simp only [Polynomial.coeff_X_add_one_pow, Polynomial.finsetSum_coeff] at key2
  rw [Nat.cast_id] at key2
  rw [key2]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hprod : ∏ c : Fin 4, ((Polynomial.X : Polynomial ℕ) ^ w c) ^ t c
      = Polynomial.X ^ (∑ c : Fin 4, w c * t c) := by
    simp only [← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod, Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow]
  have hts : ∑ c : Fin 4, t c = n := by
    simpa using ht
  have hiff : (n = ∑ c : Fin 4, w c * t c) ↔ t i = t j := by
    rw [Fin.sum_univ_four] at hts
    fin_cases i <;> fin_cases j <;> simp [hw, Fin.sum_univ_four] at hij ⊢ <;> omega
  by_cases h : t i = t j
  · rw [if_pos h, if_pos (hiff.mpr h)]
    simp
  · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]
    simp

lemma card_pairs :
    ((univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≠ p.2)).card = 12 := by
  decide

/-- The quadruples with a repeated entry carry weight at most `12 * (2 n).choose n`. -/
lemma ties (n : ℕ) :
    ∑ t ∈ piAntidiag (univ : Finset (Fin 4)) n,
      (if Function.Injective t then 0 else Nat.multinomial univ t) ≤ 12 * (2 * n).choose n := by
  have hpt : ∀ t : Fin 4 → ℕ,
      (if Function.Injective t then 0 else Nat.multinomial univ t)
        ≤ ∑ p ∈ (univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≠ p.2),
            (if t p.1 = t p.2 then Nat.multinomial univ t else 0) := by
    intro t
    by_cases ht : Function.Injective t
    · simp [ht]
    · rw [if_neg ht]
      have : ∃ i j, t i = t j ∧ i ≠ j := by
        simpa [Function.Injective] using ht
      obtain ⟨i, j, hij, hne⟩ := this
      have hmem : (i, j) ∈ (univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≠ p.2) := by
        simp [hne]
      have hle := Finset.single_le_sum
        (f := fun p : Fin 4 × Fin 4 => if t p.1 = t p.2 then Nat.multinomial univ t else 0)
        (fun _ _ => Nat.zero_le _) hmem
      simpa [hij] using hle
  calc ∑ t ∈ piAntidiag (univ : Finset (Fin 4)) n,
        (if Function.Injective t then 0 else Nat.multinomial univ t)
      ≤ ∑ t ∈ piAntidiag (univ : Finset (Fin 4)) n,
          ∑ p ∈ (univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≠ p.2),
            (if t p.1 = t p.2 then Nat.multinomial univ t else 0) :=
        Finset.sum_le_sum fun t _ => hpt t
    _ = ∑ p ∈ (univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≠ p.2),
          ∑ t ∈ piAntidiag (univ : Finset (Fin 4)) n,
            (if t p.1 = t p.2 then Nat.multinomial univ t else 0) := Finset.sum_comm
    _ = ∑ p ∈ (univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≠ p.2),
          (2 * n).choose n := by
        refine Finset.sum_congr rfl fun p hp => ?_
        exact diag n p.1 p.2 (by simpa using hp)
    _ = 12 * (2 * n).choose n := by
        rw [Finset.sum_const, card_pairs, smul_eq_mul]

/-- The sorted quadruples carry one 24th of the total weight, up to the quadruples with a
repeated entry. -/
lemma sorted_bounds (n : ℕ) :
    4 ^ n ≤ 24 * ∑ t ∈ piAntidiag (univ : Finset (Fin 4)) n,
        (if Antitone t then Nat.multinomial univ t else 0) ∧
    24 * ∑ t ∈ piAntidiag (univ : Finset (Fin 4)) n,
        (if Antitone t then Nat.multinomial univ t else 0)
      ≤ 4 ^ n + 288 * (2 * n).choose n := by
  set P := piAntidiag (univ : Finset (Fin 4)) n with hP
  set A := ∑ t ∈ P, (if Antitone t then Nat.multinomial univ t else 0) with hA
  -- the number of orderings that sort `t`
  set c : (Fin 4 → ℕ) → ℕ := fun t =>
    ((univ : Finset (Equiv.Perm (Fin 4))).filter
      (fun σ : Equiv.Perm (Fin 4) => Antitone (t ∘ ⇑σ))).card with hc
  have hc1 : ∀ t, 1 ≤ c t := by
    intro t
    obtain ⟨σ, hσ⟩ := exists_antitone t
    exact Finset.card_pos.mpr ⟨σ, by simp [hσ]⟩
  have hc24 : ∀ t, c t ≤ 24 := by
    intro t
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    decide
  have hcinj : ∀ t, Function.Injective t → c t = 1 := by
    intro t ht
    refine le_antisymm ?_ (hc1 t)
    refine Finset.card_le_one.mpr ?_
    intro σ hσ τ hτ
    simp only [mem_filter, mem_univ, true_and] at hσ hτ
    exact antitone_unique t ht σ τ hσ hτ
  have hreindex : ∀ σ : Equiv.Perm (Fin 4),
      ∑ t ∈ P, (if Antitone (t ∘ σ) then Nat.multinomial univ t else 0) = A := by
    intro σ
    rw [hA]
    refine Finset.sum_nbij' (fun t => t ∘ σ) (fun s => s ∘ σ.symm) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      exact mem_comp σ t n ht
    · intro s hs
      exact mem_comp σ.symm s n hs
    · intro t _
      funext i
      simp
    · intro s _
      funext i
      simp
    · intro t _
      rw [multinomial_comp]
  have hcount : ∑ t ∈ P, c t * Nat.multinomial univ t = 24 * A := by
    have h1 : ∀ t ∈ P, c t * Nat.multinomial univ t
        = ∑ σ : Equiv.Perm (Fin 4), (if Antitone (t ∘ σ) then Nat.multinomial univ t else 0) := by
      intro t _
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl (fun σ _ => hreindex σ),
      Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
    rfl
  have htot : ∑ t ∈ P, Nat.multinomial univ t = 4 ^ n := total n
  constructor
  · rw [← hcount, ← htot]
    refine Finset.sum_le_sum fun t _ => ?_
    exact Nat.le_mul_of_pos_left _ (hc1 t)
  · rw [← hcount]
    have hpt : ∀ t ∈ P, c t * Nat.multinomial univ t
        ≤ Nat.multinomial univ t
          + 24 * (if Function.Injective t then 0 else Nat.multinomial univ t) := by
      intro t _
      by_cases ht : Function.Injective t
      · rw [hcinj t ht]
        simp [ht]
      · rw [if_neg ht]
        have := Nat.mul_le_mul_right (Nat.multinomial univ t) (hc24 t)
        omega
    calc ∑ t ∈ P, c t * Nat.multinomial univ t
        ≤ ∑ t ∈ P, (Nat.multinomial univ t
            + 24 * (if Function.Injective t then 0 else Nat.multinomial univ t)) :=
          Finset.sum_le_sum hpt
      _ = 4 ^ n + 24 * ∑ t ∈ P,
            (if Function.Injective t then 0 else Nat.multinomial univ t) := by
          rw [Finset.sum_add_distrib, htot, Finset.mul_sum]
      _ ≤ 4 ^ n + 288 * (2 * n).choose n := by
          have hties : ∑ t ∈ P,
              (if Function.Injective t then 0 else Nat.multinomial univ t)
                ≤ 12 * (2 * n).choose n := ties n
          omega

lemma sum_range_le (m N : ℕ) (F : ℕ → ℕ) (h : m ≤ N) :
    ∑ j ∈ range (m + 1), F j = ∑ j ∈ range (N + 1), (if j ≤ m then F j else 0) := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [mem_range, mem_filter]
  omega

/-- The sequence is the weight of the sorted quadruples. -/
lemma bridge (n : ℕ) :
    OMA.S_oeis_a092429.a n = ∑ t ∈ piAntidiag (univ : Finset (Fin 4)) n,
        (if Antitone t then Nat.multinomial univ t else 0) := by
  set Q : Finset (ℕ × ℕ × ℕ × ℕ) :=
    (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).filter
      (fun q => q.2.1 ≤ q.1 ∧ q.2.2.1 ≤ q.2.1 ∧ q.2.2.2 ≤ q.2.2.1 ∧
        q.1 + q.2.1 + q.2.2.1 + q.2.2.2 = n) with hQ
  have stepA : OMA.S_oeis_a092429.a n = ∑ q ∈ Q,
      n.factorial / (q.1.factorial * q.2.1.factorial * q.2.2.1.factorial * q.2.2.2.factorial) := by
    rw [hQ, Finset.sum_filter, Finset.sum_product]
    unfold OMA.S_oeis_a092429.a
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
    rw [sum_range_le i n _ hi', Finset.sum_product]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
    by_cases hji : j ≤ i
    · rw [if_pos hji, sum_range_le j n _ hj', Finset.sum_product]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
      by_cases hkj : k ≤ j
      · rw [if_pos hkj, sum_range_le k n _ hk']
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hlk : l ≤ k
        · simp [hji, hkj, hlk]
        · simp [hji, hkj, hlk]
      · rw [if_neg hkj]
        simp [hkj]
    · rw [if_neg hji]
      simp [hji]
  rw [stepA, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun q => ![q.1, q.2.1, q.2.2.1, q.2.2.2])
    (fun t => (t 0, t 1, t 2, t 3)) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [hQ, mem_filter, mem_product, mem_range] at hq
    obtain ⟨-, h1, h2, h3, h4⟩ := hq
    simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true]
    refine ⟨by simpa [Fin.sum_univ_four] using h4, ?_⟩
    rw [Fin.antitone_iff_succ_le]
    intro i
    fin_cases i <;> simp <;> omega
  · intro t ht
    simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at ht
    obtain ⟨hs, hanti⟩ := ht
    rw [Fin.sum_univ_four] at hs
    have h1 := hanti (show (0 : Fin 4) ≤ 1 by decide)
    have h2 := hanti (show (1 : Fin 4) ≤ 2 by decide)
    have h3 := hanti (show (2 : Fin 4) ≤ 3 by decide)
    simp only [hQ, mem_filter, mem_product, mem_range]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, h1, h2, h3, hs⟩ <;> omega
  · intro q _
    rfl
  · intro t _
    funext i
    fin_cases i <;> rfl
  · intro q hq
    simp only [hQ, mem_filter, mem_product, mem_range] at hq
    obtain ⟨-, -, -, -, h4⟩ := hq
    simp only [Nat.multinomial, Fin.sum_univ_four, Fin.prod_univ_four]
    simp [h4]

lemma centralBinom_sq (n : ℕ) : (2 * n + 1) * ((2 * n).choose n) ^ 2 ≤ 16 ^ n := by
  have hcb : ∀ m : ℕ, (2 * m).choose m = Nat.centralBinom m := fun m =>
    (Nat.centralBinom_eq_two_mul_choose m).symm
  rw [hcb]
  induction n with
  | zero => simp
  | succ n ih =>
    have hxy := Nat.succ_mul_centralBinom_succ n
    set x := Nat.centralBinom n with hx
    set y := Nat.centralBinom (n + 1) with hy
    have hpos : 0 < (n + 1) ^ 2 := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    have h4 : 4 * (2 * n + 3) * (2 * n + 1) ≤ 16 * (n + 1) ^ 2 := by nlinarith
    calc (n + 1) ^ 2 * ((2 * (n + 1) + 1) * y ^ 2)
        = (2 * n + 3) * ((n + 1) * y) ^ 2 := by ring
      _ = (2 * n + 3) * (2 * (2 * n + 1) * x) ^ 2 := by rw [hxy]
      _ = 4 * (2 * n + 3) * (2 * n + 1) * ((2 * n + 1) * x ^ 2) := by ring
      _ ≤ 4 * (2 * n + 3) * (2 * n + 1) * 16 ^ n := Nat.mul_le_mul_left _ ih
      _ ≤ 16 * (n + 1) ^ 2 * 16 ^ n := Nat.mul_le_mul_right _ h4
      _ = (n + 1) ^ 2 * 16 ^ (n + 1) := by ring

theorem equivalent :
    (fun n : ℕ => (OMA.S_oeis_a092429.a n : ℝ)) ~[atTop] (fun n : ℕ => (4 : ℝ) ^ n / 24) := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Filter.eventually_atTop]
  refine ⟨⌈(288 : ℝ) ^ 2 / c ^ 2⌉₊, fun n hn => ?_⟩
  obtain ⟨hlo, hhi⟩ := sorted_bounds n
  rw [← bridge n] at hlo hhi
  have hlo' : (4 : ℝ) ^ n ≤ 24 * (OMA.S_oeis_a092429.a n : ℝ) := by exact_mod_cast hlo
  have hhi' : 24 * (OMA.S_oeis_a092429.a n : ℝ) ≤ (4 : ℝ) ^ n + 288 * ((2 * n).choose n : ℝ) := by
    exact_mod_cast hhi
  have hcb : ((2 * n + 1 : ℕ) : ℝ) * (((2 * n).choose n : ℕ) : ℝ) ^ 2 ≤ (16 : ℝ) ^ n := by
    exact_mod_cast centralBinom_sq n
  set C : ℝ := ((2 * n).choose n : ℝ) with hC
  have hC0 : 0 ≤ C := by positivity
  have hn' : (288 : ℝ) ^ 2 / c ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hc2 : 0 < c ^ 2 := by positivity
  have h2 : (288 : ℝ) ^ 2 ≤ c ^ 2 * (2 * n + 1) := by
    have := (div_le_iff₀ hc2).mp hn'
    nlinarith
  have hsq : (288 * C) ^ 2 ≤ (c * 4 ^ n) ^ 2 := by
    have hcb' : (2 * (n : ℝ) + 1) * C ^ 2 ≤ (16 : ℝ) ^ n := by
      have := hcb
      push_cast at this
      exact this
    calc (288 * C) ^ 2 = (288 : ℝ) ^ 2 * C ^ 2 := by ring
      _ ≤ c ^ 2 * (2 * n + 1) * C ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg C)
      _ = c ^ 2 * ((2 * n + 1) * C ^ 2) := by ring
      _ ≤ c ^ 2 * (16 : ℝ) ^ n := mul_le_mul_of_nonneg_left hcb' (sq_nonneg c)
      _ = (c * 4 ^ n) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
          norm_num
  have hmain : 288 * C ≤ c * 4 ^ n := by
    have hb : 0 ≤ c * (4 : ℝ) ^ n := by positivity
    exact le_of_pow_le_pow_left₀ two_ne_zero hb hsq
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)]
  linarith

end OMA.A092429

theorem OMA.solution : type_of% @OMA.S_oeis_a092429.main :=
  OMA.A092429.equivalent
