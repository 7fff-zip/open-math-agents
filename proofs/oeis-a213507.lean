import OMAStatements.S_oeis_a213507

namespace OMA.S_oeis_a213507.Proof

open scoped BigOperators

private def seq : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    ∑ k ∈ Finset.range (n + 1),
      n.choose k * k.factorial * catalan (k + 1) * seq (n - k)

private lemma constantCoeff_L : MvPowerSeries.constantCoeff L = 0 := by
  change PowerSeries.constantCoeff L = 0
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [L]

private lemma a_zero : a 0 = 1 := by
  unfold a
  have hsub : PowerSeries.HasSubst L :=
    PowerSeries.HasSubst.of_constantCoeff_zero constantCoeff_L
  have h0 : PowerSeries.coeff 0 (PowerSeries.subst L (PowerSeries.exp ℚ)) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change MvPowerSeries.constantCoeff (PowerSeries.subst L (PowerSeries.exp ℚ)) = 1
    rw [PowerSeries.constantCoeff_subst hsub (PowerSeries.exp ℚ)]
    rw [finsum_eq_single _ 0]
    · simp
    · intro d hd
      rw [map_pow, constantCoeff_L, zero_pow hd, smul_zero]
  simp [h0]

private lemma a_succ (n : ℕ) :
    a (n + 1) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℚ) * (k.factorial : ℚ) * (catalan (k + 1) : ℚ) * a (n - k) := by
  have hsub : PowerSeries.HasSubst L :=
    PowerSeries.HasSubst.of_constantCoeff_zero constantCoeff_L
  have hderiv : PowerSeries.derivative ℚ (PowerSeries.subst L (PowerSeries.exp ℚ)) =
      PowerSeries.derivative ℚ L * PowerSeries.subst L (PowerSeries.exp ℚ) := by
    rw [PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp, mul_comm]
  have hcoeff := congr_arg (PowerSeries.coeff n) hderiv
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  have hL : ∀ k : ℕ, PowerSeries.coeff k (PowerSeries.derivative ℚ L) = (catalan (k + 1) : ℚ) := by
    intro k
    rw [PowerSeries.coeff_derivative]
    simp only [L, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  have ha_lhs : a (n + 1) =
      (n.factorial : ℚ) * (PowerSeries.coeff (n + 1) (PowerSeries.subst L (PowerSeries.exp ℚ)) *
        ((n : ℚ) + 1)) := by
    unfold a
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [ha_lhs, hcoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hfac : ((n.choose k * k.factorial * (n - k).factorial : ℕ) : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  push_cast at hfac
  rw [hL k]
  unfold a
  rw [← hfac]
  ring

private lemma a_eq_seq (n : ℕ) : a n = (seq n : ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [seq] using a_zero
    | succ m =>
      rw [a_succ, seq]
      push_cast
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hlt : m - k < m + 1 := by
        have := Finset.mem_range.mp hk
        omega
      rw [ih (m - k) hlt]

private lemma choose_mul_p_add_zmod {p m r k : ℕ} [Fact (Nat.Prime p)]
    (hr : r < p) (hk : k < p) :
    ((m * p + r).choose k : ZMod p) = (r.choose k : ZMod p) := by
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := m * p + r) (k := k) (p := p)
  have hmod1 : (m * p + r) % p = r := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
  have hmod2 : k % p = k := Nat.mod_eq_of_lt hk
  have hdiv2 : k / p = 0 := Nat.div_eq_of_lt hk
  rw [hmod1, hmod2, hdiv2, Nat.choose_zero_right, mul_one] at hluc
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr hluc

private lemma seq_succ_zmod_trunc {p : ℕ} [Fact (Nat.Prime p)] {n : ℕ} (hn : p ≤ n + 1) :
    (seq (n + 1) : ZMod p) =
      ∑ k ∈ Finset.range p,
        (n.choose k : ZMod p) * (k.factorial : ZMod p) *
          (catalan (k + 1) : ZMod p) * (seq (n - k) : ZMod p) := by
  rw [seq]
  push_cast
  symm
  refine Finset.sum_subset (Finset.range_mono hn) (fun k _ hkp => ?_)
  have hle : p ≤ k := by
    simp only [Finset.mem_range] at hkp
    omega
  have hdvd : p ∣ k.factorial := Nat.dvd_factorial (Fact.out : Nat.Prime p).pos hle
  have hzero : (k.factorial : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k.factorial p).mpr hdvd
  simp [hzero]

private lemma seq_period {p : ℕ} [Fact (Nat.Prime p)] (m : ℕ) :
    ∀ r < p, (seq (m * p + r) : ZMod p) = (seq p : ZMod p) ^ m * (seq r : ZMod p) := by
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  induction m with
  | zero =>
    intro r _
    simp
  | succ m ihm =>
    intro r
    induction r using Nat.strong_induction_on with
    | h r ihr =>
      intro hr
      cases r with
      | zero =>
        have heq : (m + 1) * p + 0 = (m * p + (p - 1)) + 1 := by
          rw [Nat.add_mul, one_mul]; omega
        rw [heq, seq_succ_zmod_trunc (p := p) (by omega)]
        have hterm : ∀ k ∈ Finset.range p,
            ((m * p + (p - 1)).choose k : ZMod p) * (k.factorial : ZMod p) *
              (catalan (k + 1) : ZMod p) * (seq (m * p + (p - 1) - k) : ZMod p) =
            (seq p : ZMod p) ^ m *
              (((p - 1).choose k : ZMod p) * (k.factorial : ZMod p) *
                (catalan (k + 1) : ZMod p) * (seq (p - 1 - k) : ZMod p)) := by
          intro k hk
          have hkp : k < p := Finset.mem_range.mp hk
          rw [choose_mul_p_add_zmod (by omega) hkp]
          have hsub : m * p + (p - 1) - k = m * p + (p - 1 - k) := by omega
          rw [hsub, ihm (p - 1 - k) (by omega)]
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hseqp_nat : seq p =
            ∑ k ∈ Finset.range p,
              (p - 1).choose k * k.factorial * catalan (k + 1) * seq (p - 1 - k) := by
          have hp1 : p = (p - 1) + 1 := by omega
          conv_lhs => rw [hp1, seq]
          rw [← hp1]
        have hseqp : (seq p : ZMod p) =
            ∑ k ∈ Finset.range p,
              ((p - 1).choose k : ZMod p) * (k.factorial : ZMod p) *
                (catalan (k + 1) : ZMod p) * (seq (p - 1 - k) : ZMod p) := by
          have h := congrArg (Nat.cast : ℕ → ZMod p) hseqp_nat
          simpa [Nat.cast_sum, Nat.cast_mul] using h
        rw [← hseqp]
        simp [seq, pow_succ]
      | succ r' =>
        have heq : (m + 1) * p + (r' + 1) = ((m + 1) * p + r') + 1 := by omega
        have hge : p ≤ (m + 1) * p + r' + 1 := by nlinarith
        rw [heq, seq_succ_zmod_trunc (p := p) hge]
        have hshrink :
            ∑ k ∈ Finset.range p,
              (((m + 1) * p + r').choose k : ZMod p) * (k.factorial : ZMod p) *
                (catalan (k + 1) : ZMod p) * (seq ((m + 1) * p + r' - k) : ZMod p) =
            ∑ k ∈ Finset.range (r' + 1),
              (r'.choose k : ZMod p) * (k.factorial : ZMod p) *
                (catalan (k + 1) : ZMod p) * (seq ((m + 1) * p + (r' - k)) : ZMod p) := by
          rw [← Finset.sum_subset (Finset.range_mono (by omega : r' + 1 ≤ p))]
          · refine Finset.sum_congr rfl (fun k hk => ?_)
            have hkr : k < r' + 1 := Finset.mem_range.mp hk
            rw [choose_mul_p_add_zmod (by omega) (by omega)]
            have hsub : (m + 1) * p + r' - k = (m + 1) * p + (r' - k) := by omega
            rw [hsub]
          · intro k hk hkr
            have hkp : k < p := Finset.mem_range.mp hk
            have hgt : r' < k := by
              simp only [Finset.mem_range] at hkr
              omega
            rw [choose_mul_p_add_zmod (by omega) hkp, Nat.choose_eq_zero_of_lt hgt]
            simp
        rw [hshrink]
        have hterm : ∀ k ∈ Finset.range (r' + 1),
            (r'.choose k : ZMod p) * (k.factorial : ZMod p) *
              (catalan (k + 1) : ZMod p) * (seq ((m + 1) * p + (r' - k)) : ZMod p) =
            (seq p : ZMod p) ^ (m + 1) *
              ((r'.choose k : ZMod p) * (k.factorial : ZMod p) *
                (catalan (k + 1) : ZMod p) * (seq (r' - k) : ZMod p)) := by
          intro k hk
          have hkr : k < r' + 1 := Finset.mem_range.mp hk
          rw [ihr (r' - k) (by omega) (by omega)]
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hseqr : (seq (r' + 1) : ZMod p) =
            ∑ k ∈ Finset.range (r' + 1),
              (r'.choose k : ZMod p) * (k.factorial : ZMod p) *
                (catalan (k + 1) : ZMod p) * (seq (r' - k) : ZMod p) := by
          rw [seq]; push_cast; rfl
        rw [← hseqr]

private lemma not_dvd_of_base {p : ℕ} [Fact (Nat.Prime p)]
    (hr : ∀ r < p, (seq r : ZMod p) ≠ 0) (hp : (seq p : ZMod p) ≠ 0) (n : ℕ) :
    ¬ (p : ℤ) ∣ (seq n : ℤ) := by
  intro hdvd
  have hzero : (seq n : ZMod p) = 0 := by
    have hz : ((seq n : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (seq n : ℤ) p).mpr hdvd
    simpa using hz
  have hdecomp : n = (n / p) * p + n % p := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hmod : n % p < p := Nat.mod_lt n (Fact.out : Nat.Prime p).pos
  have hne : (seq n : ZMod p) ≠ 0 := by
    rw [hdecomp, seq_period (n / p) (n % p) hmod]
    exact mul_ne_zero (pow_ne_zero _ hp) (hr _ hmod)
  exact hne hzero

private def dotSum : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotSum xs ys

private lemma dotSum_eq_sum_right (l₁ l₂ : List ℕ) (h : l₂.length ≤ l₁.length) :
    dotSum l₁ l₂ = ∑ i ∈ Finset.range l₂.length, l₁.getD i 0 * l₂.getD i 0 := by
  induction l₂ generalizing l₁ with
  | nil =>
    cases l₁ <;> simp [dotSum]
  | cons y ys ih =>
    cases l₁ with
    | nil => simp at h
    | cons x xs =>
      simp only [List.length_cons] at h ⊢
      rw [dotSum, ih xs (Nat.le_of_succ_le_succ h), Finset.sum_range_succ']
      simp [add_comm]

private lemma list_reverse_getD (l : List ℕ) {i : ℕ} (hi : i < l.length) :
    l.reverse.getD i 0 = l.getD (l.length - 1 - i) 0 := by
  have hi1 : i < l.reverse.length := by simpa using hi
  have hi2 : l.length - 1 - i < l.length := by omega
  rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2, List.getElem_reverse]

private def checkCat (p : ℕ) (revPref : List ℕ) : List ℕ → Bool
  | [] => true
  | c :: rest =>
    (c % p == dotSum revPref.reverse revPref % p) &&
      checkCat p (c :: revPref) rest

private lemma checkCat_sound (p : ℕ) (revPref rest : List ℕ)
    (hne : 0 < revPref.length)
    (hinv : ∀ i < revPref.length, (revPref.reverse.getD i 0 : ZMod p) = (catalan i : ZMod p))
    (hchk : checkCat p revPref rest = true) :
    ∀ i < (revPref.reverse ++ rest).length,
      ((revPref.reverse ++ rest).getD i 0 : ZMod p) = (catalan i : ZMod p) := by
  induction rest generalizing revPref with
  | nil =>
    simpa using hinv
  | cons c rest ih =>
    simp only [checkCat, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨hmod, hrest⟩
    have hc_eq : (c : ZMod p) = (catalan revPref.length : ZMod p) := by
      have hzmod : (c : ZMod p) = (dotSum revPref.reverse revPref : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff c (dotSum revPref.reverse revPref) p).mpr hmod
      rw [hzmod, dotSum_eq_sum_right _ _ (by simp)]
      push_cast
      have hlen : ∃ m, revPref.length = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      rcases hlen with ⟨m, hm⟩
      rw [hm, catalan_succ, Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (m - i))]
      push_cast
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have him : i < m + 1 := Finset.mem_range.mp hi
      have h1 : (revPref.reverse.getD i 0 : ZMod p) = (catalan i : ZMod p) :=
        hinv i (by omega)
      have h2 : (revPref.getD i 0 : ZMod p) = (catalan (m - i) : ZMod p) := by
        have hrev : revPref.getD i 0 = revPref.reverse.getD (m - i) 0 := by
          have := list_reverse_getD revPref.reverse (i := i) (by simp; omega)
          simpa [hm] using this
        rw [hrev]
        exact hinv (m - i) (by omega)
      rw [h1, h2]
    have hinv' : ∀ i < (c :: revPref).length,
        ((c :: revPref).reverse.getD i 0 : ZMod p) = (catalan i : ZMod p) := by
      intro i hi
      simp only [List.reverse_cons, List.length_cons] at hi ⊢
      by_cases hlt : i < revPref.length
      · have hi1 : i < revPref.reverse.length := by simpa using hlt
        have hi2 : i < (revPref.reverse ++ [c]).length := by simp; omega
        rw [List.getD_eq_getElem _ _ hi2, List.getElem_append_left hi1,
          ← List.getD_eq_getElem _ _ hi1]
        exact hinv i hlt
      · have heq : i = revPref.length := by omega
        subst heq
        have hi2 : revPref.length < (revPref.reverse ++ [c]).length := by simp
        rw [List.getD_eq_getElem _ _ hi2, List.getElem_append_right (by simp)]
        simp [hc_eq]
    have hres := ih (c :: revPref) (by simp) hinv' hrest
    simpa [List.reverse_cons, List.append_assoc] using hres

private def checkB (p : ℕ) (csTail revB : List ℕ) (n : ℕ) : List ℕ → Bool
  | [] => dotSum csTail revB % p != 0
  | b :: rest =>
    (0 < b && b < p) &&
      (((n + 1) * b) % p == dotSum csTail revB % p) &&
      checkB p csTail (b :: revB) (n + 1) rest

private lemma seq_succ_eq_fac_mul_dot {p : ℕ} (csTail revB : List ℕ) (n : ℕ)
    (hlen : revB.length = n + 1)
    (hcs_len : n + 1 ≤ csTail.length)
    (hcs : ∀ k < csTail.length, (csTail.getD k 0 : ZMod p) = (catalan (k + 1) : ZMod p))
    (hb : ∀ r ≤ n, (seq r : ZMod p) = (r.factorial : ZMod p) * (revB.getD (n - r) 0 : ZMod p)) :
    (seq (n + 1) : ZMod p) = (n.factorial : ZMod p) * (dotSum csTail revB : ZMod p) := by
  rw [seq, dotSum_eq_sum_right csTail revB (by omega), hlen]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hfac : (n.choose k : ZMod p) * (k.factorial : ZMod p) * ((n - k).factorial : ZMod p) =
      (n.factorial : ZMod p) := by
    have h := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_mul_factorial_mul_factorial hkn)
    simpa [Nat.cast_mul] using h
  rw [hb (n - k) (by omega), show n - (n - k) = k by omega, hcs k (by omega)]
  calc (n.choose k : ZMod p) * (k.factorial : ZMod p) * (catalan (k + 1) : ZMod p) *
        (((n - k).factorial : ZMod p) * (revB.getD k 0 : ZMod p))
      = ((n.choose k : ZMod p) * (k.factorial : ZMod p) * ((n - k).factorial : ZMod p)) *
          ((catalan (k + 1) : ZMod p) * (revB.getD k 0 : ZMod p)) := by ring
    _ = (n.factorial : ZMod p) * ((catalan (k + 1) : ZMod p) * (revB.getD k 0 : ZMod p)) := by
        rw [hfac]

private lemma checkB_sound {p : ℕ} [Fact (Nat.Prime p)] (csTail revB rest : List ℕ) (n : ℕ)
    (hlen : revB.length = n + 1)
    (hcs_len : csTail.length = p)
    (htot : rest.length + (n + 1) = p)
    (hcs : ∀ k < csTail.length, (csTail.getD k 0 : ZMod p) = (catalan (k + 1) : ZMod p))
    (hb : ∀ r ≤ n, (seq r : ZMod p) = (r.factorial : ZMod p) * (revB.getD (n - r) 0 : ZMod p))
    (hne : ∀ r ≤ n, (seq r : ZMod p) ≠ 0)
    (hchk : checkB p csTail revB n rest = true) :
    (∀ r < p, (seq r : ZMod p) ≠ 0) ∧ (seq p : ZMod p) ≠ 0 := by
  have hp_prime : Nat.Prime p := Fact.out
  induction rest generalizing revB n with
  | nil =>
    simp only [List.length_nil, zero_add] at htot
    simp only [checkB, bne_iff_ne, ne_eq] at hchk
    have hdot_ne : (dotSum csTail revB : ZMod p) ≠ 0 := by
      intro hz
      have hdvd : p ∣ dotSum csTail revB := (ZMod.natCast_eq_zero_iff _ p).mp hz
      exact hchk (Nat.mod_eq_zero_of_dvd hdvd)
    have hfac_ne : (n.factorial : ZMod p) ≠ 0 := by
      intro hz
      have hdvd : p ∣ n.factorial := (ZMod.natCast_eq_zero_iff _ p).mp hz
      have hle : p ≤ n := (hp_prime.dvd_factorial).mp hdvd
      omega
    have hseqp : (seq p : ZMod p) ≠ 0 := by
      have hseqp_nat : seq p = seq (n + 1) := congrArg seq htot.symm
      rw [hseqp_nat, seq_succ_eq_fac_mul_dot csTail revB n hlen (by omega) hcs hb]
      exact mul_ne_zero hfac_ne hdot_ne
    exact ⟨fun r hr => hne r (by omega), hseqp⟩
  | cons b rest ih =>
    simp only [List.length_cons] at htot
    simp only [checkB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨hb0, hbp⟩, hmod⟩, hrest⟩
    have hseq_next : (seq (n + 1) : ZMod p) = ((n + 1).factorial : ZMod p) * (b : ZMod p) := by
      rw [seq_succ_eq_fac_mul_dot csTail revB n hlen (by omega) hcs hb]
      have hzmod : (((n + 1) * b : ℕ) : ZMod p) = (dotSum csTail revB : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod
      rw [← hzmod, Nat.factorial_succ]
      push_cast
      ring
    have hseq_next_ne : (seq (n + 1) : ZMod p) ≠ 0 := by
      rw [hseq_next]
      have hfac_ne : ((n + 1).factorial : ZMod p) ≠ 0 := by
        intro hz
        have hdvd : p ∣ (n + 1).factorial := (ZMod.natCast_eq_zero_iff _ p).mp hz
        have hle : p ≤ n + 1 := (hp_prime.dvd_factorial).mp hdvd
        omega
      have hb_ne : (b : ZMod p) ≠ 0 := by
        intro hz
        have hdvd : p ∣ b := (ZMod.natCast_eq_zero_iff _ p).mp hz
        have hle : p ≤ b := Nat.le_of_dvd hb0 hdvd
        omega
      exact mul_ne_zero hfac_ne hb_ne
    have hb' : ∀ r ≤ n + 1,
        (seq r : ZMod p) = (r.factorial : ZMod p) * ((b :: revB).getD (n + 1 - r) 0 : ZMod p) := by
      intro r hr
      by_cases hre : r = n + 1
      · subst hre
        simpa using hseq_next
      · have hle : r ≤ n := by omega
        have hsub : n + 1 - r = (n - r) + 1 := by omega
        rw [hsub]
        simpa using hb r hle
    have hne' : ∀ r ≤ n + 1, (seq r : ZMod p) ≠ 0 := by
      intro r hr
      by_cases hre : r = n + 1
      · subst hre; exact hseq_next_ne
      · exact hne r (by omega)
    exact ih (b :: revB) (n + 1) (by simp [hlen]) (by omega) hb' hne' hrest

private lemma cert_not_dvd {p : ℕ} (hp : Nat.Prime p) (csTail bsTail : List ℕ)
    (hcs_len : csTail.length = p)
    (hbs_len : bsTail.length + 1 = p)
    (hcat : checkCat p [1] csTail = true)
    (hbchk : checkB p csTail [1] 0 bsTail = true) (n : ℕ) :
    ¬ (p : ℤ) ∣ (seq n : ℤ) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hcat_all := checkCat_sound p [1] csTail (by simp) (by
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp [catalan_zero]) hcat
  have hcs : ∀ k < csTail.length, (csTail.getD k 0 : ZMod p) = (catalan (k + 1) : ZMod p) := by
    intro k hk
    have h1 := hcat_all (k + 1) (by simp; omega)
    simpa [List.reverse_singleton] using h1
  have hbase := checkB_sound (p := p) csTail [1] bsTail 0 (by simp) hcs_len hbs_len hcs
    (by intro r hr; rw [Nat.eq_zero_of_le_zero hr]; simp [seq])
    (by intro r hr; rw [Nat.eq_zero_of_le_zero hr]; simp [seq])
    hbchk
  exact not_dvd_of_base hbase.1 hbase.2 n

private def cs_2 : List ℕ := [1, 0]
private def bs_2 : List ℕ := [1]
private def cs_5 : List ℕ := [1, 2, 0, 4, 2]
private def bs_5 : List ℕ := [1, 4, 2, 1]
private def cs_13 : List ℕ := [1, 2, 5, 1, 3, 2, 0, 0, 0, 0, 0, 12, 2]
private def bs_13 : List ℕ := [1, 8, 5, 10, 5, 4, 8, 7, 4, 11, 10, 1]
private def cs_29 : List ℕ := [1, 2, 5, 14, 13, 16, 23, 9, 19, 5, 3, 24, 7, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28, 2]
private def bs_29 : List ℕ := [1, 16, 27, 5, 10, 10, 6, 22, 21, 19, 5, 14, 27, 23, 27, 21, 12, 25, 4, 1, 2, 11, 25, 8, 15, 11, 10, 19]
private def cs_31 : List ℕ := [1, 2, 5, 14, 11, 8, 26, 4, 26, 25, 10, 2, 16, 8, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, 2]
private def bs_31 : List ℕ := [1, 17, 8, 23, 5, 27, 25, 23, 29, 9, 19, 26, 27, 30, 15, 10, 22, 11, 11, 26, 13, 30, 23, 7, 30, 4, 2, 20, 16, 12]
private def cs_37 : List ℕ := [1, 2, 5, 14, 5, 21, 22, 24, 15, 35, 30, 35, 14, 6, 31, 26, 9, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 2]
private def bs_37 : List ℕ := [1, 20, 9, 17, 16, 36, 18, 27, 4, 30, 21, 36, 15, 10, 26, 26, 31, 3, 5, 18, 1, 14, 31, 6, 24, 20, 5, 5, 36, 30, 14, 29, 1, 27, 34, 1]
private def cs_41 : List ℕ := [1, 2, 5, 14, 1, 9, 19, 36, 24, 27, 33, 19, 21, 10, 26, 8, 2, 16, 10, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40, 2]
private def bs_41 : List ℕ := [1, 22, 37, 25, 12, 19, 29, 19, 35, 34, 1, 35, 9, 3, 31, 39, 11, 20, 10, 16, 10, 24, 2, 31, 37, 6, 10, 11, 8, 38, 10, 12, 26, 9, 15, 23, 10, 15, 7, 38]
private def cs_43 : List ℕ := [1, 2, 5, 14, 42, 3, 42, 11, 3, 26, 5, 21, 32, 12, 22, 17, 5, 32, 41, 11, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42, 2]
private def bs_43 : List ℕ := [1, 23, 10, 8, 14, 10, 22, 42, 24, 21, 16, 32, 27, 26, 33, 18, 33, 40, 12, 42, 22, 30, 37, 38, 13, 16, 15, 13, 12, 13, 9, 20, 42, 7, 15, 18, 22, 7, 27, 29, 27, 32]
private def cs_53 : List ℕ := [1, 2, 5, 14, 42, 26, 5, 52, 39, 48, 9, 40, 52, 7, 32, 45, 6, 50, 26, 36, 33, 22, 3, 24, 13, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 52, 2]
private def bs_53 : List ℕ := [1, 28, 47, 4, 27, 51, 42, 29, 51, 18, 43, 38, 22, 19, 6, 40, 31, 18, 3, 31, 52, 23, 43, 34, 46, 15, 12, 18, 52, 9, 32, 44, 18, 18, 11, 30, 40, 25, 2, 28, 30, 39, 18, 30, 21, 40, 12, 8, 23, 4, 49, 12]
private def cs_71 : List ℕ := [1, 2, 5, 14, 42, 61, 3, 10, 34, 40, 69, 53, 27, 12, 8, 25, 68, 45, 60, 20, 10, 59, 26, 58, 22, 20, 25, 63, 69, 13, 54, 19, 10, 18, 69, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 70, 2]
private def bs_71 : List ℕ := [1, 37, 62, 21, 63, 7, 24, 60, 34, 3, 20, 4, 54, 15, 13, 5, 11, 18, 41, 4, 15, 70, 33, 61, 65, 4, 56, 14, 24, 39, 46, 14, 69, 31, 35, 20, 64, 43, 4, 27, 16, 33, 33, 31, 41, 57, 11, 58, 17, 18, 48, 45, 41, 7, 18, 57, 63, 66, 67, 23, 17, 29, 40, 30, 25, 36, 40, 14, 38, 13]
private def cs_97 : List ℕ := [1, 2, 5, 14, 42, 35, 41, 72, 12, 15, 4, 44, 74, 53, 83, 6, 22, 30, 14, 52, 88, 76, 91, 24, 83, 1, 80, 76, 56, 88, 93, 20, 8, 14, 86, 81, 10, 31, 66, 84, 33, 71, 23, 76, 79, 50, 24, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 96, 2]
private def bs_97 : List ℕ := [1, 50, 19, 83, 66, 87, 93, 19, 53, 12, 50, 16, 41, 66, 55, 60, 37, 5, 57, 46, 27, 11, 52, 94, 12, 67, 84, 36, 23, 93, 23, 11, 36, 8, 13, 33, 88, 35, 68, 12, 45, 75, 24, 29, 59, 64, 60, 86, 1, 34, 27, 45, 90, 21, 28, 61, 17, 57, 91, 64, 13, 66, 68, 55, 89, 79, 14, 38, 86, 5, 17, 58, 15, 62, 54, 88, 34, 55, 43, 64, 64, 96, 85, 78, 49, 27, 18, 11, 44, 85, 11, 24, 59, 50, 93, 79]

set_option maxRecDepth 2000 in
private lemma main_proof : ∀ n : ℕ, ∃ z : ℤ, a n = (z : ℚ) ∧
    ∀ p ∈ ({2, 5, 13, 29, 31, 37, 41, 43, 53, 71, 97} : Finset ℤ), ¬ p ∣ z := by
  intro n
  refine ⟨(seq n : ℤ), by simpa using a_eq_seq n, ?_⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_not_dvd (by decide) cs_2 bs_2 (by decide) (by decide) (by decide) (by decide) n
  · exact cert_not_dvd (by decide) cs_5 bs_5 (by decide) (by decide) (by decide) (by decide) n
  · exact cert_not_dvd (by decide) cs_13 bs_13 (by decide) (by decide) (by decide) (by decide) n
  · exact cert_not_dvd (by decide) cs_29 bs_29 (by decide) (by decide) (by decide) (by decide) n
  · exact cert_not_dvd (by decide) cs_31 bs_31 (by decide) (by decide) (by decide) (by decide) n
  · exact cert_not_dvd (by decide) cs_37 bs_37 (by decide) (by decide) (by decide) (by decide) n
  · exact cert_not_dvd (by decide) cs_41 bs_41 (by decide) (by decide) (by decide) (by decide) n
  · exact cert_not_dvd (by decide) cs_43 bs_43 (by decide) (by decide) (by decide) (by decide) n
  · exact cert_not_dvd (by decide) cs_53 bs_53 (by decide) (by decide) (by decide) (by decide) n
  · exact cert_not_dvd (by decide) cs_71 bs_71 (by decide) (by decide) (by decide) (by decide) n
  · exact cert_not_dvd (by decide) cs_97 bs_97 (by decide) (by decide) (by decide) (by decide) n

end OMA.S_oeis_a213507.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a213507.main :=
  OMA.S_oeis_a213507.Proof.main_proof
