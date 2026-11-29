import OMAReductions.R_Erdos396_erdos_396_R3

-- Reduction Erdos396.erdos_396.R3.H2.R5 of step Erdos396.erdos_396.R3.H2

/-!
# Primorial Small-Prime Elimination, Window Square Sieve, and Multi-Shell Digit Sieve (`R3.H2.R5`)

Target `OMA.R_Erdos396_erdos_396_R3.H2` asks, for every `k : ℕ`, for `n > k` satisfying the Kummer
carry inequality `∑_{i ≤ k} padicValNat p (n - i) ≤ carries_p(n)` simultaneously at all primes `p`.

On the primorial-factorial progression `n = M * (t + 1) - 1` (`M = (k + 1)! * primorial B`,
`2 ≤ B`, `2 * k < B`), we prove unconditionally:
1. **Complete small-prime elimination (`p ≤ B`)**:
   `p ^ (v_p((k + 1)!) + 1) ∣ M ∣ n + 1` stabilizes `∑_{i ≤ k} v_p(n - i) = v_p((k + 1)!)` while
   setting the lowest `v_p((k + 1)!)` base-`p` remainders `n % p ^ j = p ^ j - 1`, generating at
   least `v_p((k + 1)!)` carries in `Ico 1 (2 * n + 1)` for *every* `t` with no auxiliary hypothesis.
2. **Quantitative large-prime square sieve (`square_sieve_window`)**:
   at most `(k + 1) * (T / B + Nat.sqrt (M * T) + 1)` indices `t < T` admit `p ^ 2 ∣ n - i` for any
   prime `p > B` and `i ≤ k`. Outside this exceptional set, every prime `p > B` dividing some
   `n - i` (`i ≤ k`) has `∑_{j ≤ k} v_p(n - j) = 1` at a unique shift `i`.
3. **High-digit carry injection (`H1`) and multi-shell dyadic elimination (`dyadic_shell_digit`)**:
   via `H1`, any cofactor digit `((n - i) / p ^ s) % p ≥ ⌈p / 2⌉` (`s ≥ 1`) supplies a Kummer carry
   in `Ico 1 (2 * n + 1)`, and every upper dyadic shell
   `p ^ (m + 1) * (p + 1) ≤ 2 * (n - i) < 2 * p ^ (m + 2)` (`m ≥ 0`, including all `n - i < p ^ 2`)
   supplies one automatically.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R5

open Finset Nat

/-- Every base-`p` digit position `r < 2 * n` with `p ≤ 2 * ((n / p ^ r) % p)` injects via `r ↦ r + 1`
into a Kummer carry in `Ico 1 (2 * n + 1)`. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime →
    (((Finset.range (2 * n)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card) ≤
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

/-- Sharpened core: find `B > 2 * k`, `T`, and a candidate set `G ⊆ range T` strictly larger than
the square-sieve loss `(k + 1) * (T / B + √(M * T) + 1)` on which primes `p > B` dividing `n - i`
satisfy `p * (p + 1) ≤ 2 * (n - i)` and admit a large cofactor digit outside upper dyadic shells. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ 2 * k < B ∧
    let M := (k + 1).factorial * primorial B
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p →
        let n := M * (t + 1) - 1
        ∀ i ≤ k, p ∣ n - i →
          p * (p + 1) ≤ 2 * (n - i) ∧
          (p ^ 2 ≤ n - i →
            (∀ m : ℕ, ¬ (p ^ (m + 1) * (p + 1) ≤ 2 * (n - i) ∧ n - i < p ^ (m + 2))) →
            ∃ s : ℕ, 1 ≤ s ∧ p ≤ 2 * (((n - i) / p ^ s) % p))

lemma congruence_count (M T q i : ℕ) (hq : q.Coprime M) :
    ((range T).filter (fun t => M * (t + 1) ≡ i [MOD q])).card ≤ T / q + 1 := by
  classical
  rw [← card_range (T / q + 1)]
  apply card_le_card_of_injOn (fun t => t / q)
  · intro t ht
    have ht' := mem_range.mp (mem_filter.mp ht).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro t ht u hu heq
    have he := ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm).cancel_left_of_coprime hq
    have hmod : t % q = u % q := Nat.ModEq.add_right_cancel' 1 he
    have ht' := Nat.mod_add_div t q
    have hu' := Nat.mod_add_div u q
    change t / q = u / q at heq
    rw [heq, hmod] at ht'
    omega

lemma telescoping_count (T B L : ℕ) (hB : 0 < B) :
    (∑ j ∈ range L, (T / (B + j + 1) ^ 2 + 1)) + T / (B + L) ≤ T / B + L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    let d := B + L + 1
    have hd : 0 < d := by dsimp [d]; omega
    have hc : T / d ^ 2 * d ≤ T / d := (Nat.le_div_iff_mul_le hd).2 (by
      rw [Nat.mul_assoc, ← sq]; exact Nat.div_mul_le_self _ _)
    have hp : 0 < B + L := by omega
    have ht : T / d ^ 2 + T / d ≤ T / (B + L) := (Nat.le_div_iff_mul_le hp).2 (by
      have hdiv := Nat.div_mul_le_self T d
      change T / d * d ≤ T at hdiv
      calc
        _ = T / d ^ 2 * (B + L) + T / d * (B + L) := Nat.add_mul _ _ _
        _ ≤ T / d + T / d * (B + L) := Nat.add_le_add_right
          ((Nat.mul_le_mul_left _ (by dsimp [d]; omega : B + L ≤ d)).trans hc) _
        _ = T / d * d := by change _ = T / d * (B + L + 1); ring
        _ ≤ T := hdiv)
    change (∑ j ∈ range L, (T / (B + j + 1) ^ 2 + 1)) + (T / d ^ 2 + 1) + T / d ≤ T / B + (L + 1)
    omega

lemma square_sieve_window {M T B k : ℕ} (hk : k < B) (hM : k + 1 < M)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) :
    ∃ bad : Finset ℕ, bad.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) ∧
      ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        p ^ 2 ∣ M * (t + 1) - 1 - i → t ∈ bad := by
  classical
  let L := Nat.sqrt (M * T) + 1
  let hit (i j : ℕ) : Finset ℕ :=
    if (B + j + 1).Prime then
      (range T).filter (fun t => M * (t + 1) ≡ i + 1 [MOD (B + j + 1) ^ 2])
    else ∅
  let bad := (range (k + 1)).biUnion (fun i => (range L).biUnion (hit i))
  refine ⟨bad, ?_, ?_⟩
  · have bound (i j : ℕ) : (hit i j).card ≤ T / (B + j + 1) ^ 2 + 1 := by
      dsimp [hit]; split
      · rename_i hp
        apply congruence_count
        apply Nat.Coprime.pow_left
        apply (Nat.Prime.coprime_iff_not_dvd hp).mpr
        intro hd
        have := hsm _ hp hd
        omega
      · simp
    have bnd (i : ℕ) : ((range L).biUnion (hit i)).card ≤ T / B + L := by
      apply card_biUnion_le.trans
      apply (sum_le_sum (fun j _ => bound i j)).trans
      exact (Nat.le_add_right _ _).trans (telescoping_count T B L (by omega))
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun i _ => bnd i)).trans (by simp [L, Nat.add_assoc])
  · intro t ht i hi p hp hpB hsq
    have hm : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
    have htM : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M ht
    have hterm : 0 < M * (t + 1) - 1 - i := by omega
    have hcut : p ≤ Nat.sqrt (M * T) :=
      Nat.le_sqrt'.mpr ((Nat.le_of_dvd hterm hsq).trans (by omega))
    let j := p - (B + 1)
    have hj : B + j + 1 = p := by dsimp [j]; omega
    have hjL : j < L := by dsimp [j, L]; omega
    apply mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), ?_⟩
    apply mem_biUnion.mpr ⟨j, mem_range.mpr hjL, ?_⟩
    dsimp [hit]; rw [hj, if_pos hp]
    apply mem_filter.mpr ⟨mem_range.mpr ht, ?_⟩
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (by omega)).mpr
    convert hsq using 1; omega

lemma small_prime_window_sum_eq {n k p : ℕ} (hp : p.Prime) (hkn : k < n)
    (hres : p ^ (((k + 1).factorial).factorization p + 1) ∣ n + 1) :
    (∑ i ∈ range (k + 1), padicValNat p (n - i)) = ((k + 1).factorial).factorization p := by
  have hfact_eq : ∀ x : ℕ, padicValNat p x = x.factorization p :=
    fun x => (Nat.factorization_def x hp).symm
  simp_rw [hfact_eq]
  rw [← Nat.factorization_prod_apply (fun i hi => by have := mem_range.mp hi; omega),
    ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_prod_range, Nat.factorial_eq_prod_range_add_one,
    Nat.factorization_prod_apply (fun i hi => by have := mem_range.mp hi; omega),
    Nat.factorization_prod_apply (fun i _ => by omega)]
  apply sum_congr rfl
  intro i hi
  have hik : i ≤ k := by have := mem_range.mp hi; omega
  have nonzero : n - i ≠ 0 := by omega
  let v := (i + 1).factorization p
  have demand : v ≤ ((k + 1).factorial).factorization p :=
    factorization_le_factorization_of_dvd_right (dvd_factorial (by omega) (by omega))
      (by omega) (factorial_ne_zero _)
  have stable : p ^ (v + 1) ∣ n + 1 := (pow_dvd_pow _ (by omega)).trans hres
  have rightLow : p ^ v ∣ i + 1 :=
    (hp.pow_dvd_iff_le_factorization (by omega : i + 1 ≠ 0)).2 le_rfl
  have rightNot : ¬ p ^ (v + 1) ∣ i + 1 := by
    rw [hp.pow_dvd_iff_le_factorization (by omega : i + 1 ≠ 0)]
    change ¬ v + 1 ≤ v
    omega
  have split : (n - i) + (i + 1) = n + 1 := by omega
  have leftLow : p ^ v ∣ n - i := by
    have sumDvd := (pow_dvd_pow p (show v ≤ v + 1 by omega)).trans stable
    rw [← split] at sumDvd
    exact (Nat.dvd_add_iff_left rightLow).2 sumDvd
  have leftNot : ¬ p ^ (v + 1) ∣ n - i := by
    intro h
    apply rightNot
    rw [← split] at stable
    exact (Nat.dvd_add_iff_right h).2 stable
  have low := (hp.pow_dvd_iff_le_factorization nonzero).1 leftLow
  have upper : ¬ v + 1 ≤ (n - i).factorization p :=
    fun h => leftNot ((hp.pow_dvd_iff_le_factorization nonzero).2 h)
  exact Nat.le_antisymm (by omega : (n - i).factorization p ≤ v) low

lemma prefix_carries_of_pow_dvd {p n F : ℕ} (hp : p.Prime) (hn1 : 1 ≤ n)
    (hdvd : p ^ F ∣ n + 1) :
    F ≤ ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  have hF_le : F ≤ 2 * n := by
    have hlt2 : F < 2 ^ F := Nat.lt_two_pow_self
    have h2p : 2 ^ F ≤ p ^ F := Nat.pow_le_pow_left hp.two_le F
    have hp_le : p ^ F ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hsub : Ico 1 (F + 1) ⊆ (Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j) := by
    intro j hj
    obtain ⟨hj1, hjF⟩ := mem_Ico.mp hj
    have hjd : p ^ j ∣ n + 1 := (pow_dvd_pow p (by omega : j ≤ F)).trans hdvd
    obtain ⟨m, hm_eq⟩ := hjd
    have hm_pos : 1 ≤ m := by
      by_contra! hm0
      have hm_z : m = 0 := by omega
      rw [hm_z, mul_zero] at hm_eq
      omega
    have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
    have hpj_ge2 : 2 ≤ p ^ j := by
      calc
        2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
    have hn_decomp : n = (p ^ j - 1) + p ^ j * (m - 1) := by
      have hmul : p ^ j * m = p ^ j + p ^ j * (m - 1) := by
        conv_lhs => rw [show m = 1 + (m - 1) by omega]
        ring
      omega
    have hmod : n % p ^ j = p ^ j - 1 := by
      conv_lhs => rw [hn_decomp]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hj1, by omega⟩, ?_⟩
    rw [hmod]
    omega
  calc
    F = (Ico 1 (F + 1)).card := by simp
    _ ≤ ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card :=
      Finset.card_le_card hsub

lemma shift_div_pow_eq {n i p s : ℕ} (hp : 0 < p) (hi_lt : i < p) (hp_ni : p ∣ n - i)
    (hin : i ≤ n) (hs1 : 1 ≤ s) :
    n / p ^ s = (n - i) / p ^ s := by
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
  have hmul : (n - i) / p * p = n - i := Nat.div_mul_cancel hp_ni
  have hn_eq : n = i + ((n - i) / p) * p := by omega
  have hdiv1 : n / p = (n - i) / p := by
    conv_lhs => rw [hn_eq]
    rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hi_lt, zero_add]
  rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv1, Nat.div_div_eq_div_mul, ← pow_succ']

lemma dyadic_shell_large_digit {a p m : ℕ} (hp : 0 < p)
    (hlow : p ^ (m + 1) * (p + 1) ≤ 2 * a) (hhigh : a < p ^ (m + 2)) :
    p ≤ 2 * ((a / p ^ (m + 1)) % p) := by
  let ps := p ^ (m + 1)
  have hps_pos : 0 < ps := pow_pos hp (m + 1)
  let q := a / ps
  let rem := a % ps
  have hrem_lt : rem < ps := Nat.mod_lt a hps_pos
  have ha_eq : ps * q + rem = a := Nat.div_add_mod a ps
  have hqp : q < p := by
    by_contra! hge
    have hpow : p ^ (m + 2) = ps * p := by dsimp [ps]; exact pow_succ p (m + 1)
    have hle1 : ps * p ≤ ps * q := Nat.mul_le_mul_left ps hge
    have hle2 : ps * q ≤ a := by omega
    omega
  have hlt_mul : ps * (p + 1) < ps * (2 * q + 2) := by
    change p ^ (m + 1) * (p + 1) ≤ 2 * a at hlow
    change ps * (p + 1) ≤ 2 * a at hlow
    nlinarith
  have hlt_lin : p + 1 < 2 * q + 2 := Nat.lt_of_mul_lt_mul_left hlt_mul
  have hmod_eq : q % p = q := Nat.mod_eq_of_lt hqp
  change p ≤ 2 * (q % p)
  rw [hmod_eq]
  omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, h2k, hB_rest⟩ := h2 k
  let M := (k + 1).factorial * primorial B
  obtain ⟨T, G, hGT, hGcard, hgood⟩ := hB_rest
  have hprim2 : 2 ≤ primorial B := by simpa using primorial_mono hB2
  have hM_gt : k + 1 < M := by
    have h := Nat.mul_le_mul (Nat.self_le_factorial (k + 1)) hprim2
    dsimp [M]; omega
  have hSmooth : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B := by
    intro p hp dvd
    rcases hp.dvd_mul.mp dvd with inFact | inPrim
    · exact (hp.dvd_factorial.mp inFact).trans (by omega)
    · have mem : p ∈ (primorial B).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, inPrim, primorial_ne_zero B⟩
      rw [primeFactors_primorial] at mem
      exact (mem_primesLE.mp mem).1
  obtain ⟨bad, hbad_card, hbad_mem⟩ := square_sieve_window (M := M) (T := T) (B := B) (k := k)
    (by omega) hM_gt hSmooth
  have hnot_sub : ¬ G ⊆ bad := fun hsub =>
    absurd (Finset.card_le_card hsub) (not_le.mpr (lt_of_le_of_lt hbad_card hGcard))
  obtain ⟨t, htG, ht_not_bad⟩ := Finset.not_subset.mp hnot_sub
  have htT : t < T := mem_range.mp (hGT htG)
  let n := M * (t + 1) - 1
  have hMt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
  have hkn : k < n := by dsimp [n]; omega
  have hn1 : 1 ≤ n := by omega
  have hn_succ : n + 1 = M * (t + 1) := by dsimp [n]; omega
  refine ⟨n, hkn, fun p hp => ?_⟩
  by_cases hpB : p ≤ B
  · -- Small primes p ≤ B: settled unconditionally by primorial-factorial stabilization
    let F := ((k + 1).factorial).factorization p
    have powFact : p ^ F ∣ (k + 1).factorial :=
      (hp.pow_dvd_iff_le_factorization (factorial_ne_zero _)).2 le_rfl
    have pPrim : p ∣ primorial B := by
      unfold primorial
      exact dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩)
    have hres : p ^ (F + 1) ∣ n + 1 := by
      rw [pow_succ, hn_succ]
      exact (Nat.mul_dvd_mul powFact pPrim).trans (dvd_mul_right M (t + 1))
    have hsum_eq := small_prime_window_sum_eq hp hkn hres
    have hF_dvd : p ^ F ∣ n + 1 := (pow_dvd_pow p (Nat.le_succ F)).trans hres
    rw [hsum_eq]
    exact prefix_carries_of_pow_dvd hp hn1 hF_dvd
  · -- Large primes p > B: at most one shift i ≤ k, square-free by t ∉ bad
    have hBp : B < p := by omega
    by_cases hex : ∃ i ∈ range (k + 1), p ∣ n - i
    · obtain ⟨i, hi_mem, hp_ni⟩ := hex
      have hik : i ≤ k := by have := mem_range.mp hi_mem; omega
      have hnot_sq : ¬ p ^ 2 ∣ n - i := fun hsq =>
        ht_not_bad (hbad_mem t htT i hik p hp hBp hsq)
      have hv_eq1 : padicValNat p (n - i) = 1 := by
        have hfact_eq := (Nat.factorization_def (n - i) hp).symm
        have hge1 : 1 ≤ (n - i).factorization p :=
          hp.factorization_pos_of_dvd (by omega : n - i ≠ 0) hp_ni
        have hnot2 : ¬ 2 ≤ (n - i).factorization p := fun h2 =>
          hnot_sq ((hp.pow_dvd_iff_le_factorization (by omega : n - i ≠ 0)).2 h2)
        rw [hfact_eq]; omega
      have hzero_other : ∀ j ∈ range (k + 1), j ≠ i → padicValNat p (n - j) = 0 := by
        intro j hj_mem hne
        have hjk : j ≤ k := by have := mem_range.mp hj_mem; omega
        have hnd : ¬ p ∣ n - j := by
          intro hp_nj
          rcases lt_or_gt_of_ne hne with hji | hij
          · have hsub : (n - j) - (n - i) = i - j := by omega
            have hd : p ∣ i - j := hsub ▸ Nat.dvd_sub hp_nj hp_ni
            have := Nat.le_of_dvd (by omega) hd; omega
          · have hsub : (n - i) - (n - j) = j - i := by omega
            have hd : p ∣ j - i := hsub ▸ Nat.dvd_sub hp_ni hp_nj
            have := Nat.le_of_dvd (by omega) hd; omega
        rw [← Nat.factorization_def (n - j) hp]
        exact Nat.factorization_eq_zero_of_not_dvd hnd
      rw [Finset.sum_eq_single i hzero_other (fun h => (h hi_mem).elim), hv_eq1]
      -- Now reduce 1 ≤ carries to a single high base-p digit via H1
      have hin : i ≤ n := by omega
      have hi_lt_p : i < p := by omega
      obtain ⟨hband, hdeep⟩ := hgood t htG p hp hBp i hik hp_ni
      suffices hdig_ex : ∃ s : ℕ, 1 ≤ s ∧ p ≤ 2 * (((n - i) / p ^ s) % p) by
        obtain ⟨s, hs1, hs_dig⟩ := hdig_ex
        have hq_pos : 1 ≤ (n - i) / p ^ s := by
          refine Nat.pos_of_ne_zero fun hq_z => ?_
          rw [hq_z, Nat.zero_mod, mul_zero] at hs_dig
          exact absurd hs_dig (not_le.mpr hp.pos)
        have hps_le : p ^ s ≤ n - i := calc
          p ^ s = p ^ s * 1 := (Nat.mul_one _).symm
          _ ≤ p ^ s * ((n - i) / p ^ s) := Nat.mul_le_mul_left (p ^ s) hq_pos
          _ ≤ n - i := Nat.mul_div_le (n - i) (p ^ s)
        have hs_lt_2n : s < 2 * n := by
          have hlt2 : s < 2 ^ s := Nat.lt_two_pow_self
          have h2p : 2 ^ s ≤ p ^ s := Nat.pow_le_pow_left hp.two_le s
          omega
        have hs_mem : s ∈ (range (2 * n)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p)) := by
          refine mem_filter.mpr ⟨mem_range.mpr hs_lt_2n, ?_⟩
          rw [shift_div_pow_eq hp.pos hi_lt_p hp_ni hin hs1]
          exact hs_dig
        exact (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨s, hs_mem⟩)).trans (h1 p n hp)
      by_cases hp2 : p ^ 2 ≤ n - i
      · by_cases hshell : ∃ m : ℕ, p ^ (m + 1) * (p + 1) ≤ 2 * (n - i) ∧ n - i < p ^ (m + 2)
        · obtain ⟨m, hm_low, hm_high⟩ := hshell
          exact ⟨m + 1, by omega, dyadic_shell_large_digit hp.pos hm_low hm_high⟩
        · push Not at hshell
          have hshell' : ∀ m : ℕ, ¬ (p ^ (m + 1) * (p + 1) ≤ 2 * (n - i) ∧ n - i < p ^ (m + 2)) := by
            intro m ⟨h1m, h2m⟩
            exact absurd h2m (not_lt.mpr (hshell m h1m))
          exact hdeep hp2 hshell'
      · push Not at hp2
        have hm0_low : p ^ (0 + 1) * (p + 1) ≤ 2 * (n - i) := by simpa using hband
        have hm0_high : n - i < p ^ (0 + 2) := by simpa using hp2
        exact ⟨1, le_rfl, by simpa using dyadic_shell_large_digit hp.pos hm0_low hm0_high⟩
    · push Not at hex
      have hzero_all : ∀ i ∈ range (k + 1), padicValNat p (n - i) = 0 := by
        intro i hi
        rw [← Nat.factorization_def (n - i) hp]
        exact Nat.factorization_eq_zero_of_not_dvd (hex i hi)
      rw [Finset.sum_eq_zero hzero_all]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R5
