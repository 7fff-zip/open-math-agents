import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1_H4_R1

-- Credit: @ptc-prover-bot
/-!
Erdos1052 R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1.H2.R1.H4.R1, step H1: for a >= 128 and a finite set P of primes
above 3 outside {23, 137, 547} with (2^a+1) * 256 * prod (p+1) = 2^(a+1) * 243 * prod p, |P| >= 11.

Proof idea.
* 23, 137, 547 lie outside P and divide neither 2^(a+1) nor 243, so they divide no p+1 (else they would
  divide prod p). Every p in P passes the cheap filter coarse.
* prod (p+1)/p lies in [U 2^128/(2^128+1), U), U = 243/128, and at a full set 2^a = 256 N / (486 D - 256 N).
  The branch and bound chk (sound by induction on fuel, run by decide +kernel, about 19000 nodes) rules out
  every P with at most ten elements.
-/

namespace E15Core37b

/-- Primes of the forced block for the core 3^13 (each is already used once). -/
def FP : List ℕ := [23, 137, 547]

/-- Small primes used to discard composite candidates. -/
def SM : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

/-- A cheap necessary condition for a residual prime. -/
def coarse (q : ℕ) : Bool :=
  decide (5 ≤ q) && (q % 2 == 1) && (q % 3 != 0) &&
    FP.all (fun r => (q != r) && ((q + 1) % r != 0)) &&
    SM.all (fun r => (q % r != 0) || (q == r))

theorem coarse_five {q : ℕ} (h : coarse q = true) : 5 ≤ q := by
  simp only [coarse, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

/-- Lower end of the window: 243 * 2^128 / (128 * (2^128 + 1)). -/
def Ln : ℕ := 243 * 2^128
def Ld : ℕ := 128 * (2^128 + 1)

/-- At a leaf: no a >= 128 solves 2^a * (486*D - 256*N) = 256*N. -/
def leafOk (N D : ℕ) : Bool :=
  !(decide (0 < 486 * D - 256 * N) && (256 * N % (486 * D - 256 * N) == 0) &&
    (256 * N / (486 * D - 256 * N) == 2 ^ (Nat.log 2 (256 * N / (486 * D - 256 * N)))) &&
    decide (128 ≤ Nat.log 2 (256 * N / (486 * D - 256 * N))))

/-- Branch and bound over the smallest remaining element m. -/
def chk : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, m, k, N, D =>
    if 243 * D ≤ 128 * N then true else
    match k with
    | 0 => if Ln * D ≤ Ld * N then leafOk N D else true
    | k + 1 =>
      let m' := if k = 0 then max m (128 * N / (243 * D - 128 * N) + 1) else m
      if N * (m' + 1) ^ (k + 1) * Ld < Ln * D * m' ^ (k + 1) then true
      else (if coarse m' then chk fuel (m' + 1) k (N * (m' + 1)) (D * m') else true) &&
        chk fuel (m' + 1) (k + 1) N D

/-- The exact balance for the stripped residual. -/
def Bal (a N D : ℕ) : Prop := 128 ≤ a ∧ (2^a + 1) * 256 * N = 2^(a+1) * 243 * D

theorem bal_upper {a N D : ℕ} (h : Bal a N D) (hN : 0 < N) : 128 * N < 243 * D := by
  obtain ⟨_, E⟩ := h
  by_contra hc
  have hc' : 486 * D ≤ 256 * N := by omega
  have h1 : 2^a * (486 * D) ≤ 2^a * (256 * N) := Nat.mul_le_mul_left _ hc'
  have h2 : (2^a + 1) * 256 * N = 2^a * (256 * N) + 256 * N := by ring
  have h3 : 2^(a+1) * 243 * D = 2^a * (486 * D) := by rw [pow_succ]; ring
  omega

theorem bal_lower {a N D : ℕ} (h : Bal a N D) : Ln * D ≤ Ld * N := by
  obtain ⟨ha, E⟩ := h
  have hY : 2^128 ≤ 2^a := Nat.pow_le_pow_right (by norm_num) ha
  have hx : 0 < 2^a := by positivity
  rw [pow_succ] at E
  -- 243 * 2^a * D = 128 * (2^a + 1) * N
  have E2 : 243 * 2^a * D = 128 * (2^a + 1) * N := by nlinarith
  unfold Ln Ld
  have key : (243 * 2^128 * D) * 2^a ≤ (128 * (2^128 + 1) * N) * 2^a := by
    calc (243 * 2^128 * D) * 2^a = 2^128 * (243 * 2^a * D) := by ring
      _ = 2^128 * (128 * (2^a + 1) * N) := by rw [E2]
      _ = 128 * N * (2^128 * 2^a + 2^128) := by ring
      _ ≤ 128 * N * (2^128 * 2^a + 2^a) := by
          apply Nat.mul_le_mul_left; omega
      _ = (128 * (2^128 + 1) * N) * 2^a := by ring
  exact Nat.le_of_mul_le_mul_right key hx

theorem leaf_false {a N D : ℕ} (h : Bal a N D) (hN : 0 < N) : leafOk N D = false := by
  obtain ⟨ha, E⟩ := h
  rw [pow_succ] at E
  have h1 : 2^a * (486 * D) = 2^a * (256 * N) + 256 * N := by nlinarith
  have key : 2^a * (486 * D - 256 * N) = 256 * N := by
    rw [Nat.mul_sub, h1, Nat.add_sub_cancel_left]
  have hd : 0 < 486 * D - 256 * N := by
    rcases Nat.eq_zero_or_pos (486 * D - 256 * N) with h0 | h0
    · rw [h0, mul_zero] at key; omega
    · exact h0
  have hmod : 256 * N % (486 * D - 256 * N) = 0 :=
    Nat.mod_eq_zero_of_dvd (Dvd.intro_left _ key)
  have hdiv : 256 * N / (486 * D - 256 * N) = 2^a :=
    Nat.div_eq_of_eq_mul_left hd key.symm
  have hlog : Nat.log 2 (2^a) = a := Nat.log_pow (by norm_num) a
  simp only [leafOk, hdiv, hlog, hmod, hd, ha, decide_true, beq_self_eq_true, Bool.and_self,
    Bool.not_true]

theorem prod_succ_ge (P : Finset ℕ) : ∏ q ∈ P, q ≤ ∏ q ∈ P, (q + 1) :=
  Finset.prod_le_prod' (fun q _ => Nat.le_succ q)

theorem prod_crude (P : Finset ℕ) (m : ℕ) (hm : ∀ q ∈ P, m ≤ q) :
    (∏ q ∈ P, (q + 1)) * m ^ P.card ≤ (m + 1) ^ P.card * ∏ q ∈ P, q := by
  have h : ∏ q ∈ P, ((q + 1) * m) ≤ ∏ q ∈ P, ((m + 1) * q) := by
    apply Finset.prod_le_prod'
    intro q hq
    have := hm q hq
    nlinarith
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const] at h
  exact h

theorem chk_sound : ∀ fuel m k N D, chk fuel m k N D = true → 0 < N →
    ∀ P : Finset ℕ, P.card = k → (∀ q ∈ P, coarse q = true ∧ m ≤ q) →
    ∀ a, Bal a (N * ∏ q ∈ P, (q + 1)) (D * ∏ q ∈ P, q) → False := by
  intro fuel
  induction fuel with
  | zero => intro m k N D h; simp [chk] at h
  | succ fuel ih =>
    intro m k N D h hN P hk hP a hb
    have hPpos : 0 < ∏ q ∈ P, q :=
      Finset.prod_pos (fun q hq => by have := coarse_five (hP q hq).1; omega)
    have hNP : 0 < N * ∏ q ∈ P, (q + 1) :=
      Nat.mul_pos hN (Finset.prod_pos (fun q _ => Nat.succ_pos q))
    have hup := bal_upper hb hNP
    have hlo := bal_lower hb
    have hge := prod_succ_ge P
    by_cases hU : 243 * D ≤ 128 * N
    · -- the product is already too large
      have : 243 * (D * ∏ q ∈ P, q) ≤ 128 * (N * ∏ q ∈ P, (q + 1)) := by
        calc 243 * (D * ∏ q ∈ P, q) = (243 * D) * ∏ q ∈ P, q := by ring
          _ ≤ (128 * N) * ∏ q ∈ P, q := Nat.mul_le_mul_right _ hU
          _ ≤ (128 * N) * ∏ q ∈ P, (q + 1) := Nat.mul_le_mul_left _ hge
          _ = 128 * (N * ∏ q ∈ P, (q + 1)) := by ring
      omega
    simp only [chk, hU, if_false] at h
    rcases k with _ | k
    · -- leaf
      rw [Finset.card_eq_zero] at hk
      subst hk
      simp only [Finset.prod_empty, mul_one] at hb hlo
      simp only [hlo, if_true] at h
      have hN' : 0 < N := hN
      rw [leaf_false hb hN'] at h
      exact Bool.false_ne_true h
    · -- the jump for a single remaining element
      set m' := (if k = 0 then max m (128 * N / (243 * D - 128 * N) + 1) else m) with hm'
      have hPm' : ∀ q ∈ P, m' ≤ q := by
        intro q hq
        by_cases hk0 : k = 0
        · subst hk0
          obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hk
          have hxq : q = x := Finset.mem_singleton.mp hq
          subst hxq
          simp only [Finset.prod_singleton] at hup
          simp only [hm', if_pos rfl]
          refine max_le (hP q hq).2 ?_
          have hlt : 128 * N < q * (243 * D - 128 * N) := by
            have h1 : 128 * N * q + 128 * N < 243 * D * q := by
              have e : 128 * (N * (q + 1)) = 128 * N * q + 128 * N := by ring
              have e' : 243 * (D * q) = 243 * D * q := by ring
              omega
            rw [Nat.mul_sub]
            have e1 : q * (243 * D) = 243 * D * q := by ring
            have e2 : q * (128 * N) = 128 * N * q := by ring
            omega
          have := (Nat.div_lt_iff_lt_mul (by omega : 0 < 243 * D - 128 * N)).mpr hlt
          omega
        · simp only [hm', hk0, if_false]
          exact (hP q hq).2
      by_cases hC : N * (m' + 1) ^ (k + 1) * Ld < Ln * D * m' ^ (k + 1)
      · have hcr := prod_crude P m' hPm'
        rw [hk] at hcr
        have h1 : Ln * (D * ∏ q ∈ P, q) * m' ^ (k + 1) ≤
            Ld * (N * ∏ q ∈ P, (q + 1)) * m' ^ (k + 1) := Nat.mul_le_mul_right _ hlo
        have h2 : Ld * (N * ∏ q ∈ P, (q + 1)) * m' ^ (k + 1) ≤
            Ld * N * ((m' + 1) ^ (k + 1) * ∏ q ∈ P, q) := by
          calc Ld * (N * ∏ q ∈ P, (q + 1)) * m' ^ (k + 1)
              = Ld * N * ((∏ q ∈ P, (q + 1)) * m' ^ (k + 1)) := by ring
            _ ≤ Ld * N * ((m' + 1) ^ (k + 1) * ∏ q ∈ P, q) := Nat.mul_le_mul_left _ hcr
        have h3 : (N * (m' + 1) ^ (k + 1) * Ld) * ∏ q ∈ P, q <
            (Ln * D * m' ^ (k + 1)) * ∏ q ∈ P, q := Nat.mul_lt_mul_of_pos_right hC hPpos
        have e1 : Ln * (D * ∏ q ∈ P, q) * m' ^ (k + 1) = (Ln * D * m' ^ (k + 1)) * ∏ q ∈ P, q := by ring
        have e2 : Ld * N * ((m' + 1) ^ (k + 1) * ∏ q ∈ P, q) =
            (N * (m' + 1) ^ (k + 1) * Ld) * ∏ q ∈ P, q := by ring
        omega
      simp only [← hm', hC, if_false, Bool.and_eq_true] at h
      obtain ⟨hA, hB⟩ := h
      by_cases hmem : m' ∈ P
      · have hc : coarse m' = true := (hP m' hmem).1
        simp only [hc, if_true] at hA
        refine ih (m' + 1) k (N * (m' + 1)) (D * m') hA (by positivity) (P.erase m')
          (by rw [Finset.card_erase_of_mem hmem, hk]; rfl) ?_ a ?_
        · intro q hq
          obtain ⟨hne, hqP⟩ := Finset.mem_erase.mp hq
          exact ⟨(hP q hqP).1, by have := hPm' q hqP; omega⟩
        · have e1 := Finset.mul_prod_erase P (fun q => q + 1) hmem
          have e2 := Finset.mul_prod_erase P (fun q => q) hmem
          have r1 : N * (m' + 1) * ∏ q ∈ P.erase m', (q + 1) = N * ∏ q ∈ P, (q + 1) := by
            rw [← e1]; ring
          have r2 : D * m' * ∏ q ∈ P.erase m', q = D * ∏ q ∈ P, q := by
            rw [← e2]; ring
          rw [r1, r2]; exact hb
      · exact ih (m' + 1) (k + 1) N D hB hN P hk
          (fun q hq => ⟨(hP q hq).1, by
            have := hPm' q hq
            have : q ≠ m' := fun e => hmem (e ▸ hq)
            omega⟩) a hb

theorem chk_all : ∀ k ≤ 10, chk 40000 1 k 1 1 = true := by
  decide +kernel

end E15Core37b
namespace E15Core37b

theorem coarse_of {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3)
    (hF : ∀ r ∈ FP, q ≠ r ∧ ¬ r ∣ q + 1) : coarse q = true := by
  have hsm : ∀ r ∈ SM, ((q % r != 0) || (q == r)) = true := by
    intro r hr
    have hr1 : r ≠ 1 := by
      simp only [SM, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    by_cases h : q % r = 0
    · have := (hq.eq_one_or_self_of_dvd r (Nat.dvd_of_mod_eq_zero h)).resolve_left hr1
      simp [this]
    · simp [h]
  have hfp : ∀ r ∈ FP, ((q != r) && ((q + 1) % r != 0)) = true := by
    intro r hr
    obtain ⟨hne, hnd⟩ := hF r hr
    have : (q + 1) % r ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    simp [hne, this]
  have h5 : 5 ≤ q := by
    have := hq.two_le
    by_contra hc
    interval_cases q
    · exact h2 rfl
    · exact h3 rfl
    · norm_num at hq
  have hodd : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · have := (hq.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)
      exact absurd this.symm h2
    · exact h
  have h3' : q % 3 ≠ 0 := by
    intro h
    have := (hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)
    exact h3 this.symm
  simp only [coarse, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨h5, ?_⟩, ?_⟩, fun r hr => (Bool.and_eq_true _ _).mp (hfp r hr)⟩, hsm⟩
  · simp [hodd]
  · simp [h3']

end E15Core37b

open E15Core37b in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1_H4_R1.H1 := by
  intro a P ha hp hnat hPc
  have hPp : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 := by
    intro q hq
    obtain ⟨h1, h2, _⟩ := hp q hq
    exact ⟨h1, by omega, by omega⟩
  have hnot : ∀ r ∈ FP, ∀ q ∈ P, q ≠ r ∧ ¬ r ∣ q + 1 := by
    intro r hr q hq
    have hrF : r ∈ ({23, 137, 547} : Finset ℕ) := by
      simp only [FP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h <;> subst h <;> decide
    have hrP : r ∉ P := fun h => (hp r h).2.2 hrF
    have hrpr : r.Prime := by
      simp only [FP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h <;> subst h <;> norm_num
    have hr2 : r ≠ 2 := by
      simp only [FP, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have hrc : ¬ r ∣ 243 := by
      simp only [FP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h <;> subst h <;> decide
    refine ⟨fun h => hrP (h ▸ hq), fun hd => ?_⟩
    have hd1 : r ∣ (2^a+1)*256*(∏ q ∈ P,(q+1)) :=
      Dvd.dvd.mul_left (hd.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x + 1) hq)) _
    rw [hnat] at hd1
    rcases (Nat.prime_iff.mp hrpr).dvd_or_dvd hd1 with h | h
    · rcases (Nat.prime_iff.mp hrpr).dvd_or_dvd h with h | h
      · exact hr2 ((Nat.prime_dvd_prime_iff_eq hrpr Nat.prime_two).mp (hrpr.dvd_of_dvd_pow h))
      · exact hrc h
    · obtain ⟨p, hpP, hdp⟩ := ((Nat.prime_iff.mp hrpr).dvd_finsetProd_iff _).mp h
      have := (Nat.prime_dvd_prime_iff_eq hrpr (hPp p hpP).1).mp hdp
      exact hrP (this ▸ hpP)
  have hco : ∀ q ∈ P, coarse q = true ∧ 1 ≤ q := by
    intro q hq
    obtain ⟨hq1, hq2, hq3⟩ := hPp q hq
    exact ⟨coarse_of hq1 hq2 hq3 (fun r hr => hnot r hr q hq), hq1.one_lt.le⟩
  have hbal : Bal a (1 * ∏ q ∈ P, (q + 1)) (1 * ∏ q ∈ P, q) := by
    refine ⟨ha, ?_⟩
    rw [one_mul, one_mul]
    exact hnat
  exact chk_sound 40000 1 P.card 1 1 (chk_all P.card hPc) one_pos P rfl hco a hbal

