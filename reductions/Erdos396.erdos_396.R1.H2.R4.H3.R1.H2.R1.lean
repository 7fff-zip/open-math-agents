import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R1

/-!
Consider the K integers ending at n. Their product divided by K! is
n.choose K. A prime above 2K occurs in at most one term, and its valuation
in the central binomial coefficient stays constant from that term to n.
Thus a single binomial divisibility test covers all these primes. For the
smaller primes, align n+1 so that doubling each window member has enough
carries above its offset.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R1

/-- If m lies i below a multiple of a prime power, the positions from s
through s + v_p(i) - 1 supply the required carries when doubling m. -/
def H1 : Prop :=
  ∀ m i p s : ℕ, p.Prime → 0 < i → 2 * i ≤ p ^ s →
    p ^ (s + i.factorization p) ∣ m + i →
    m.factorization p ≤ m.centralBinom.factorization p

/-- Find one aligned row in which the short binomial coefficient divides
the central coefficient. Both sides now depend on the same endpoint. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧ (2 * K).factorial ^ 2 ∣ n + 1 ∧
    n.choose K ∣ n.centralBinom

theorem offset_carries : H1 := by
  intro m i p s hp hi hsize hd
  by_cases hm : m = 0
  · simp [hm]
  let v := i.factorization p
  have hs : 0 < s := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hsize
    omega
  have hupper : m.factorization p ≤ v := by
    by_contra! h
    have hpow := (hp.pow_dvd_iff_le_factorization hm).mpr
      (show v+1 ≤ m.factorization p by omega)
    have hadd := (pow_dvd_pow p (show v+1 ≤ s+v by omega)).trans hd
    have hoff := (Nat.dvd_add_iff_right hpow).mpr hadd
    have := (hp.pow_dvd_iff_le_factorization hi.ne').mp hoff
    change v+1 ≤ v at this
    omega
  apply hupper.trans
  let b := Nat.log p (m+m) + s + v + 1
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (show Nat.log p (m+m) < b by dsimp [b]; omega)]
  have hsub : Finset.Ico s (s+v) ⊆ (Finset.Ico 1 b).filter
      (fun u => p^u ≤ m % p^u + m % p^u) := by
    intro u hu
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hu
    have hq := hsize.trans (Nat.pow_le_pow_right hp.pos hlo)
    have hsum : p^u ∣ i+m := by
      rw [Nat.add_comm i m]
      exact (pow_dvd_pow p hhi.le).trans hd
    have hnot : ¬p^u ∣ i := fun h => by have := Nat.le_of_dvd hi h; omega
    have hr := Nat.le_mod_add_mod_of_dvd_add_of_not_dvd hsum hnot
    rw [Nat.mod_eq_of_lt (by omega : i < p^u)] at hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by dsimp [b]; omega⟩, by omega⟩
  simpa only [Nat.card_Ico, Nat.add_sub_cancel_left] using Finset.card_le_card hsub

-- The recurrence argument is from Erdos396.erdos_396.R4.H2.R3.
theorem transport_eq {p m : ℕ} (hp : p.Prime) (hm : p ∣ m) :
    ∀ i : ℕ, 2*i < p → m.centralBinom.factorization p = (m+i).centralBinom.factorization p := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have hn : ¬ p ∣ m+i+1 := by
      intro hd
      have h : p ∣ i+1 := (Nat.dvd_add_iff_right hm).mpr (by simpa [Nat.add_assoc] using hd)
      have := Nat.le_of_dvd (by omega : 0 < i+1) h
      omega
    have hodd : ¬ p ∣ 2*(m+i)+1 := by
      intro hd
      have hm' : p ∣ 2*m := dvd_mul_of_dvd_right hm _
      have h : p ∣ 2*i+1 := (Nat.dvd_add_iff_right hm').mpr
        (by simpa only [Nat.mul_add,Nat.add_assoc] using hd)
      have := Nat.le_of_dvd (by omega : 0 < 2*i+1) h
      omega
    have htwo : ¬ p ∣ 2 := by
      intro ht
      have := Nat.le_of_dvd (by decide : 0 < 2) ht
      omega
    have hh : ¬ p ∣ 2*(2*(m+i)+1) := fun hd => (hp.dvd_mul.mp hd).elim htwo hodd
    have hrec := congrArg (fun x : ℕ => x.factorization p) (Nat.succ_mul_centralBinom_succ (m+i))
    change ((m+i+1) * (m+i+1).centralBinom).factorization p =
      ((2*(2*(m+i)+1)) * (m+i).centralBinom).factorization p at hrec
    rw [Nat.factorization_mul (by omega : m+i+1 ≠ 0) (Nat.centralBinom_ne_zero _),
      Nat.factorization_mul (by omega : 2*(2*(m+i)+1) ≠ 0) (Nat.centralBinom_ne_zero _),
      Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hn,
      Nat.factorization_eq_zero_of_not_dvd hh, Nat.zero_add, Nat.zero_add] at hrec
    exact (ih (by omega)).trans hrec.symm

private theorem alignment_power {K i p : ℕ} (hp : p.Prime) (hpK : p ≤ 2 * K)
    (hi : 0 < i) (hiK : i ≤ K) :
    p ^ (Nat.log p (2 * K) + 1 + i.factorization p) ∣ (2 * K).factorial ^ 2 := by
  let F := (2 * K).factorial
  have ha : p ^ Nat.log p (2 * K) ∣ F := Nat.dvd_factorial (pow_pos hp.pos _)
    (Nat.pow_log_le_self _ (by omega))
  have hb : p * p ^ i.factorization p ∣ F := by
    by_cases hd : p ∣ i
    · have hleft : p ∣ 2*i := dvd_mul_of_dvd_right hd 2
      have hright : p ^ i.factorization p ∣ (2*i-1).factorial :=
        (Nat.ordProj_dvd i p).trans (Nat.dvd_factorial hi (by omega))
      have hprod := Nat.mul_dvd_mul hleft hright
      have heq : 2*i * (2*i-1).factorial = (2*i).factorial := by
        conv_rhs => rw [show 2*i = (2*i-1)+1 by omega, Nat.factorial_succ]
        rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*i)]
      rw [heq] at hprod
      exact hprod.trans (Nat.factorial_dvd_factorial (by omega))
    · simpa [F, Nat.factorization_eq_zero_of_not_dvd hd] using hp.dvd_factorial.mpr hpK
  rw [pow_add, pow_succ, Nat.mul_assoc, sq]
  exact Nat.mul_dvd_mul ha hb

private theorem term_le_choose {n K j p : ℕ} (hK : K ≤ n) (hj : j < K) (hp : K < p) :
    (n-j).factorization p ≤ (n.choose K).factorization p := by
  have ht : n-j ∣ n.descFactorial K := by
    rw [Nat.descFactorial_eq_prod_range]
    exact Finset.dvd_prod_of_mem (fun i => n-i) (Finset.mem_range.mpr hj)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at ht
  have hn := (Nat.choose_pos hK).ne'
  have h := Nat.factorization_le_factorization_of_dvd_right (a := p) ht (by omega)
    (mul_ne_zero (Nat.factorial_ne_zero K) hn)
  simpa only [Nat.factorization_mul (Nat.factorial_ne_zero K) hn, Finsupp.add_apply,
    Nat.factorization_factorial_eq_zero_of_lt hp, zero_add] using h

/-- The first e base-p digits of n are maximal, so every binomial
coefficient in the row with lower index less than p^e is a unit at p. -/
private theorem choose_unit {n p e : ℕ} (hp : p.Prime) (hd : p^e ∣ n+1) :
    ∀ k ≤ n, k < p^e → ¬p ∣ n.choose k := by
  intro k
  induction k with
  | zero => simp [hp.not_dvd_one]
  | succ k ih =>
    intro hk hlt hbad
    have hv : (k+1).factorization p < e := by
      by_contra! h
      have hd' := (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero k)).mpr h
      have := Nat.le_of_dvd (Nat.succ_pos k) hd'
      omega
    have he := (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)).mp hd
    change e ≤ (n+1).factorization p at he
    have hrow := Nat.factorization_le_factorization_choose_add (p := p)
      (show k+1 ≤ n+1 by omega) (Nat.succ_ne_zero k)
    have hdiv : p ∣ (n+1).choose (k+1) := by
      by_contra h
      rw [Nat.factorization_eq_zero_of_not_dvd h] at hrow
      omega
    rw [Nat.choose_succ_succ'] at hdiv
    exact ih (by omega) (by omega) ((Nat.dvd_add_iff_left hbad).mpr hdiv)

/-- A sufficiently long run contains a complete window at a multiple of
the required modulus. Its large-prime valuations occur in distinct terms. -/
theorem binomial_test_of_runs (hrun : OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1.H2) : H2 := by
  intro K
  let D := (2*K).factorial ^ 2
  have hD : 0 < D := pow_pos (Nat.factorial_pos _) _
  obtain ⟨a, ha⟩ := hrun (K+D)
  let M := D*((a+K)/D+1)
  have hlow : a+K < M := Nat.lt_mul_div_succ _ hD
  have hhigh : M ≤ a+K+D := by
    dsimp [M]
    rw [Nat.mul_add_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  let n := M-1
  have hn : n+1 = M := by dsimp [n]; omega
  have hspan : K ≤ n := by omega
  have halign : D ∣ n+1 := by rw [hn]; exact dvd_mul_right _ _
  refine ⟨n, hspan, halign, ?_⟩
  apply (Nat.factorization_prime_le_iff_dvd (Nat.choose_pos hspan).ne'
    (Nat.centralBinom_ne_zero _)).mp
  intro p hp
  by_cases hsmall : p ≤ 2*K
  · have hK : 0 < K := by have := hp.pos; omega
    let e := Nat.log p (2*K)+1
    have he : p^e ∣ n+1 := by
      have h := alignment_power (i := 1) hp hsmall (by decide) hK
      simpa [D, e] using h.trans halign
    have hlt := Nat.lt_pow_succ_log_self hp.one_lt (2*K)
    change 2*K < p^e at hlt
    have hu := choose_unit hp he K hspan (show K < p^e by omega)
    simp [Nat.factorization_eq_zero_of_not_dvd hu]
  · by_cases hd : p ∣ n.choose K
    · have hb : n-K+K = n := by omega
      have hprod : n.choose K ∣ (n-K+K).descFactorial K := by
        rw [hb, Nat.descFactorial_eq_factorial_mul_choose]
        exact dvd_mul_left _ _
      obtain ⟨j,hj,hjK,hpj⟩ :=
        OMA.R_Erdos396_erdos_396_R1_H2_R4.prime_hits_window _ _ _ hp (hd.trans hprod)
      have hcap := OMA.R_Erdos396_erdos_396_R1_H2_R4.window_factorization_le
        (n-K) p hp K (by omega) j hj hjK hpj
      have hbn := (Nat.factorization_le_iff_dvd (Nat.choose_pos hspan).ne'
        (show (n-K+K).descFactorial K ≠ 0 by
          rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)).mpr hprod p
      let m := n-K+j
      have hgood := ha (m-(a+1)) (by dsimp [m]; omega)
      rw [show a+1+(m-(a+1)) = m by dsimp [m]; omega] at hgood
      have hval := (Nat.factorization_le_iff_dvd (show m ≠ 0 by dsimp [m]; omega)
        (Nat.centralBinom_ne_zero _)).mpr hgood p
      have hmove := transport_eq hp (show p ∣ m from hpj) (K-j) (by omega)
      rw [show m+(K-j) = n by dsimp [m]; omega] at hmove
      exact hbn.trans (hcap.trans (hval.trans hmove.le))
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1.H2 := by
  intro hlocal hex K
  obtain ⟨n, hn, halign, hchoose⟩ := hex K
  refine ⟨n-K, ?_⟩
  intro t ht
  let j := K-1-t
  have hj : j < K := by dsimp [j]; omega
  have hterm : n-K+1+t = n-j := by dsimp [j]; omega
  rw [hterm]
  apply (Nat.factorization_prime_le_iff_dvd (by omega : n-j ≠ 0)
    (Nat.centralBinom_ne_zero _)).mp
  intro p hp
  by_cases hsmall : p ≤ 2*K
  · apply hlocal (n-j) (j+1) p (Nat.log p (2*K)+1) hp (by omega)
    · exact (show 2*(j+1) ≤ 2*K by omega).trans
        (Nat.lt_pow_succ_log_self hp.one_lt (2*K)).le
    · rw [show n-j+(j+1) = n+1 by omega]
      exact (alignment_power hp hsmall (by omega) (by omega)).trans halign
  · by_cases hd : p ∣ n-j
    · have hmove := transport_eq hp hd j (by omega)
      rw [Nat.sub_add_cancel (by omega : j ≤ n)] at hmove
      rw [hmove]
      exact (term_le_choose hn hj (by omega)).trans
        ((Nat.factorization_le_iff_dvd (Nat.choose_pos hn).ne'
          (Nat.centralBinom_ne_zero n)).mpr hchoose p)
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]

theorem runs_iff_binomial_test : OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1.H2 ↔ H2 :=
  ⟨binomial_test_of_runs, main offset_carries⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R1
