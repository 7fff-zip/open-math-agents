import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H3
-- Credit: @proxical

/-!
Each odd prime divisor of the shift of a simple prime below the least repeated
prime is itself simple. The known suppliers exclude several small primes from
these shifts. A shift can then have at most one large odd divisor, in which
case that divisor is its entire odd part. Descending along these divisors
gives a finite list, and trial division reduces it to five candidate pairs.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1

set_option maxHeartbeats 1600000 in
private lemma shift_sources {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (mem : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (least : ∀ p ∈ S, q ≤ p)
    (d5 : 5 ∣ n) (d19 : 19 ∣ n) (d223 : 223 ∣ n) (d607 : 607 ∣ n)
    (d3967 : 3967 ∣ n) (d16381 : 16381 ∣ n)
    (small : ∀ p : ℕ, p.Prime → p ∣ n → ¬p^2 ∣ n → p < 68378 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607 ∨
        p = 3967 ∨ p = 8191 ∨ p = 16381)
    {r : ℕ} (hr : r.Prime) (rlo : 68378 ≤ r) (rq : r < q)
    (rd : r ∣ n) (rs : ¬r^2 ∣ n) :
    (∀ z, z.Prime → z ≠ 2 → z ∣ r+1 → ¬z^2 ∣ r+1) ∧
    (∀ z, z.Prime → z ≠ 2 → z ∣ r+1 →
      z ∈ ({223,607,3967,16381} : Finset ℕ) ∨
        (68378 ≤ z ∧ z < r ∧ z%3=1 ∧ z ∣ n ∧ ¬z^2 ∣ n)) := by
  have nz := hn.2.ne'
  let f (p : ℕ) := 1+p^n.factorization p
  have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  change ∏ p ∈ n.primeFactors, f p = 2*n at bal
  have fr : f r = 1+r := simple_shift hr nz rd rs
  have rdiv : r+1 ∣ 2*n := by
    rw [←bal, Nat.add_comm r, ←fr]
    exact Finset.dvd_prod_of_mem f (Nat.mem_primeFactors.mpr ⟨hr,rd,nz⟩)
  have simple {z : ℕ} (hz : z.Prime) (hz2 : z ≠ 2) (h : z < q) : ¬z^2 ∣ n :=
    fun d => (not_le_of_gt h) (least z ((mem z).mpr ⟨hz,hz2,d⟩))
  have small_lt_r {a : ℕ} (h : a < 68378) : a < r := h.trans_le rlo
  have small_lt_q {a : ℕ} (h : a < 68378) : a < q := (small_lt_r h).trans rq
  have ev : 2 ∣ r+1 := by
    have h := hr.eq_two_or_odd.resolve_left (small_lt_r (by decide : 2 < 68378)).ne'
    exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h])
  have child {z : ℕ} (hz : z.Prime) (hz2 : z ≠ 2) (hd : z ∣ r+1) : z < r := by
    have h := Nat.le_of_dvd (Nat.succ_pos r)
      (((Nat.coprime_primes Nat.prime_two hz).mpr hz2.symm).mul_dvd_of_dvd_of_dvd ev hd)
    have hzlo := hz.two_le
    clear * - h hzlo
    omega
  have clash {z w : ℕ} (hz : z.Prime) (hz2 : z ≠ 2) (zq : z < q)
      (hw : w.Prime) (hw2 : w ≠ 2) (wr : w < r) (wd : w ∣ n)
      (zw : z ∣ w+1) : ¬z ∣ r+1 := by
    intro h
    have fw : f w = 1+w := simple_shift hw nz wd (simple hw hw2 (wr.trans rq))
    have hd := (mul_dvd_mul (show z ∣ f r by rwa [fr, Nat.add_comm])
      (show z ∣ f w by rwa [fw, Nat.add_comm])).trans (component_pair hn hr hw rd wd wr.ne')
    exact simple hz hz2 zq (((Nat.coprime_primes hz Nat.prime_two).mpr hz2).pow_left 2
      |>.dvd_of_dvd_mul_left (by simpa [sq] using hd))
  constructor
  · intro z hz hz2 hd hsq
    exact simple hz hz2 ((child hz hz2 hd).trans rq)
      (((Nat.coprime_primes hz Nat.prime_two).mpr hz2).pow_left 2
        |>.dvd_of_dvd_mul_left (hsq.trans rdiv))
  · intro z hz hz2 hd
    have zr := child hz hz2 hd
    have zd := ((Nat.coprime_primes hz Nat.prime_two).mpr hz2).dvd_of_dvd_mul_left
      (hd.trans rdiv)
    have zs := simple hz hz2 (zr.trans rq)
    by_cases zlo : 68378 ≤ z
    · right
      refine ⟨zlo,zr,?_,zd,zs⟩
      apply residue_one (mod3_ne_zero hz ((by decide : 3 < 68378).trans_le zlo).ne')
      intro zmod
      have fz : f z = 1+z := simple_shift hz nz zd zs
      have f5 : f 5 = 1+5 := simple_shift (by decide) nz d5
        (simple (by decide) (by decide) (small_lt_q (by decide)))
      have hd3 := (mul_dvd_mul (show 3 ∣ f z by rw [fz, Nat.add_comm]; exact mod3_shift zmod)
        (show 3 ∣ f 5 by rw [f5]; decide)).trans
        (component_pair hn hz (by decide) zd d5 ((by decide : 5 < 68378).trans_le zlo).ne')
      exact simple Nat.prime_three (by decide) (small_lt_q (by decide))
        ((by decide : Nat.Coprime (3^2) 2).dvd_of_dvd_mul_left (by simpa [sq] using hd3))
    · left
      rcases small z hz zd zs (Nat.lt_of_not_ge zlo) with h|h|h|h|h|h|h|h|h|h|h <;> subst z
      · contradiction
      · exact False.elim (clash Nat.prime_three (by decide) (small_lt_q (by decide))
          (by decide) (by decide) (small_lt_r (by decide)) d5 (by decide) hd)
      · exact False.elim (clash (by decide) (by decide) (small_lt_q (by decide))
          (by decide) (by decide) (small_lt_r (by decide)) d19 (by decide) hd)
      · exact False.elim (clash (by decide) (by decide) (small_lt_q (by decide))
          (by norm_num) (by decide) (small_lt_r (by decide)) d223 (by decide) hd)
      · exact False.elim (clash (by decide) (by decide) (small_lt_q (by decide))
          (by norm_num) (by decide) (small_lt_r (by decide)) d607 (by decide) hd)
      · exact False.elim (clash (by decide) (by decide) (small_lt_q (by decide))
          (by norm_num) (by decide) (small_lt_r (by decide)) d3967 (by decide) hd)
      · decide
      · decide
      · decide
      · exact False.elim (clash (by norm_num) (by decide) (small_lt_q (by decide))
          (by norm_num) (by decide) (small_lt_r (by decide)) d16381 (by decide) hd)
      · decide

private lemma passes_trial_division {n : ℕ} (hn : n.Prime) {L : List ℕ}
    (hL : ∀ z ∈ L, 1 < z ∧ z < n) : L.all (fun z => n%z != 0) := by
  apply List.all_eq_true.mpr
  intro z hz
  simp only [bne_iff_ne]
  intro h
  rcases (Nat.dvd_prime hn).mp (Nat.dvd_of_mod_eq_zero h) with e | e <;>
    have := hL z hz <;> omega

set_option maxHeartbeats 1600000 in
private lemma simple_candidates {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (mem : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (least : ∀ p ∈ S, q ≤ p)
    (d5 : 5 ∣ n) (d19 : 19 ∣ n) (d223 : 223 ∣ n) (d607 : 607 ∣ n)
    (d3967 : 3967 ∣ n) (d16381 : 16381 ∣ n)
    (d126943 : 126943 ∣ n → 126943^2 ∣ n)
    (d131071 : 131071 ∣ n → 131071^2 ∣ n)
    (small : ∀ p : ℕ, p.Prime → p ∣ n → ¬p^2 ∣ n → p < 68378 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607 ∨
        p = 3967 ∨ p = 8191 ∨ p = 16381) :
    ∀ r, 68378 ≤ r → r < 23581112 → r < q → r.Prime → r%3=1 → r ∣ n → ¬r^2 ∣ n →
      r ∈ ({524287,1048573,1769281,2031103,7077127,14154247,16248823,16777183,17326207,19886533} :
        Finset ℕ) := by
  let C : Finset ℕ := {524287,1048573,1769281,2031103,7077127,14154247,16248823,16777183,
    17326207,19886533}
  let T : Finset ℕ := {223,607,3967,16381}
  let L : List ℕ := [5,7,11,13,17,19,29,47,197,233]
  have trial_small : ∀ z ∈ L, 1 < z ∧ z < 68378 := by decide +kernel
  have seeds : ∀ i : Fin 25, ∀ U ∈ T.powerset,
      let r := 2^i.val * (∏ z ∈ U, z) - 1
      68378 ≤ r → r < 23581112 → r%3=1 → r ≠ 126943 → r ≠ 131071 →
      L.all (fun z => r%z != 0) → r ∈ C := by decide +kernel
  have successors : ∀ i : Fin 25, ∀ u ∈ C,
      let r := 2^i.val*u-1
      68378 ≤ r → r < 23581112 → r%3=1 → r ≠ 126943 → r ≠ 131071 →
      L.all (fun z => r%z != 0) → r ∈ C := by decide +kernel
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro rlo rhi rq hr r3 rd rs
    have r126943 : r ≠ 126943 := by rintro rfl; exact rs (d126943 rd)
    have r131071 : r ≠ 131071 := by rintro rfl; exact rs (d131071 rd)
    have trial := passes_trial_division hr (fun z hz =>
      ⟨(trial_small z hz).1, (trial_small z hz).2.trans_le rlo⟩)
    obtain ⟨square, source⟩ := shift_sources hn mem least d5 d19 d223 d607 d3967
      d16381 small hr rlo rq rd rs
    obtain ⟨i,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero r)
    have up := odd.pos
    have il : i < 25 := by
      by_contra! h
      have lower : (2:ℕ)^25 ≤ r+1 := calc
        (2:ℕ)^25 ≤ 2^i := Nat.pow_le_pow_right (by decide) h
        _ ≤ 2^i*u := Nat.le_mul_of_pos_right (2^i) up
        _ = r+1 := eq.symm
      clear * - lower rhi
      norm_num at lower
      omega
    have ud : u ∣ r+1 := ⟨2^i, eq.trans (Nat.mul_comm ..)⟩
    have uodd {z : ℕ} (h : z ∣ u) : z ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr h)
    have usual {z : ℕ} (hz : z.Prime) (zd : z ∣ u) :=
      source z hz (uodd zd) (zd.trans ud)
    change r ∈ C
    by_cases hT : u.primeFactors ⊆ T
    · have sqfree : Squarefree u := Nat.squarefree_iff_prime_squarefree.mpr (fun z hz hd => by
        have zd := (dvd_mul_right z z).trans hd
        exact square z hz (uodd zd) (zd.trans ud) (by simpa [sq] using hd.trans ud))
      have eq' : 2^i * (∏ z ∈ u.primeFactors, z) - 1 = r := by
        rw [Nat.prod_primeFactors_of_squarefree sqfree, ←eq]
        exact Nat.succ_sub_one r
      simpa only [eq'] using (show (2^i * (∏ z ∈ u.primeFactors, z)-1) ∈ C from
        (seeds ⟨i,il⟩ u.primeFactors (Finset.mem_powerset.mpr hT)) (eq' ▸ rlo)
          (eq' ▸ rhi) (eq' ▸ r3) (eq' ▸ r126943) (eq' ▸ r131071) (eq' ▸ trial))
    · obtain ⟨s,hs,hsT⟩ := Finset.not_subset.mp hT
      have sp := Nat.prime_of_mem_primeFactors hs
      obtain ⟨slo,sr,s3,sd,ss⟩ := (usual sp (Nat.dvd_of_mem_primeFactors hs)).resolve_left hsT
      obtain ⟨v,hv⟩ := Nat.dvd_of_mem_primeFactors hs
      have hv1 : v = 1 := by
        by_contra h
        let t := v.minFac
        have tp : t.Prime := Nat.minFac_prime h
        have td : t ∣ v := Nat.minFac_dvd v
        have vd : v ∣ u := ⟨s,hv.trans (Nat.mul_comm ..)⟩
        have tl : 223 ≤ t := by
          rcases usual tp (td.trans vd) with ht | ht
          · change t ∈ ({223,607,3967,16381} : Finset ℕ) at ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with h | h | h | h <;> rw [h] <;> decide
          · exact (by decide : 223 ≤ 68378).trans ht.1
        have vp : 0 < v := Nat.pos_of_ne_zero (fun h => up.ne' (by simp [hv,h]))
        have lower : 68378*223 ≤ u := calc
          68378*223 ≤ s*v := Nat.mul_le_mul slo (tl.trans (Nat.le_of_dvd vp td))
          _ = u := hv.symm
        have ev : 2 ∣ r+1 := by
          have hm := hr.eq_two_or_odd.resolve_left ((by decide : 2 < 68378).trans_le rlo).ne'
          exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hm])
        have i0 : i ≠ 0 := by
          rintro rfl
          simp only [pow_zero,one_mul] at eq
          exact uodd (eq ▸ ev) rfl
        have one := Nat.one_le_iff_ne_zero.mpr i0
        have twice : 2*u ≤ r+1 := calc
          2*u ≤ 2^i*u := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (n:=2) (by decide) one)
          _ = r+1 := eq.symm
        clear * - lower twice rhi
        omega
      have eq' : 2^i*s-1=r := by
        rw [hv1, mul_one] at hv
        rw [←hv, ←eq]
        exact Nat.succ_sub_one r
      have sc := ih s sr slo (sr.trans rhi) (sr.trans rq) sp s3 sd ss
      simpa only [eq'] using (show (2^i*s-1) ∈ C from (successors ⟨i,il⟩ s sc)
        (eq' ▸ rlo) (eq' ▸ rhi) (eq' ▸ r3) (eq' ▸ r126943) (eq' ▸ r131071) (eq' ▸ trial))

private lemma candidate_pairs {p c q : ℕ}
    (hp : p ∈ ({524287,1048573,1769281,2031103,7077127,14154247,16248823,16777183,17326207,19886533} :
      Finset ℕ)) (hc : c ∈ ({2,8,32,128,446,512} : Finset ℕ))
    (hq : q.Prime) (qlo : 68378 ≤ q) (qhi : q < 47162223) (he : q+1=c*p) :
    (p = 524287 ∧ q ∈ ({1048573,16777183} : Finset ℕ)) ∨
    ((p = 1769281 ∧ q = 14154247) ∨ (p = 2031103 ∧ q = 16248823)) ∨
    (p = 14154247 ∧ q = 28308493) := by
  let L : List ℕ := [5,7,13,197,5821]
  have small : ∀ z ∈ L, 1 < z ∧ z < 68378 := by decide +kernel
  have trial := passes_trial_division hq (fun z hz => ⟨(small z hz).1, (small z hz).2.trans_le qlo⟩)
  have cert : ∀ r ∈ ({524287,1048573,1769281,2031103,7077127,14154247,16248823,16777183,17326207,19886533} :
      Finset ℕ), ∀ k ∈ ({2,8,32,128,446,512} : Finset ℕ),
    let v := k*r-1
    v < 47162223 → L.all (fun z => v%z != 0) →
    (r = 524287 ∧ v ∈ ({1048573,16777183} : Finset ℕ)) ∨
    ((r = 1769281 ∧ v = 14154247) ∨ (r = 2031103 ∧ v = 16248823)) ∨
    (r = 14154247 ∧ v = 28308493) := by decide +kernel
  have eq : c*p-1=q := by rw [←he, Nat.add_sub_cancel]
  simpa only [eq] using cert p hp c hc (eq ▸ qhi) (eq ▸ trial)

/-- The Mersenne supplier 524287 gives two possible least repeated primes. -/
def H1 : Prop :=
  ∀ q ∈ ({1048573,16777183} : Finset ℕ),
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n →
    (126943 ∣ n → 126943 ^ 2 ∣ n) → (131071 ∣ n → 131071 ^ 2 ∣ n) →
    31653 / 31652 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 298 →
    (∀ r : ℕ, r.Prime → r ∣ n → ¬ r ^ 2 ∣ n → r < 68378 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 3967 ∨
        r = 8191 ∨ r = 16381) →
    2 ≤ S.card →
    (∀ z ∈ S, z ≤ 75002 → Even (n.factorization z)) →
    524287 ∣ n → ¬524287^2 ∣ n → q ∈ S → (∀ r ∈ S, q ≤ r) →
    Odd (n.factorization q) → padicValNat 2 n ≤ A

/-- The other one-step suppliers give two specified pairs. -/
def H2 : Prop :=
  ∀ p q : ℕ, ((p = 1769281 ∧ q = 14154247) ∨ (p = 2031103 ∧ q = 16248823)) →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n →
    (126943 ∣ n → 126943 ^ 2 ∣ n) → (131071 ∣ n → 131071 ^ 2 ∣ n) →
    31653 / 31652 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 298 →
    (∀ r : ℕ, r.Prime → r ∣ n → ¬ r ^ 2 ∣ n → r < 68378 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 3967 ∨
        r = 8191 ∨ r = 16381) →
    2 ≤ S.card →
    (∀ z ∈ S, z ≤ 75002 → Even (n.factorization z)) →
    p ∣ n → ¬p^2 ∣ n → q ∈ S → (∀ r ∈ S, q ≤ r) →
    Odd (n.factorization q) → padicValNat 2 n ≤ A

/-- The two-step chain through 1769281 gives the last pair. -/
def H3 : Prop :=
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n →
    (126943 ∣ n → 126943 ^ 2 ∣ n) → (131071 ∣ n → 131071 ^ 2 ∣ n) →
    31653 / 31652 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 298 →
    (∀ r : ℕ, r.Prime → r ∣ n → ¬ r ^ 2 ∣ n → r < 68378 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 3967 ∨
        r = 8191 ∨ r = 16381) →
    2 ≤ S.card →
    (∀ z ∈ S, z ≤ 75002 → Even (n.factorization z)) →
    14154247 ∣ n → ¬14154247^2 ∣ n → 28308493 ∈ S → (∀ r ∈ S, 28308493 ≤ r) →
    Odd (n.factorization 28308493) → padicValNat 2 n ≤ A

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  classical
  intro h1 h2 h3 p hp
  have plo := (Finset.mem_Ico.mp hp).1
  have phi := (Finset.mem_Ico.mp hp).2
  obtain ⟨B1,hB1⟩ := finite_bound ({1048573,16777183} : Finset ℕ) _ h1
  have f2 := h2 1769281 14154247 (Or.inl ⟨rfl,rfl⟩)
  have f3 := h2 2031103 16248823 (Or.inr ⟨rfl,rfl⟩)
  obtain ⟨B2,hB2⟩ := f2
  obtain ⟨B3,hB3⟩ := f3
  obtain ⟨B4,hB4⟩ := h3
  refine ⟨max (max B1 B2) (max B3 B4), ?_⟩
  intro n hn ns S mem lo ratio a4 d3 d5 d7 d19 evenN a16 a64 d31 d223 d607 d3967 a48
    thin floor d8191 nd7933 d16381 nd19423 d126943 d131071 rlower card small pair parity
    pp p3 pd ps c hc q hq least qhi qo eq
  have c2 : 2 ≤ c := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    clear * - hc
    omega
  have pq : p < q := by
    have h := Nat.mul_le_mul_right p c2
    clear * - h plo eq
    omega
  have pc := simple_candidates hn mem least d5 d19 d223 d607 d3967 d16381
    d126943 d131071 small p plo phi pq pp p3 pd ps
  rcases candidate_pairs pc hc ((mem q).mp hq).1 (plo.trans pq.le) qhi eq with
    ⟨hp',hq'⟩ | (⟨hp',hq'⟩ | ⟨hp',hq'⟩) | ⟨hp',hq'⟩
  · obtain ⟨A,hA,h⟩ := hB1 q hq'
    exact ((h n hn ns S mem lo ratio a4 d3 d5 d7 d19 evenN a16 a64 d31 d223 d607 d3967 a48
      thin floor d8191 nd7933 d16381 nd19423 d126943 d131071 rlower card small pair parity
      (hp' ▸ pd) (hp' ▸ ps) hq least qo).trans hA).trans
        ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hB2 n hn ns S mem lo ratio a4 d3 d5 d7 d19 evenN a16 a64 d31 d223 d607 d3967 a48
      thin floor d8191 nd7933 d16381 nd19423 d126943 d131071 rlower card small pair parity
      (hp' ▸ pd) (hp' ▸ ps) (hq' ▸ hq) (hq' ▸ least) (hq' ▸ qo)).trans
        ((le_max_right _ _).trans (le_max_left _ _))
  · exact (hB3 n hn ns S mem lo ratio a4 d3 d5 d7 d19 evenN a16 a64 d31 d223 d607 d3967 a48
      thin floor d8191 nd7933 d16381 nd19423 d126943 d131071 rlower card small pair parity
      (hp' ▸ pd) (hp' ▸ ps) (hq' ▸ hq) (hq' ▸ least) (hq' ▸ qo)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hB4 n hn ns S mem lo ratio a4 d3 d5 d7 d19 evenN a16 a64 d31 d223 d607 d3967 a48
      thin floor d8191 nd7933 d16381 nd19423 d126943 d131071 rlower card small pair parity
      (hp' ▸ pd) (hp' ▸ ps) (hq' ▸ hq) (hq' ▸ least) (hq' ▸ qo)).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
