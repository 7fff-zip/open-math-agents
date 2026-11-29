import OMAStatements.S_oeis_a394689

namespace OMA.S_oeis_a394689
noncomputable section

private def u (i : ℕ) : ℕ := (terms i).headD 0
private def v (i : ℕ) : ℕ := (terms i).getD 1 0

private def Eligible (i k : ℕ) : Prop :=
  0 < k ∧ k ∉ terms i ∧ ¬ IsPrimePow k ∧ 1 < Nat.gcd k (u i) ∧
    shared k (u i) ≠ shared (u i) (v i)

private lemma u_zero : u 0 = 2 := rfl
private lemma v_zero : v 0 = 1 := rfl
private lemma u_succ (i : ℕ) : u (i+1) = next (terms i) := rfl
private lemma get_head (i : ℕ) : (terms i).getD 0 0 = u i := by cases i <;> rfl
private lemma v_succ (i : ℕ) : v (i+1) = u i := by
  change (terms i).getD 0 0 = u i
  exact get_head i

private lemma mem_shared {x y p : ℕ} (hx : 0 < x) (_hy : 0 < y) :
    p ∈ shared x y ↔ p.Prime ∧ p ∣ x ∧ p ∣ y := by
  rw [shared, Nat.mem_primeFactors_of_ne_zero (Nat.ne_of_gt (Nat.gcd_pos_of_pos_left y hx)),
    Nat.dvd_gcd_iff]

private lemma gcd_gt {x y p : ℕ} (hx : 0 < x) (hp : p.Prime)
    (hpx : p ∣ x) (hpy : p ∣ y) : 1 < Nat.gcd x y :=
  lt_of_lt_of_le hp.one_lt
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y hx) (Nat.dvd_gcd hpx hpy))

private lemma shared_nonempty {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : 1 < Nat.gcd x y) : (shared x y).Nonempty := by
  let p := (Nat.gcd x y).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd := Nat.minFac_dvd (Nat.gcd x y)
  exact ⟨p, (mem_shared hx hy).2
    ⟨hp, dvd_trans hd (Nat.gcd_dvd_left x y), dvd_trans hd (Nat.gcd_dvd_right x y)⟩⟩

private lemma noPrimePow_of_two {m p q : ℕ} (hm : 0 < m)
    (hp : p.Prime) (hq : q.Prime) (hn : p ≠ q) (hpm : p ∣ m) (hqm : q ∣ m) :
    ¬ IsPrimePow m := by
  intro h
  exact hn ((Finset.card_le_one.mp (isPrimePow_iff_card_primeFactors_eq_one.mp h).le)
    p (hp.mem_primeFactors hpm hm.ne') q (hq.mem_primeFactors hqm hm.ne'))

private lemma shared_mul_singleton {p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpx : p ∣ x) (hqx : ¬ q ∣ x) (hx : 0 < x) :
    shared (p*q) x = {p} := by
  ext t
  rw [mem_shared (Nat.mul_pos hp.pos hq.pos) hx, Finset.mem_singleton]
  constructor
  · rintro ⟨ht, hd, htx⟩
    rcases ht.dvd_mul.mp hd with h | h
    · exact (Nat.prime_dvd_prime_iff_eq ht hp).mp h
    · have he := (Nat.prime_dvd_prime_iff_eq ht hq).mp h
      exact False.elim (hqx (he ▸ htx))
  · rintro rfl
    exact ⟨hp, dvd_mul_right _ _, hpx⟩

private lemma advance {i : ℕ} (h : ∃ k, Eligible i k) :
    Eligible i (u (i+1)) ∧ ∀ k, Eligible i k → u (i+1) ≤ k := by
  let s : Set ℕ := {k | Eligible i k}
  have hs : s.Nonempty := h
  have he : u (i+1) = sInf s := by rw [u_succ, next, get_head]; rfl
  rw [he]
  exact ⟨Nat.sInf_mem hs, fun k hk => Nat.sInf_le hk⟩

private lemma prefix_lt_sum_succ {k : ℕ} {l : List ℕ} (h : k ∈ l) :
    k < l.sum + 1 := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.mem_cons] at h
    rcases h with rfl | hh
    · simp only [List.sum_cons]; omega
    · have := ih hh
      simp only [List.sum_cons]; omega

private lemma exists_eligible {i p : ℕ} (hu : 0 < u i) (hp : p.Prime)
    (hd : p ∣ u i) (hne : ({p} : Finset ℕ) ≠ shared (u i) (v i)) :
    ∃ k, Eligible i k := by
  obtain ⟨r, hr, hrp⟩ := Nat.exists_infinite_primes (max (u i) (terms i).sum + 1)
  have hru : u i < r := by omega
  have hrs : (terms i).sum < r := by omega
  have hrn : ¬ r ∣ u i := fun h => (not_le_of_gt hru) (Nat.le_of_dvd hu h)
  have hpr : p ≠ r := fun h => hrn (h ▸ hd)
  have hpdiv : p ∣ p*r := dvd_mul_right _ _
  have hrdiv : r ∣ p*r := dvd_mul_left _ _
  have hprod := Nat.mul_pos hp.pos hrp.pos
  refine ⟨p*r, hprod, ?_, noPrimePow_of_two hprod hp hrp hpr hpdiv hrdiv,
    gcd_gt hprod hp hpdiv hd, ?_⟩
  · intro h
    have hle := Nat.le_of_dvd hprod hrdiv
    have hsum := prefix_lt_sum_succ h
    omega
  · exact (shared_mul_singleton hp hrp hd hrn hu).symm ▸ hne

private lemma first_eligible : ∃ k, Eligible 0 k := by
  apply exists_eligible (p := 2)
  · decide
  · exact Nat.prime_two
  · decide
  · change ({2} : Finset ℕ) ≠ (Nat.gcd 2 1).primeFactors
    simp

private lemma eligible_succ {i : ℕ} (h : Eligible i (u (i+1))) :
    ∃ k, Eligible (i+1) k := by
  have hp := h.1
  have hone : 1 < u (i+1) := by
    have := Nat.gcd_le_left (u i) hp
    have hg := h.2.2.2.1
    omega
  obtain ⟨p, hp', q, hq', hne⟩ :=
    (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2 ≤ u (i+1))).mp h.2.2.1
  by_cases hsame : ({p} : Finset ℕ) = shared (u (i+1)) (v (i+1))
  · refine exists_eligible hp (Nat.prime_of_mem_primeFactors hq')
      (Nat.dvd_of_mem_primeFactors hq') ?_
    rw [← hsame]
    simpa using hne.symm
  · exact exists_eligible hp (Nat.prime_of_mem_primeFactors hp')
      (Nat.dvd_of_mem_primeFactors hp') hsame

private lemma eligible (i : ℕ) : Eligible i (u (i+1)) := by
  induction i with
  | zero => exact (advance first_eligible).1
  | succ i ih => exact (advance (eligible_succ ih)).1

private lemma minimal {i k : ℕ} (hk : Eligible i k) : u (i+1) ≤ k :=
  (advance ⟨_, eligible i⟩).2 k hk

private lemma u_gt (i : ℕ) : 1 < u i := by
  cases i with
  | zero => decide
  | succ i =>
    have hh := eligible i
    exact lt_of_lt_of_le hh.2.2.2.1 (Nat.gcd_le_left (u i) hh.1)

private lemma u_pos (i : ℕ) : 0 < u i := (u_gt i).pos

private lemma terms_mem {i j : ℕ} (h : i ≤ j) : u i ∈ terms j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp [terms, u_zero]
  | succ j ih =>
    rcases eq_or_lt_of_le h with rfl | hh
    · change u (j+1) ∈ next (terms j) :: terms j
      rw [u_succ]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

private lemma terms_member {i x : ℕ} (h : x ∈ terms i) :
    x = 1 ∨ ∃ j ≤ i, u j = x := by
  induction i with
  | zero =>
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (rfl | rfl)
    · exact Or.inr ⟨0, le_rfl, u_zero⟩
    · exact Or.inl rfl
  | succ i ih =>
    change x ∈ next (terms i) :: terms i at h
    rcases List.mem_cons.mp h with he | hh
    · exact Or.inr ⟨i+1, le_rfl, (u_succ i).trans he.symm⟩
    · rcases ih hh with he | ⟨j, hj, he⟩
      · exact Or.inl he
      · exact Or.inr ⟨j, by omega, he⟩

private lemma u_injective : Function.Injective u := by
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact False.elim ((eligible j).2.1 (he ▸ terms_mem (by omega : i ≤ j)))
  · exact h
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact False.elim ((eligible i).2.1 (he.symm ▸ terms_mem (by omega : j ≤ i)))

private lemma avoid_finite {α : Type} [DecidableEq α] (s : Finset α) (R : α → ℕ → Prop)
    (h : ∀ x ∈ s, ∃ N, ∀ i ≥ N, ¬ R x i) :
    ∃ N, ∀ i ≥ N, ∀ x ∈ s, ¬ R x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hn ih =>
    obtain ⟨A, hA⟩ := h x (Finset.mem_insert_self _ _)
    obtain ⟨B, hB⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    refine ⟨max A B, fun i hi y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hA i (by omega)
    · exact hB i (by omega) y hy

private lemma eventually_large (m : ℕ) : ∃ N, ∀ i ≥ N, m < u i := by
  classical
  have hsingle (x : ℕ) : ∃ N, ∀ i ≥ N, u i ≠ x := by
    by_cases h : ∃ j, u j = x
    · obtain ⟨j, hj⟩ := h
      exact ⟨j+1, fun i hi he => (by omega : i ≠ j) (u_injective (he.trans hj.symm))⟩
    · exact ⟨0, fun i _ he => h ⟨i, he⟩⟩
  obtain ⟨N, hN⟩ := avoid_finite (Finset.range (m+1)) (fun x i => u i = x)
    (fun x _ => hsingle x)
  refine ⟨N, fun i hi => ?_⟩
  by_contra! hh
  exact hN i hi (u i) (Finset.mem_range.mpr (by omega)) rfl

private def Recurs (p : ℕ) : Prop := ∀ N, ∃ i ≥ N, p ∣ u i

private lemma avoids_missing_prime {m p : ℕ} (hm : 1 < m) (hnp : ¬ IsPrimePow m)
    (hmnone : ∀ i, u i ≠ m) (hp : p.Prime) (hpm : p ∣ m) : ¬ Recurs p := by
  classical
  let P := fun i => shared m (u i)
  let incoming := fun i => shared (u i) (v i)
  obtain ⟨N, hN⟩ := eventually_large m
  have forced (i : ℕ) (hi : N ≤ i) (hn : (P i).Nonempty) : P i = incoming i := by
    by_contra hne
    have unused : m ∉ terms i := by
      intro hh
      rcases terms_member hh with he | ⟨j, _, hj⟩
      · omega
      · exact hmnone j hj
    obtain ⟨t, ht⟩ := hn
    obtain ⟨htp, htm, hti⟩ := (mem_shared hm.pos (u_pos i)).mp ht
    have hg := gcd_gt hm.pos htp htm hti
    have hle := minimal (show Eligible i m from ⟨hm.pos, unused, hnp, hg, hne⟩)
    have hlt := hN (i+1) (by omega)
    omega
  have descent (i : ℕ) (hi : N ≤ i) (hn : (P (i+1)).Nonempty) :
      P (i+1) ⊂ P i := by
    have he := forced (i+1) (by omega) hn
    have hsub : P (i+1) ⊆ P i := by
      intro t ht
      have ⟨htp, htm, _⟩ := (mem_shared hm.pos (u_pos (i+1))).mp ht
      have ht' : t ∈ shared (u (i+1)) (u i) := by
        rw [← v_succ i]
        change t ∈ incoming (i+1)
        rw [← he]
        exact ht
      exact (mem_shared hm.pos (u_pos i)).mpr
        ⟨htp, htm, ((mem_shared (u_pos (i+1)) (u_pos i)).mp ht').2.2⟩
    have hold := forced i hi (hn.mono hsub)
    have hchange := (eligible i).2.2.2.2
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hsub, ?_⟩
    intro heq
    apply hchange
    have hnew : incoming (i+1) = shared (u (i+1)) (u i) := by
      simp only [incoming, v_succ]
    exact hnew.symm.trans (he.symm.trans (heq.trans hold))
  have bound (k : ℕ) : (P (N+k)).Nonempty → (P (N+k)).card + k ≤ (P N).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc]
      intro hn
      have hd := descent (N+k) (by omega) hn
      have hh := ih (hn.mono hd.subset)
      have hcard := Finset.card_lt_card hd
      omega
  intro hrec
  obtain ⟨i, hi, hd⟩ := hrec (N + (P N).card + 1)
  have he : N + (i-N) = i := by omega
  have hn : (P i).Nonempty := ⟨p, (mem_shared hm.pos (u_pos i)).mpr ⟨hp, hpm, hd⟩⟩
  have hb := bound (i-N) (he.symm ▸ hn)
  rw [he] at hb
  omega

private lemma exists_recurring_prime : ∃ p, p.Prime ∧ Recurs p := by
  classical
  by_contra h
  have vanishes (p : ℕ) (hp : p.Prime) : ∃ I, ∀ i ≥ I, ¬ p ∣ u i := by
    have hh : ¬ Recurs p := fun hr => h ⟨p, hp, hr⟩
    simpa only [Recurs, not_forall, not_exists, not_and] using hh
  obtain ⟨I, hI⟩ := vanishes 2 Nat.prime_two
  let B := max 2 (terms I).sum
  have hB : 2 ≤ B := le_max_left _ _
  have hunused {p : ℕ} (hp : B < p) (i : ℕ) : 2*p ∉ terms i := by
    intro hh
    rcases terms_member hh with he | ⟨j, _, hj⟩
    · omega
    by_cases hji : I ≤ j
    · exact hI j hji (hj.symm ▸ dvd_mul_right 2 p)
    have hs := prefix_lt_sum_succ (terms_mem (by omega : j ≤ I))
    have hle : (terms I).sum ≤ B := le_max_right _ _
    omega
  obtain ⟨J, hJ⟩ := avoid_finite (Finset.range (B+1)) (fun p i => p.Prime ∧ p ∣ u i)
    (fun p _ => by
      by_cases hp : p.Prime
      · obtain ⟨K, hK⟩ := vanishes p hp
        exact ⟨K, fun i hi hh => hK i hi hh.2⟩
      · exact ⟨0, fun _ _ hh => hp hh.1⟩)
  have large_prime (i p : ℕ) (hi : J ≤ i) (hp : p.Prime) (hd : p ∣ u i) : B < p := by
    by_contra! hl
    exact hJ i hi p (Finset.mem_range.mpr (by omega)) ⟨hp, hd⟩
  have odd_term (i : ℕ) (hi : J ≤ i) : ¬ 2 ∣ u i := by
    intro hd
    have := large_prime i 2 hi Nat.prime_two hd
    omega
  have candidate {i p : ℕ} (hi : J ≤ i) (hp : p.Prime) (hd : p ∣ u i)
      (hne : ({p} : Finset ℕ) ≠ shared (u i) (v i)) : Eligible i (2*p) := by
    have hpl := large_prime i p hi hp hd
    have hpos : 0 < 2*p := by have := hp.pos; omega
    have htwo : 2 ∣ 2*p := dvd_mul_right _ _
    have hpd : p ∣ 2*p := dvd_mul_left _ _
    refine ⟨hpos, hunused hpl i, noPrimePow_of_two hpos hp Nat.prime_two (by omega) hpd htwo,
      gcd_gt hpos hp hpd hd, ?_⟩
    rw [Nat.mul_comm 2 p, shared_mul_singleton hp Nat.prime_two hd (odd_term i hi) (u_pos i)]
    exact hne
  have forced (i : ℕ) (hi : J ≤ i) : shared (u i) (v i) = {(u i).minFac} := by
    let p := (u i).minFac
    have hp : p.Prime := Nat.minFac_prime (by have := u_gt i; omega)
    have hpd : p ∣ u i := Nat.minFac_dvd _
    have hnext := eligible i
    obtain ⟨t, ht⟩ := shared_nonempty (u_pos (i+1)) (u_pos i) hnext.2.2.2.1
    obtain ⟨htp, htv, htu⟩ := (mem_shared (u_pos (i+1)) (u_pos i)).mp ht
    have hpt : p ≤ t := Nat.minFac_le_of_dvd htp.two_le htu
    obtain ⟨d, hd⟩ := htv
    have hd1 : d ≠ 1 := by
      rintro rfl
      rw [mul_one] at hd
      exact hnext.2.2.1 (hd.symm ▸ htp.isPrimePow)
    have hd2 : d ≠ 2 := by
      rintro rfl
      exact odd_term (i+1) (by omega) (hd.symm ▸ dvd_mul_left 2 t)
    have hd0 : d ≠ 0 := by
      rintro rfl
      have hh := u_pos (i+1)
      simp [hd] at hh
    have hlt : 2*p < u (i+1) := by
      rw [hd, Nat.mul_comm 2 p]
      exact (Nat.mul_le_mul_right 2 hpt).trans_lt
        (Nat.mul_lt_mul_of_pos_left (by omega : 2 < d) htp.pos)
    by_contra hne
    exact (not_le_of_gt hlt) (minimal (candidate hi hp hpd (fun he => hne he.symm)))
  let i := J
  let q := (u (i+1)).minFac
  have hq : q.Prime := Nat.minFac_prime (by have := u_gt (i+1); omega)
  have hqd : q ∣ u (i+1) := Nat.minFac_dvd _
  have hnext := eligible i
  have hh : shared (u (i+1)) (u i) = {q} := by
    simpa only [v_succ] using forced (i+1) (by omega : J ≤ i+1)
  have hshared : q ∈ shared (u (i+1)) (u i) := by simp [hh]
  have hdiv := ((mem_shared (u_pos (i+1)) (u_pos i)).mp hshared).2.2
  have hne : ({q} : Finset ℕ) ≠ shared (u i) (v i) :=
    fun he => hnext.2.2.2.2 (hh.trans he)
  have hle := minimal (candidate (show J ≤ i from le_rfl) hq hdiv hne)
  obtain ⟨d, hd⟩ := hqd
  have hd1 : d ≠ 1 := by
    rintro rfl
    rw [mul_one] at hd
    exact hnext.2.2.1 (hd.symm ▸ hq.isPrimePow)
  have hd2 : d ≠ 2 := by
    rintro rfl
    exact odd_term (i+1) (by omega : J ≤ i+1) (hd.symm ▸ dvd_mul_left 2 q)
  have hd0 : d ≠ 0 := by
    rintro rfl
    have hp := u_pos (i+1)
    simp [hd] at hp
  rw [hd, Nat.mul_comm 2 q] at hle
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left (by omega : 2 < d) hq.pos)) hle

private lemma occurs_of_recurring_divisor {m p : ℕ} (hm : 1 < m)
    (hnp : ¬ IsPrimePow m) (hp : p.Prime) (hpm : p ∣ m) (hr : Recurs p) :
    ∃ i, u i = m := by
  by_contra! hh
  exact avoids_missing_prime hm hnp hh hp hpm hr

private lemma every_prime_recurs (q : ℕ) (hq : q.Prime) : Recurs q := by
  obtain ⟨p, hp, hr⟩ := exists_recurring_prime
  by_cases he : q = p
  · subst q; exact hr
  intro N
  let k := (terms N).sum + 1
  let m := p*q^k
  have hpower : k ≤ q^k := by
    have hh : k < 2^k := Nat.lt_two_pow_self
    have hle : 2^k ≤ q^k := Nat.pow_le_pow_left hq.two_le _
    omega
  have hlarge : (terms N).sum < m := by
    have hle : q^k ≤ p*q^k := by
      simpa using Nat.mul_le_mul_right (q^k) hp.one_lt.le
    omega
  have hmp : p ∣ m := dvd_mul_right _ _
  have hmq : q ∣ m := dvd_mul_of_dvd_right (dvd_pow_self _ (by simp [k])) _
  have hpos : 0 < m := Nat.mul_pos hp.pos (pow_pos hq.pos _)
  have hm : 1 < m := hp.one_lt.trans_le (Nat.le_of_dvd hpos hmp)
  have hnot := noPrimePow_of_two hpos hp hq (Ne.symm he) hmp hmq
  obtain ⟨i, hi⟩ := occurs_of_recurring_divisor hm hnot hp hmp hr
  refine ⟨i, ?_, hi.symm ▸ hmq⟩
  by_contra! hh
  have hmem := prefix_lt_sum_succ (terms_mem (by omega : i ≤ N))
  omega

end

end OMA.S_oeis_a394689

theorem OMA.solution : type_of% @OMA.S_oeis_a394689.main := by
  open OMA.S_oeis_a394689 in
  intro m hm hnp
  by_cases h1 : m = 1
  · exact ⟨1, le_rfl, by subst m; simp [a]⟩
  have hgt : 1 < m := by omega
  have hp := Nat.minFac_prime h1
  obtain ⟨i, hi⟩ := occurs_of_recurring_divisor hgt hnp hp (Nat.minFac_dvd m)
    (every_prime_recurs _ hp)
  refine ⟨i+2, by omega, ?_⟩
  simpa only [a, show i+2 ≠ 0 by omega, show i+2 ≠ 1 by omega, if_false,
    Nat.add_sub_cancel, u] using hi

