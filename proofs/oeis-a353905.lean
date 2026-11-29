import OMAStatements.S_oeis_a353905

namespace OMA.S_oeis_a353905

private lemma list_bound (l : List ℕ) : ∃ B, ∀ x ∈ l, x ≤ B := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max a B, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (hB x hx).trans (le_max_right _ _)

private lemma gcd_gt_one {p x y : ℕ} (hp : 1 < p) (hx0 : 0 < x)
    (hx : p ∣ x) (hy : p ∣ y) : 1 < Nat.gcd x y :=
  hp.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx0) (Nat.dvd_gcd hx hy))

private lemma unseen_spec (l : List ℕ) :
    0 < unseen l ∧ unseen l ∉ l ∧ ∀ x, 0 < x → x < unseen l → x ∈ l := by
  obtain ⟨B, hB⟩ := list_bound l
  have hne : {u : ℕ | 0 < u ∧ u ∉ l}.Nonempty :=
    ⟨B + 1, Nat.succ_pos B, fun h => by linarith [hB _ h]⟩
  have hmem : unseen l ∈ {u : ℕ | 0 < u ∧ u ∉ l} := Nat.sInf_mem hne
  refine ⟨hmem.1, hmem.2, ?_⟩
  intro x hx0 hlt
  by_contra hnot
  exact not_le_of_gt hlt (Nat.sInf_le ⟨hx0, hnot⟩)

private lemma next_spec (l : List ℕ) (h0 : 0 < l.getD 0 0) :
    0 < next l ∧ next l ∉ l ∧ 1 < Nat.gcd (next l) (l.getD 0 0 + unseen l) := by
  obtain ⟨B, hB⟩ := list_bound l
  have hu0 := (unseen_spec l).1
  let t := l.getD 0 0 + unseen l
  have ht : 1 < t := by omega
  change next l ∈ {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m t}
  apply Nat.sInf_mem
  have hbig : B < t * (B + 1) := by
    have := Nat.mul_le_mul_right (B + 1) (show 1 ≤ t from by omega)
    simp only [one_mul] at this
    omega
  have hm : 0 < t * (B + 1) := by omega
  exact ⟨t * (B + 1), hm, fun h => not_le_of_gt hbig (hB _ h),
    gcd_gt_one ht hm (dvd_mul_right t _) dvd_rfl⟩

private lemma terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private lemma terms_pos_head (k : ℕ) : 0 < (terms k).getD 0 0 := by
  induction k with
  | zero => decide
  | succ k ih => exact (next_spec (terms k) ih).1

private lemma terms_nodup (k : ℕ) : (terms k).Nodup := by
  induction k with
  | zero => decide
  | succ k ih => exact List.nodup_cons.mpr ⟨(next_spec _ (terms_pos_head k)).2.1, ih⟩

private lemma terms_pos {k x : ℕ} (hx : x ∈ terms k) : 0 < x := by
  induction k with
  | zero =>
    simp [terms] at hx
    omega
  | succ k ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (next_spec _ (terms_pos_head k)).1
    · exact ih hx

private noncomputable def f (i : ℕ) : ℕ := a (i + 1)

private lemma f_zero : f 0 = 1 := by
  simp [f, a, terms]

private lemma f_eq_getD {k i : ℕ} (hi : i ≤ k) :
    (terms k).reverse.getD i 0 = f i := by
  have stable (x y : ℕ) (hxy : x ≤ y) (hix : i ≤ x) :
      (terms y).reverse.getD i 0 = (terms x).reverse.getD i 0 := by
    induction y, hxy using Nat.le_induction with
    | base => rfl
    | succ y hxy ih =>
      rw [terms, List.reverse_cons, List.getD_append, ih]
      rw [List.length_reverse, terms_length]
      omega
  have hf : f i = (terms (i + 1)).reverse.getD i 0 := by simp [f, a]
  rw [hf]
  rcases le_total k (i + 1) with h | h
  · exact (stable k (i + 1) h hi).symm
  · exact stable (i + 1) k h (by omega)

private lemma mem_terms {k x : ℕ} : x ∈ terms k ↔ ∃ i ≤ k, f i = x := by
  rw [← List.mem_reverse, List.mem_iff_getElem]
  have hl : (terms k).reverse.length = k + 1 := by simp [terms_length]
  constructor
  · rintro ⟨i, hi, hix⟩
    refine ⟨i, by omega, ?_⟩
    rw [← f_eq_getD (k := k) (by omega : i ≤ k), List.getD_eq_getElem _ _ hi]
    exact hix
  · rintro ⟨i, hi, hix⟩
    have hi' : i < (terms k).reverse.length := by omega
    refine ⟨i, hi', ?_⟩
    rwa [← List.getD_eq_getElem _ 0 hi', f_eq_getD hi]

private lemma f_injective : Function.Injective f := by
  intro i j h
  let k := max i j
  have hi : i ≤ k := le_max_left i j
  have hj : j ≤ k := le_max_right i j
  have hi' : i < (terms k).reverse.length := by
    rw [List.length_reverse, terms_length]
    omega
  have hj' : j < (terms k).reverse.length := by
    rw [List.length_reverse, terms_length]
    omega
  have hn : (terms k).reverse.Nodup := List.nodup_reverse.mpr (terms_nodup k)
  apply (hn.getElem_inj_iff (hi := hi') (hj := hj')).mp
  rwa [← List.getD_eq_getElem _ 0 hi', ← List.getD_eq_getElem _ 0 hj',
    f_eq_getD hi, f_eq_getD hj]

private lemma f_pos (i : ℕ) : 0 < f i :=
  terms_pos (mem_terms.mpr ⟨i, le_rfl, rfl⟩ : f i ∈ terms i)

private lemma f_step (k : ℕ) : f (k + 1) = next (terms k) := by
  rw [← f_eq_getD (k := k + 1) le_rfl]
  rw [terms, List.reverse_cons, List.getD_append_right]
  · simp [terms_length]
  · simp [terms_length]

private lemma head_eq_f (k : ℕ) : (terms k).getD 0 0 = f k := by
  cases k with
  | zero => exact f_zero.symm
  | succ k => simp [terms, f_step]

private lemma f_gcd (k : ℕ) : 1 < Nat.gcd (f (k + 1)) (f k + unseen (terms k)) := by
  rw [f_step, ← head_eq_f]
  exact (next_spec _ (terms_pos_head k)).2.2

private lemma f_le (k m : ℕ) (hm : 0 < m) (hu : ∀ j, f j ≠ m)
    (hg : 1 < Nat.gcd m (f k + unseen (terms k))) : f (k + 1) ≤ m := by
  rw [f_step]
  apply Nat.sInf_le
  refine ⟨hm, fun h => ?_, by rwa [head_eq_f]⟩
  obtain ⟨j, _, hj⟩ := mem_terms.mp h
  exact hu j hj

private lemma small_values (m : ℕ) : ∃ N, ∀ i, f i ≤ m → i ≤ N := by
  have hf : (f ⁻¹' Set.Iic m).Finite :=
    (Set.finite_Iic m).preimage f_injective.injOn
  exact hf.bddAbove

private lemma prefix_bound (N : ℕ) : ∃ B, ∀ j ≤ N, f j ≤ B := by
  obtain ⟨B, hB⟩ := ((Set.finite_Iic N).image f).bddAbove
  exact ⟨B, fun j hj => hB ⟨j, hj, rfl⟩⟩

private lemma exists_mod_dvd (t x u : ℕ) (ht : Nat.Prime t) (htu : ¬ t ∣ u) :
    ∃ j < t, t ∣ x + (j + 1) * u := by
  have : Fact t.Prime := ⟨ht⟩
  have hu_ne : (u : ZMod t) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact htu
  let c : ZMod t := -(x : ZMod t) / (u : ZMod t) - 1
  refine ⟨c.val, ZMod.val_lt c, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]
  simp only [c, sub_add_cancel]
  rw [div_mul_cancel₀ _ hu_ne, add_neg_cancel]

private lemma f_surj {m : ℕ} (hm : 0 < m) : ∃ j, f j = m := by
  classical
  by_contra! hnot
  have hex : ∃ n : ℕ, 0 < n ∧ ∀ j, f j ≠ n := ⟨m, hm, hnot⟩
  let u := Nat.find hex
  have hu_pos : 0 < u := (Nat.find_spec hex).1
  have hu_miss : ∀ j, f j ≠ u := (Nat.find_spec hex).2
  have hu_ge2 : 2 ≤ u := by
    by_contra hlt
    have hu1 : u = 1 := by omega
    exact hu_miss 0 (hu1 ▸ f_zero)
  have hu_lt : ∀ x, 0 < x → x < u → ∃ j, f j = x := by
    intro x hx0 hxlt
    by_contra hxmiss
    exact Nat.find_min hex hxlt ⟨hx0, not_exists.mp hxmiss⟩
  have hK₀ : ∀ r : ℕ, ∃ K, ∀ x, 0 < x → x < r → x < u → ∃ j ≤ K, f j = x := by
    intro r
    induction r with
    | zero => exact ⟨0, by omega⟩
    | succ r ih =>
      obtain ⟨K, hK⟩ := ih
      by_cases hr0 : 0 < r
      · by_cases hru : r < u
        · obtain ⟨j, hj⟩ := hu_lt r hr0 hru
          refine ⟨max K j, ?_⟩
          intro x hx0 hxr hxu
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hxr) with h | rfl
          · obtain ⟨i, hi, hfx⟩ := hK x hx0 h hxu
            exact ⟨i, hi.trans (le_max_left _ _), hfx⟩
          · exact ⟨j, le_max_right _ _, hj⟩
        · exact ⟨K, fun x hx0 _ hxu => hK x hx0 (by omega) hxu⟩
      · exact ⟨0, fun x hx0 hxr _ => by omega⟩
  obtain ⟨K₀, hK₀_spec⟩ := hK₀ u
  have hunseen : ∀ k ≥ K₀, unseen (terms k) = u := by
    intro k hk
    apply le_antisymm
    · exact Nat.sInf_le ⟨hu_pos, fun h => by
        obtain ⟨j, _, hj⟩ := mem_terms.mp h
        exact hu_miss j hj⟩
    · by_contra hlt
      push Not at hlt
      obtain ⟨j, hj, hfj⟩ := hK₀_spec (unseen (terms k)) (unseen_spec _).1 hlt hlt
      exact (unseen_spec (terms k)).2.1 (mem_terms.mpr ⟨j, hj.trans hk, hfj⟩)
  have hgt_u : ∀ k ≥ K₀, u < f (k + 1) := by
    intro k hk
    have hnotin := (next_spec (terms k) (terms_pos_head k)).2.1
    rw [← f_step k] at hnotin
    have hge : u ≤ f (k + 1) := by
      by_contra hlt
      push Not at hlt
      obtain ⟨j, hj, hfj⟩ := hK₀_spec (f (k + 1)) (f_pos _) hlt hlt
      exact hnotin (mem_terms.mpr ⟨j, hj.trans hk, hfj⟩)
    exact lt_of_le_of_ne hge (fun h => hu_miss (k + 1) h.symm)
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : u ≠ 1)
  have hp_not_dvd : ∀ k ≥ K₀, ¬ p ∣ f k := by
    intro k hk hd
    have hdu : p ∣ f k + u := dvd_add hd hp_dvd
    have hle := f_le k u hu_pos hu_miss (by
      rw [hunseen k hk]
      exact gcd_gt_one hp_prime.one_lt hu_pos hp_dvd hdu)
    have hlt := hgt_u k hk
    omega
  obtain ⟨B₀, hB₀⟩ := prefix_bound K₀
  let B := max B₀ u
  have hmiss_mul : ∀ w, B < w → p ∣ w → ∀ j, f j ≠ w := by
    intro w hBw hpw j hfj
    by_cases hj : j ≤ K₀
    · have := hB₀ j hj
      omega
    · exact hp_not_dvd j (by omega) (hfj ▸ hpw)
  have hprime_shift : ∀ q, Nat.Prime q → ∃ Mq ≥ K₀, ∀ k ≥ Mq, ¬ q ∣ f k + u := by
    intro q hq
    let w := p * q * (B + 1)
    have hpw : p ∣ w := ⟨q * (B + 1), by ring⟩
    have hqw : q ∣ w := ⟨p * (B + 1), by ring⟩
    have hpq : 4 ≤ p * q := by
      have := hp_prime.two_le
      have := hq.two_le
      nlinarith
    have hBw : B < w := by
      dsimp [w]
      nlinarith
    have hw_pos : 0 < w := by omega
    have hw_miss : ∀ j, f j ≠ w := hmiss_mul w hBw hpw
    obtain ⟨N, hN⟩ := small_values w
    refine ⟨max K₀ N, le_max_left _ _, ?_⟩
    intro k hk hqd
    have hle := f_le k w hw_pos hw_miss (by
      rw [hunseen k (by omega)]
      exact gcd_gt_one hq.one_lt hw_pos hqw hqd)
    have := hN (k + 1) hle
    have := le_max_right K₀ N
    omega
  have hprime_bound : ∀ C : ℕ, ∃ M ≥ K₀, ∀ q ≤ C, Nat.Prime q → ∀ k ≥ M, ¬ q ∣ f k + u := by
    intro C
    induction C with
    | zero => exact ⟨K₀, le_rfl, fun q hq hqp => by have := hqp.two_le; omega⟩
    | succ C ih =>
      obtain ⟨M, hMK, hM⟩ := ih
      by_cases hC : Nat.Prime (C + 1)
      · obtain ⟨Mq, hMqK, hMq⟩ := hprime_shift (C + 1) hC
        refine ⟨max M Mq, hMK.trans (le_max_left _ _), ?_⟩
        intro q hq hqp k hk
        rcases Nat.lt_or_eq_of_le hq with h | rfl
        · exact hM q (by omega) hqp k (le_trans (le_max_left _ _) hk)
        · exact hMq k (le_trans (le_max_right _ _) hk)
      · exact ⟨M, hMK, fun q hq hqp k hk => hM q (by
          rcases Nat.lt_or_eq_of_le hq with h | rfl
          · omega
          · exact False.elim (hC hqp)) hqp k hk⟩
  by_cases h2u : 2 ∣ u
  · obtain ⟨t, ht_le, ht_prime⟩ := Nat.exists_infinite_primes (u + 1)
    have htu : ¬ t ∣ u := by
      intro htd
      have := Nat.le_of_dvd hu_pos htd
      omega
    have ht_ge3 : 3 ≤ t := by omega
    let B₂ := max B₀ 1
    have hmiss_even : ∀ r, max B₀ (2 * t) < r → ∀ j, f j ≠ 2 * r := by
      intro r hr j hfj
      by_cases hj : j ≤ K₀
      · have := hB₀ j hj
        omega
      · have he2 : ∀ k ≥ K₀, ¬ 2 ∣ f k := by
          intro k hk h2k
          have h2ku : 2 ∣ f k + u := dvd_add h2k h2u
          have hle := f_le k u hu_pos hu_miss (by
            rw [hunseen k hk]
            exact gcd_gt_one Nat.prime_two.one_lt hu_pos h2u h2ku)
          have := hgt_u k hk
          omega
        exact he2 j (by omega) (hfj ▸ dvd_mul_right 2 r)
    obtain ⟨M, hMK, hM⟩ := hprime_bound (max B₀ (2 * t))
    have hstep_prime : ∀ k ≥ M, Nat.Prime (f (k + 1)) ∧ f (k + 1) ∣ f k + u ∧
        (f (k + 1) = f k + u ∨ (2 * t + 1) * f (k + 1) ≤ f k + u) := by
      intro k hk
      have hg : 1 < Nat.gcd (f (k + 1)) (f k + unseen (terms k)) := f_gcd k
      rw [hunseen k (by omega)] at hg
      obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
      have hr1 : r ∣ f (k + 1) := hr_dvd.trans (Nat.gcd_dvd_left _ _)
      have hr2 : r ∣ f k + u := hr_dvd.trans (Nat.gcd_dvd_right _ _)
      have hr_gt : max B₀ (2 * t) < r := by
        by_contra hle
        push Not at hle
        exact hM r hle hr_prime k hk hr2
      have h2r_pos : 0 < 2 * r := by have := hr_prime.pos; omega
      have hle2r := f_le k (2 * r) h2r_pos (hmiss_even r hr_gt) (by
        rw [hunseen k (by omega)]
        exact gcd_gt_one hr_prime.one_lt h2r_pos (dvd_mul_left r 2) hr2)
      obtain ⟨c, hc⟩ := hr1
      have hc_pos : 0 < c := by
        by_contra hc0
        have := f_pos (k + 1)
        simp [Nat.le_zero.mp (by omega : c ≤ 0)] at hc
        omega
      have hc_le2 : c ≤ 2 := by
        rw [hc, mul_comm 2 r] at hle2r
        exact Nat.le_of_mul_le_mul_left hle2r hr_prime.pos
      have hc_ne2 : c ≠ 2 := by
        intro hc2
        have h2k : 2 ∣ f (k + 1) := ⟨r, by rw [hc, hc2, mul_comm]⟩
        have h2u_dvd : 2 ∣ f (k + 1) + u := dvd_add h2k h2u
        have hle := f_le (k + 1) u hu_pos hu_miss (by
          rw [hunseen (k + 1) (by omega)]
          exact gcd_gt_one Nat.prime_two.one_lt hu_pos h2u h2u_dvd)
        have := hgt_u (k + 1) (by omega)
        omega
      have hc1 : c = 1 := by omega
      have hfr : f (k + 1) = r := by simpa [hc1] using hc
      have hfdvd : f (k + 1) ∣ f k + u := hfr ▸ hr2
      refine ⟨hfr ▸ hr_prime, hfdvd, ?_⟩
      obtain ⟨q, hq⟩ := hfdvd
      by_cases hq1 : q = 1
      · left
        rw [hq, hq1, mul_one]
      · right
        have hq_gt1 : 1 < q := by
          by_contra hqle
          have hq0 : q = 0 := by omega
          simp [hq0] at hq
          have := f_pos k
          omega
        obtain ⟨s, hs_prime, hs_dvd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hq_gt1)
        have hs_gt : max B₀ (2 * t) < s := by
          by_contra hle
          push Not at hle
          exact hM s hle hs_prime k hk (hq ▸ dvd_mul_of_dvd_right hs_dvd _)
        have hsq : 2 * t + 1 ≤ q :=
          lt_of_le_of_lt (le_max_right _ _) hs_gt |>.trans_le
            (Nat.le_of_dvd (by omega) hs_dvd)
        calc (2 * t + 1) * f (k + 1) ≤ q * f (k + 1) := Nat.mul_le_mul_right _ hsq
          _ = f k + u := by rw [hq, mul_comm]
    let A₀ := max (f M) (2 * t * u)
    have hjump : ∀ k ≥ M, f k ≤ A₀ →
        ∃ s, 1 ≤ s ∧ s ≤ t - 1 ∧ f (k + s) ≤ A₀ ∧ ∀ i < s, f (k + i) ≤ A₀ + t * u := by
      intro k hk hfA
      have hex : ∃ j < t - 1, f (k + j + 1) ≠ f (k + j) + u := by
        by_contra hno
        push Not at hno
        have hadd : ∀ j ≤ t - 1, f (k + j) = f k + j * u := by
          intro j hj
          induction j with
          | zero => simp
          | succ j ih =>
            have hj' : j < t - 1 := by omega
            have h1 := hno j hj'
            rw [add_assoc] at h1
            rw [h1, ih (by omega)]
            ring
        obtain ⟨j₀, hj₀, htdvd⟩ := exists_mod_dvd t (f k) u ht_prime htu
        have hj₀' : j₀ ≤ t - 1 := by omega
        have hfeq : f (k + j₀) + u = f k + (j₀ + 1) * u := by
          rw [hadd j₀ hj₀']
          ring
        rw [← hfeq] at htdvd
        exact hM t (le_trans (by omega) (le_max_right B₀ (2 * t))) ht_prime (k + j₀) (by omega) htdvd
      let j := Nat.find hex
      have hj_lt : j < t - 1 := (Nat.find_spec hex).1
      have hj_ne : f (k + j + 1) ≠ f (k + j) + u := (Nat.find_spec hex).2
      have hmin : ∀ i < j, f (k + i + 1) = f (k + i) + u := by
        intro i hi
        by_contra hne
        exact Nat.find_min hex hi ⟨by omega, hne⟩
      have hadd_le : ∀ i ≤ j, f (k + i) = f k + i * u := by
        intro i hi
        induction i with
        | zero => simp
        | succ i ih =>
          have h1 := hmin i (by omega)
          rw [add_assoc] at h1
          rw [h1, ih (by omega)]
          ring
      refine ⟨j + 1, by omega, by omega, ?_, ?_⟩
      · have hcase := (hstep_prime (k + j) (by omega)).2.2
        rcases hcase with heq | hmul
        · exact False.elim (hj_ne heq)
        · have hkj : f (k + j) + u ≤ A₀ + (t - 1) * u := by
            rw [hadd_le j le_rfl]
            have h1 : j * u ≤ (t - 2) * u := Nat.mul_le_mul_right u (by omega)
            have h2 : (t - 2) * u + u = (t - 1) * u := by
              have : t - 1 = t - 2 + 1 := by omega
              rw [this, add_mul, one_mul]
            omega
          have h2A : A₀ + (t - 1) * u ≤ (2 * t + 1) * A₀ := by
            have htuA : (t - 1) * u ≤ A₀ := by
              have h1 : (t - 1) * u ≤ 2 * t * u := Nat.mul_le_mul_right u (by omega)
              exact h1.trans (le_max_right _ _)
            have h2t : 2 ≤ 2 * t + 1 := by omega
            nlinarith
          have hprod : (2 * t + 1) * f (k + (j + 1)) ≤ (2 * t + 1) * A₀ := by
            rw [← add_assoc]
            exact hmul.trans (hkj.trans h2A)
          exact Nat.le_of_mul_le_mul_left hprod (by omega)
      · intro i hi
        rw [hadd_le i (by omega)]
        have : i * u ≤ t * u := Nat.mul_le_mul_right u (by omega)
        omega
    have hbound_all : ∀ n : ℕ, f (M + n) ≤ A₀ + t * u := by
      intro n
      let S := (Finset.range (n + 1)).filter (fun d => f (M + d) ≤ A₀)
      have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), le_max_left _ _⟩
      let d₀ := S.max' ⟨0, h0S⟩
      have hd₀_mem : d₀ ∈ S := Finset.max'_mem S ⟨0, h0S⟩
      have hd₀_le : d₀ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hd₀_mem).1)
      have hd₀_f : f (M + d₀) ≤ A₀ := (Finset.mem_filter.mp hd₀_mem).2
      obtain ⟨s, hs1, hst, hsA, hsi⟩ := hjump (M + d₀) (by omega) hd₀_f
      have hns : n < d₀ + s := by
        by_contra hle
        push Not at hle
        have hmem : d₀ + s ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
          rw [add_assoc] at hsA
          exact hsA
        have := Finset.le_max' S (d₀ + s) hmem
        omega
      have hnd : n - d₀ < s := by omega
      have hfi := hsi (n - d₀) hnd
      rwa [add_assoc, Nat.add_sub_of_le hd₀_le] at hfi
    obtain ⟨N, hN⟩ := small_values (A₀ + t * u)
    have := hN (M + (N + 1)) (hbound_all (N + 1))
    omega
  · obtain ⟨M, hMK, hM⟩ := hprime_bound (max B 2)
    have heven : ∀ k ≥ M, 2 ∣ f k := by
      intro k hk
      have h2f : ¬ 2 ∣ f k + u := hM 2 (le_trans (by decide) (le_max_right B 2)) Nat.prime_two k hk
      omega
    obtain ⟨B₁, hB₁⟩ := prefix_bound M
    obtain ⟨M₁, hM₁K, hM₁⟩ := hprime_bound (max B₁ 2)
    have hk₁ : M ≤ max M M₁ := le_max_left _ _
    let k₁ := max M M₁
    have hk₁_M₁ : M₁ ≤ k₁ := le_max_right _ _
    have hg : 1 < Nat.gcd (f (k₁ + 1)) (f k₁ + unseen (terms k₁)) := f_gcd k₁
    rw [hunseen k₁ (by omega)] at hg
    obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
    have hr1 : r ∣ f (k₁ + 1) := hr_dvd.trans (Nat.gcd_dvd_left _ _)
    have hr2 : r ∣ f k₁ + u := hr_dvd.trans (Nat.gcd_dvd_right _ _)
    have hr_gt : max B₁ 2 < r := by
      by_contra hle
      push Not at hle
      exact hM₁ r hle hr_prime k₁ hk₁_M₁ hr2
    have hr_miss : ∀ j, f j ≠ r := by
      intro j hfj
      by_cases hj : j ≤ M
      · have := hB₁ j hj
        have := le_max_left B₁ 2
        omega
      · have he2 := heven j (by omega)
        rw [hfj] at he2
        have h2r : r = 2 := ((Nat.dvd_prime hr_prime).mp he2 |>.resolve_left (by decide)).symm
        have := le_max_right B₁ 2
        omega
    have hle_r := f_le k₁ r hr_prime.pos hr_miss (by
      rw [hunseen k₁ (by omega)]
      exact gcd_gt_one hr_prime.one_lt hr_prime.pos dvd_rfl hr2)
    have hge_r : r ≤ f (k₁ + 1) := Nat.le_of_dvd (f_pos _) hr1
    have hfr : f (k₁ + 1) = r := le_antisymm hle_r hge_r
    have he2 : 2 ∣ f (k₁ + 1) := heven (k₁ + 1) (by omega)
    rw [hfr] at he2
    have h2r : r = 2 := ((Nat.dvd_prime hr_prime).mp he2 |>.resolve_left (by decide)).symm
    have := le_max_right B₁ 2
    omega

end OMA.S_oeis_a353905

open OMA.S_oeis_a353905 in
theorem OMA.solution : type_of% @OMA.S_oeis_a353905.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by change 1 ≤ n at hn; omega⟩
    exact f_pos i
  · intro n hn m hm h
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by change 1 ≤ n at hn; omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by change 1 ≤ m at hm; omega⟩
    exact congrArg (· + 1) (f_injective h)
  · intro m hm
    obtain ⟨i, hi⟩ := f_surj (show 0 < m from hm)
    exact ⟨i + 1, Nat.succ_pos _, hi⟩
