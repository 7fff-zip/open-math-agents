import OMAStatements.S_oeis_a186311
import Mathlib

set_option maxRecDepth 8000 in
private theorem tuple : ∃ H S : Finset ℕ, H.card = 23 ∧
    (∀ h ∈ H, h < 100 ∧ ¬ 2 ∣ h ∧ ¬ 5 ∣ h) ∧
    (∀ q ∈ S, q.Prime ∧ q ≤ 100 ∧ ∃ r, ∀ h ∈ H, ¬ q ∣ 100 * r + h) ∧
    (∀ q : ℕ, q.Prime → q ≤ 23 → q ∈ S ∨ q = 2 ∨ q = 5) := by
  refine ⟨{1, 3, 9, 13, 21, 27, 31, 37, 39, 43, 49, 51, 57, 63, 67, 69, 73, 79, 81, 87, 91,
    93, 97}, {3, 7, 11, 13, 17, 19, 23}, by decide, by decide, ?_, ?_⟩
  · intro q hq
    fin_cases hq
    exacts [⟨by norm_num, by norm_num, 1, by decide⟩, ⟨by norm_num, by norm_num, 1, by decide⟩,
      ⟨by norm_num, by norm_num, 0, by decide⟩, ⟨by norm_num, by norm_num, 5, by decide⟩,
      ⟨by norm_num, by norm_num, 12, by decide⟩, ⟨by norm_num, by norm_num, 3, by decide⟩,
      ⟨by norm_num, by norm_num, 17, by decide⟩]
  · intro q hq h
    interval_cases q <;> first | decide | (norm_num at hq)

theorem OMA.solution : type_of% @OMA.S_oeis_a186311.main := by
  intro hD n _ hn
  obtain ⟨H0, S, hc, h0, hS, hsm⟩ := tuple
  obtain ⟨H, hH, rfl⟩ := Finset.exists_subset_card_eq (s := H0) (n := n) (by omega)
  obtain ⟨p, pp, pbig, pinj⟩ : ∃ p : ℕ → ℕ, (∀ j, (p j).Prime) ∧ (∀ j, 100 < p j) ∧
      Function.Injective p := by
    have pmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOf_prime
    refine ⟨fun j => Nat.nth Nat.Prime (j + 101), fun j => Nat.prime_nth_prime _,
      fun j => ?_, fun a b h => ?_⟩
    · have : j + 101 ≤ Nat.nth Nat.Prime (j + 101) := pmono.id_le _
      show 100 < Nat.nth Nat.Prime (j + 101)
      omega
    · have := pmono.injective h
      omega
  obtain ⟨J, hJ⟩ : ∃ J, J = Finset.range 100 \ H := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = S ∪ J.image p := ⟨_, rfl⟩
  have Tp : ∀ q ∈ T, q.Prime := by
    intro q hq
    rw [hT] at hq
    rcases Finset.mem_union.1 hq with hq | hq
    · exact (hS q hq).1
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hq
      exact pp j
  have key : ∀ q, ∃ r, q ∈ T → (q ≤ 100 → ∀ h ∈ H0, ¬ q ∣ 100 * r + h) ∧
      (∀ j ∈ J, q = p j → q ∣ 100 * r + j) := by
    intro q
    by_cases hq : q ∈ T
    swap
    · exact ⟨0, fun h => absurd h hq⟩
    rw [hT] at hq
    rcases Finset.mem_union.1 hq with hq | hq
    · obtain ⟨r, hr⟩ := (hS q hq).2.2
      refine ⟨r, fun _ => ⟨fun _ => hr, fun j _ e => ?_⟩⟩
      have := pbig j
      have := (hS q hq).2.1
      omega
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hq
      haveI := Fact.mk (pp i)
      haveI : NeZero (p i) := ⟨(pp i).ne_zero⟩
      have h100 : ((100 : ℕ) : ZMod (p i)) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff (ZMod (p i)) (p i)]
        intro h
        have := Nat.le_of_dvd (by norm_num) h
        have := pbig i
        omega
      refine ⟨(-(i : ZMod (p i)) / ((100 : ℕ) : ZMod (p i))).val,
        fun _ => ⟨fun h => absurd h (not_le.2 (pbig i)), fun j _ e => ?_⟩⟩
      rw [← pinj e, ← CharP.cast_eq_zero_iff (ZMod (p i)) (p i), Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_zmod_val, mul_div_cancel₀ _ h100, neg_add_cancel]
  choose a ha using key
  obtain ⟨k0, hk⟩ := Nat.chineseRemainderOfFinset a id T (fun q hq => (Tp q hq).ne_zero)
    (fun x hx y hy hxy => (Nat.coprime_primes (Tp x hx) (Tp y hy)).2 hxy)
  have tr : ∀ q ∈ T, ∀ h, (q ∣ 100 * k0 + h ↔ q ∣ 100 * a q + h) := fun q hq h =>
    Nat.ModEq.dvd_iff (((hk q hq).mul_left 100).add_right h) dvd_rfl
  have pmem : ∀ j ∈ J, p j ∈ T := fun j hj => by
    rw [hT]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem p hj)
  have hbig : ∀ j ∈ J, p j ∣ 100 * k0 + j := fun j hj =>
    (tr _ (pmem j hj) j).2 ((ha _ (pmem j hj)).2 j hj rfl)
  obtain ⟨M, hM⟩ : ∃ M, M = ∏ q ∈ T, q := ⟨_, rfl⟩
  have dvdM : ∀ q ∈ T, q ∣ M := fun q hq => by
    rw [hM]
    exact Finset.dvd_prod_of_mem (fun x => x) hq
  have Mpos : 0 < M := by
    rw [hM]
    exact Finset.prod_pos fun q hq => (Tp q hq).pos
  have adm : ∀ r : ℕ, r.Prime → ∃ t : ℕ, ∀ h ∈ H, ¬ r ∣ 100 * k0 + h + 100 * M * t := by
    intro r hr
    by_cases hrT : r ∈ T
    · refine ⟨0, fun h hh hd => ?_⟩
      rw [mul_zero, add_zero] at hd
      have hrU := hrT
      rw [hT] at hrU
      rcases Finset.mem_union.1 hrU with hrS | hrJ
      · exact (ha r hrT).1 (hS r hrS).2.1 h (hH hh) ((tr r hrT h).1 hd)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hrJ
        have h1 := (h0 h (hH hh)).1
        have hj' := hj
        rw [hJ] at hj'
        have h2 : j < 100 := Finset.mem_range.1 (Finset.mem_sdiff.1 hj').1
        have h3 : h ≠ j := fun e => (Finset.mem_sdiff.1 hj').2 (e ▸ hh)
        have h4 : h ≡ j [MOD p j] := Nat.ModEq.add_left_cancel' (100 * k0)
          ((Nat.modEq_zero_iff_dvd.2 hd).trans (Nat.modEq_zero_iff_dvd.2 (hbig j hj)).symm)
        have := pbig j
        exact h3 (h4.eq_of_lt_of_lt (by omega) (by omega))
    · by_cases h25 : r = 2 ∨ r = 5
      · refine ⟨0, fun h hh hd => ?_⟩
        rw [mul_zero, add_zero] at hd
        have h100 : r ∣ 100 * k0 :=
          Dvd.dvd.mul_right (by rcases h25 with rfl | rfl <;> norm_num) _
        have := (Nat.dvd_add_right h100).1 hd
        rcases h25 with rfl | rfl
        exacts [(h0 h (hH hh)).2.1 this, (h0 h (hH hh)).2.2 this]
      · have hr23 : 23 < r := by
          by_contra hcon
          rcases hsm r hr (by omega) with h | h
          · apply hrT
            rw [hT]
            exact Finset.mem_union_left _ h
          · exact h25 h
        haveI := Fact.mk hr
        haveI : NeZero r := ⟨hr.ne_zero⟩
        have hu : ((100 * M : ℕ) : ZMod r) ≠ 0 := by
          rw [Ne, CharP.cast_eq_zero_iff (ZMod r) r, hr.dvd_mul]
          rintro (h | h)
          · have h' : r ∣ 10 * 10 := h
            rcases hr.dvd_mul.1 h' with h | h <;>
              have := Nat.le_of_dvd (by norm_num) h <;> omega
          · rw [hM] at h
            obtain ⟨q, hq, hd⟩ := (Prime.dvd_finset_prod_iff hr.prime _).1 h
            exact hrT ((Nat.prime_dvd_prime_iff_eq hr (Tp q hq)).1 hd ▸ hq)
        obtain ⟨f, hf⟩ : ∃ f : ℕ → ZMod r, f = fun h =>
            -((100 * k0 + h : ℕ) : ZMod r) / ((100 * M : ℕ) : ZMod r) := ⟨_, rfl⟩
        obtain ⟨x, hx⟩ : ∃ x : ZMod r, x ∉ H.image f := by
          have hlt : (H.image f).card < Fintype.card (ZMod r) := by
            rw [ZMod.card]
            have := Finset.card_image_le (s := H) (f := f)
            have := Finset.card_le_card hH
            omega
          by_contra hall
          push_neg at hall
          rw [Finset.eq_univ_iff_forall.2 hall, Finset.card_univ] at hlt
          exact lt_irrefl _ hlt
        refine ⟨x.val, fun h hh hd => hx (Finset.mem_image.2 ⟨h, hh, ?_⟩)⟩
        rw [← CharP.cast_eq_zero_iff (ZMod r) r, Nat.cast_add, Nat.cast_mul (100 * M),
          ZMod.natCast_zmod_val] at hd
        simp only [hf]
        rw [div_eq_iff hu, neg_eq_iff_add_eq_zero]
        linear_combination hd
  obtain ⟨e⟩ : Nonempty (Fin H.card ≃ H) := ⟨H.equivFin.symm⟩
  have hinf := hD H.card (fun i => ((100 * k0 + (e i : ℕ) : ℕ) : ℤ)) (fun _ => 100 * M)
    (fun _ => Nat.mul_pos (by norm_num) Mpos) (fun r hr => by
      obtain ⟨t, ht⟩ := adm r hr
      refine ⟨t, fun hd => ?_⟩
      obtain ⟨i, _, hi⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff_prime_int.1 hr) _).1 hd
      exact ht _ (e i).2 (by exact_mod_cast hi))
  obtain ⟨t, ht, htpos⟩ := hinf.exists_gt 0
  have ht' : ∀ i, ∃ q : ℕ, q.Prime ∧
      ((100 * k0 + (e i : ℕ) : ℕ) : ℤ) + ((100 * M : ℕ) : ℤ) * (t : ℤ) = q := ht
  have hprime : ∀ h ∈ H, (100 * (k0 + M * t) + h).Prime := by
    intro h hh
    obtain ⟨q, hq, hqe⟩ := ht' (e.symm ⟨h, hh⟩)
    simp only [Equiv.apply_symm_apply] at hqe
    have h' : 100 * k0 + h + 100 * M * t = q := by exact_mod_cast hqe
    have : 100 * (k0 + M * t) + h = q := by
      rw [← h']
      ring
    rwa [this]
  refine ⟨k0 + M * t, ?_⟩
  have fin : (Finset.Icc (100 * (k0 + M * t)) (100 * (k0 + M * t) + 99)).filter Nat.Prime
      = H.image (fun h => 100 * (k0 + M * t) + h) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, hx⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      refine ⟨j, ?_, rfl⟩
      by_contra hj
      have hjJ : j ∈ J := by
        rw [hJ]
        exact Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (by omega), hj⟩
      have hd : p j ∣ 100 * (k0 + M * t) + j := by
        have : 100 * (k0 + M * t) + j = (100 * k0 + j) + M * (100 * t) := by ring
        rw [this]
        exact dvd_add (hbig j hjJ) (Dvd.dvd.mul_right (dvdM _ (pmem j hjJ)) _)
      have e1 := (Nat.prime_dvd_prime_iff_eq (pp j) hx).1 hd
      have e2 := Nat.le_of_dvd Mpos (dvdM _ (pmem j hjJ))
      have e3 : M ≤ M * t := Nat.le_mul_of_pos_right M htpos
      omega
    · rintro ⟨h, hh, rfl⟩
      have := (h0 h (hH hh)).1
      exact ⟨⟨by omega, by omega⟩, hprime h hh⟩
  unfold OMA.S_oeis_a186311.primesIn
  rw [fin]
  exact Finset.card_image_of_injective _ (add_right_injective _)
