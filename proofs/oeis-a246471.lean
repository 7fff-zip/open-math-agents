import OMAStatements.S_oeis_a246471
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a246471.main := by
  intro hD n hn
  obtain ⟨h, hh⟩ : ∃ h : Fin n → ℕ, h = fun i => i.val * n.factorial := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = n * n.factorial := ⟨_, rfl⟩
  have hle : ∀ i, h i ≤ H := fun i => by
    rw [hh, hH]; exact Nat.mul_le_mul_right _ i.isLt.le
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℕ, q = fun j => Nat.nth Nat.Prime (j + H + n + 1) := ⟨_, rfl⟩
  have qp : ∀ j, (q j).Prime := fun j => by
    rw [hq]; exact Nat.prime_nth_prime _
  have qbig : ∀ j, j + H + n + 1 ≤ q j := fun j => by
    rw [hq]; exact (Nat.nth_strictMono Nat.infinite_setOf_prime).id_le _
  have qinj : Function.Injective q := fun i j e => by
    rw [hq] at e
    have := (Nat.nth_strictMono Nat.infinite_setOf_prime).injective e
    omega
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ,
      S = (Finset.range (H+1)).filter (fun j => ∀ i, j ≠ h i) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := Nat.chineseRemainderOfFinset (fun j => q j ^ 2 - j) (fun j => q j ^ 2) S
    (fun j _ => pow_ne_zero 2 (qp j).ne_zero)
    (fun i _ j _ hij => Nat.Coprime.pow 2 2
      ((Nat.coprime_primes (qp i) (qp j)).2 (fun e => hij (qinj e))))
  have hcj : ∀ j ∈ S, q j ^ 2 ∣ c + j := by
    intro j hj
    have hjq : j ≤ q j ^ 2 := by
      have h1 := qbig j
      have h2 : q j ≤ q j ^ 2 := Nat.le_self_pow two_ne_zero _
      omega
    have h3 : c + j ≡ q j ^ 2 - j + j [MOD q j ^ 2] := Nat.ModEq.add_right j (hc j hj)
    rw [Nat.sub_add_cancel hjq] at h3
    exact Nat.modEq_zero_iff_dvd.1 (h3.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl))
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ∏ j ∈ S, q j ^ 2 := ⟨_, rfl⟩
  have Mpos : 0 < M := by
    rw [hM]; exact Finset.prod_pos (fun j _ => pow_pos (qp j).pos 2)
  have adm : ∀ p : ℕ, p.Prime → ∃ t : ℕ, ¬ p ∣ ∏ i : Fin n, (M * t + (c + h i)) := by
    intro p pp
    haveI : Fact p.Prime := ⟨pp⟩
    haveI : NeZero p := ⟨pp.ne_zero⟩
    suffices ∃ t : ℕ, ∀ i, ¬ p ∣ M * t + (c + h i) by
      obtain ⟨t, ht⟩ := this
      refine ⟨t, fun hd => ?_⟩
      obtain ⟨i, _, hi⟩ := (Nat.prime_iff.1 pp).exists_mem_finset_dvd hd
      exact ht i hi
    by_cases hpq : ∃ j ∈ S, p = q j
    · obtain ⟨j, hj, rfl⟩ := hpq
      refine ⟨0, fun i hi => ?_⟩
      rw [mul_zero, zero_add] at hi
      have h1 : q j ∣ c + j := (dvd_pow_self _ two_ne_zero).trans (hcj j hj)
      have h2 : h i ≡ j [MOD q j] := Nat.ModEq.add_left_cancel' c
        ((Nat.modEq_zero_iff_dvd.2 hi).trans (Nat.modEq_zero_iff_dvd.2 h1).symm)
      have h3 := qbig j
      have h4 := hle i
      rw [hS, Finset.mem_filter, Finset.mem_range] at hj
      have h5 := hj.1
      have h6 : h i = j := Nat.ModEq.eq_of_lt_of_lt h2 (by omega) (by omega)
      exact hj.2 i h6.symm
    · have hpM : (M : ZMod p) ≠ 0 := by
        intro h0
        rw [CharP.cast_eq_zero_iff (ZMod p) p, hM] at h0
        obtain ⟨j, hj, hd⟩ := (Nat.prime_iff.1 pp).exists_mem_finset_dvd h0
        exact hpq ⟨j, hj, (Nat.prime_dvd_prime_iff_eq pp (qp j)).1 (pp.dvd_of_dvd_pow hd)⟩
      have hr : ∃ r : ZMod p, ∀ i, r + (h i : ZMod p) ≠ 0 := by
        by_cases hpn : p ≤ n
        · refine ⟨1, fun i => ?_⟩
          have h0 : (h i : ZMod p) = 0 := by
            rw [CharP.cast_eq_zero_iff (ZMod p) p, hh]
            exact Dvd.dvd.mul_left (Nat.dvd_factorial pp.pos hpn) _
          rw [h0, add_zero]; exact one_ne_zero
        · by_contra hcon
          have hsub : (Finset.univ : Finset (ZMod p)) ⊆
              Finset.univ.image (fun i => -(h i : ZMod p)) := by
            intro r _
            by_contra hr
            exact hcon ⟨r, fun i e => hr (Finset.mem_image.2
              ⟨i, Finset.mem_univ _, (eq_neg_of_add_eq_zero_left e).symm⟩)⟩
          have := (Finset.card_le_card hsub).trans Finset.card_image_le
          simp only [Finset.card_univ, Fintype.card_fin, ZMod.card] at this
          omega
      obtain ⟨r, hr⟩ := hr
      obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ZMod p) = (r - c) / M := ⟨_, ZMod.natCast_zmod_val _⟩
      refine ⟨t, fun i hi => hr i ?_⟩
      rw [← CharP.cast_eq_zero_iff (ZMod p) p, Nat.cast_add, Nat.cast_add, Nat.cast_mul, ht,
        mul_div_cancel₀ _ hpM] at hi
      rw [← hi]; ring
  obtain ⟨t, ht⟩ := (hD n (fun _ => M) (fun i => c + h i) (fun _ => Mpos) adm).nonempty
  change ∀ i, (M * t + (c + h i)).Prime at ht
  have key : ∀ m ∈ Finset.Icc (M*t+c) (M*t+c+H), Squarefree m → ∃ i, M*t+c + h i = m := by
    intro m hm hsq
    rw [Finset.mem_Icc] at hm
    by_contra hcon
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm.1
    have hj : j ∈ S := by
      rw [hS, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, fun i e => hcon ⟨i, by rw [e]⟩⟩
    have hd : q j ^ 2 ∣ M * t + c + j := by
      rw [add_assoc]
      refine dvd_add (Dvd.dvd.mul_right ?_ t) (hcj j hj)
      rw [hM]; exact Finset.dvd_prod_of_mem (fun j => q j ^ 2) hj
    rw [sq] at hd
    exact (qp j).ne_one (Nat.isUnit_iff.1 (hsq _ hd))
  unfold OMA.S_oeis_a246471.ConsecutiveSquarefreePrimes
  refine ⟨M*t+c, M*t+c+H, ?_, fun m hm hsq => ?_⟩
  · have himg : (Finset.Icc (M*t+c) (M*t+c+H)).filter Squarefree
        = Finset.univ.image (fun i => M*t+c + h i) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · exact fun hm => key m hm.1 hm.2
      · rintro ⟨i, rfl⟩
        have := hle i
        refine ⟨Finset.mem_Icc.2 (by omega), ?_⟩
        rw [add_assoc]; exact (ht i).squarefree
    rw [himg, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i k e
    rw [hh] at e
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right n.factorial_pos (Nat.add_left_cancel e))
  · obtain ⟨i, rfl⟩ := key m hm hsq
    rw [add_assoc]; exact ht i
