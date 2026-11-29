import OMAStatements.S_oeis_a292618
import Mathlib

open OMA.S_oeis_a292618

lemma nth_step (a b k : ℕ) (ha : p k = a) (hb : b.Prime) (hab : a < b)
    (h : ∀ m, a < m → m < b → ¬ m.Prime) : p (k+1) = b := by
  unfold p at *
  have hm := Nat.nth_strictMono Nat.infinite_setOf_prime
  have h1 : a < Nat.nth Nat.Prime (k+1) := ha ▸ hm (Nat.lt_succ_self k)
  have h2 : Nat.nth Nat.Prime (k+1) ≤ b := by
    have e := Nat.nth_count hb
    rw [← e]
    apply hm.monotone
    apply Nat.succ_le_of_lt
    apply hm.lt_iff_lt.1
    rw [e, ha]
    exact hab
  by_contra hne
  exact h _ h1 (lt_of_le_of_ne h2 hne) (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _)

theorem OMA.solution : type_of% @OMA.S_oeis_a292618.main := by
  intro hD
  obtain ⟨o, ho⟩ : ∃ o : Fin 8 → ℕ, o = ![0,4,10,12,18,22,28,30] := ⟨_, rfl⟩
  have ho30 : ∀ i, o i ≤ 30 := by subst ho; decide
  have hm := Nat.nth_strictMono Nat.infinite_setOf_prime
  obtain ⟨q, hq, hq30, hinj⟩ : ∃ q : ℕ → ℕ, (∀ j, (q j).Prime) ∧ (∀ j, 30 < q j) ∧
      Function.Injective q :=
    ⟨fun j => Nat.nth Nat.Prime (j+31),
      fun j => Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _,
      fun j => lt_of_lt_of_le (by omega : 30 < j+31) (hm.id_le (j+31)),
      fun a b h => by have := hm.injective h; omega⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (Finset.range 31).filter (fun j => ∀ i, o i ≠ j) :=
    ⟨_, rfl⟩
  have hTm : ∀ j, j ∈ T ↔ j < 31 ∧ ∀ i, o i ≠ j := fun j => by
    rw [hT, Finset.mem_filter, Finset.mem_range]
  obtain ⟨r, hr⟩ := Nat.chineseRemainderOfFinset (fun j => q j - j) q T
    (fun j _ => (hq j).ne_zero)
    (fun i _ j _ hij => (Nat.coprime_primes (hq i) (hq j)).2 (fun h => hij (hinj h)))
  have hrj : ∀ j ∈ T, q j ∣ r + j := fun j hj => by
    have h1 := (hr j hj).add_right j
    have h2 := (hTm j).1 hj
    have h3 := hq30 j
    rw [Nat.sub_add_cancel (by omega : j ≤ q j)] at h1
    exact Nat.modEq_zero_iff_dvd.1 (h1.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl))
  obtain ⟨M, hMd⟩ : ∃ M, M = ∏ j ∈ T, q j := ⟨_, rfl⟩
  have hMpos : 0 < M := hMd ▸ Finset.prod_pos (fun j _ => (hq j).pos)
  have hinf := hD 8 (fun _ => (M:ℤ)) (fun i => ((r + o i : ℕ) : ℤ))
    (fun _ => by exact_mod_cast hMpos) (by
      intro s hs
      haveI := Fact.mk hs
      have hs' := Nat.prime_iff_prime_int.1 hs
      by_cases hM : s ∣ M
      · rw [hMd] at hM
        obtain ⟨j, hj, hsj⟩ := hs.prime.exists_mem_finset_dvd hM
        have hsq : s = q j := (Nat.prime_dvd_prime_iff_eq hs (hq j)).1 hsj
        refine ⟨0, fun h => ?_⟩
        obtain ⟨i, _, hi⟩ := hs'.exists_mem_finset_dvd h
        have hi' : (s:ℤ) ∣ (M:ℤ) * 0 + ((r + o i : ℕ):ℤ) := hi
        rw [mul_zero, zero_add] at hi'
        have h1 : s ∣ r + o i := Int.natCast_dvd_natCast.1 hi'
        have h2 : s ∣ r + j := by rw [hsq]; exact hrj j hj
        have h3 : (s:ℤ) ∣ (o i : ℤ) - j := by
          have e : (o i : ℤ) - j = ((r + o i : ℕ):ℤ) - ((r + j : ℕ):ℤ) := by push_cast; ring
          rw [e]
          exact dvd_sub (Int.natCast_dvd_natCast.2 h1) (Int.natCast_dvd_natCast.2 h2)
        have h5 := (hTm j).1 hj
        have h6 := hq30 j
        have h7 := ho30 i
        have h4 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h3 (by omega)
        exact h5.2 i (by omega)
      · have hz : ∃ z : ZMod s, ∀ i, z + (o i : ZMod s) ≠ 0 := by
          by_cases h : s < 11
          · have : ∃ x : ℕ, ∀ i, ¬ s ∣ x + o i := by
              have h2 := hs.two_le
              subst ho
              interval_cases s <;> first
                | exact ⟨1, by decide⟩
                | exact ⟨4, by decide⟩
                | norm_num at hs
            obtain ⟨x, hx⟩ := this
            refine ⟨x, fun i hi => hx i ?_⟩
            rw [← CharP.cast_eq_zero_iff (ZMod s) s, Nat.cast_add]
            exact hi
          · by_contra hc
            push_neg at hc
            have : Finset.univ ⊆ Finset.univ.image (fun i => -(o i : ZMod s)) := fun z _ => by
              obtain ⟨i, hi⟩ := hc z
              exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, (eq_neg_of_add_eq_zero_left hi).symm⟩
            have := (Finset.card_le_card this).trans Finset.card_image_le
            simp [ZMod.card] at this
            omega
        obtain ⟨z, hz⟩ := hz
        have hM' : (M : ZMod s) ≠ 0 := fun h => hM ((CharP.cast_eq_zero_iff (ZMod s) s M).1 h)
        obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ZMod s) = (z - r) * (M : ZMod s)⁻¹ :=
          ⟨_, ZMod.natCast_zmod_val _⟩
        refine ⟨n, fun h => ?_⟩
        obtain ⟨i, _, hi⟩ := hs'.exists_mem_finset_dvd h
        have hi' : (s:ℤ) ∣ (M:ℤ) * (n:ℤ) + ((r + o i : ℕ):ℤ) := hi
        rw [← CharP.intCast_eq_zero_iff (ZMod s) s] at hi'
        push_cast at hi'
        have e : (M : ZMod s) * ((z - r) * (M : ZMod s)⁻¹) = z - r := by
          rw [mul_left_comm, mul_inv_cancel₀ hM', mul_one]
        rw [hn, e] at hi'
        apply hz i
        rw [← hi']
        ring)
  refine Set.infinite_of_forall_exists_gt (fun N => ?_)
  obtain ⟨n, hn, hlt⟩ := hinf.exists_gt (N + ∑ j ∈ T, q j)
  obtain ⟨x, hx⟩ : ∃ x, x = M * n + r := ⟨_, rfl⟩
  have hnx : n ≤ M * n := Nat.le_mul_of_pos_left n hMpos
  have P : ∀ i, (x + o i).Prime := fun i => by
    have h1 : ((M:ℤ) * n + ((r + o i : ℕ):ℤ)).natAbs.Prime := (hn i).2
    have e : (M:ℤ) * n + ((r + o i : ℕ):ℤ) = ((x + o i : ℕ):ℤ) := by
      rw [hx]; push_cast; ring
    rw [e, Int.natAbs_natCast] at h1
    exact h1
  have hcomp : ∀ j < 31, (∀ i, o i ≠ j) → ¬ (x + j).Prime := fun j hj hne hpr => by
    have hjT := (hTm j).2 ⟨hj, hne⟩
    have h1 : q j ∣ x + j := by
      rw [hx, add_assoc]
      refine dvd_add (Dvd.dvd.mul_right ?_ _) (hrj j hjT)
      rw [hMd]
      exact Finset.dvd_prod_of_mem q hjT
    have h2 : q j ≤ ∑ j ∈ T, q j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hjT
    have h3 := (Nat.prime_dvd_prime_iff_eq (hq j) hpr).1 h1
    omega
  have nxt : ∀ k lo hi, p k = x + lo → (x + hi).Prime → lo < hi → hi ≤ 30 →
      (∀ i, o i ≤ lo ∨ hi ≤ o i) → p (k+1) = x + hi := by
    intro k lo hi h hpr hlh h30 hg
    refine nth_step _ _ _ h hpr (by omega) (fun m h1 h2 => ?_)
    obtain ⟨j, rfl⟩ : ∃ j, m = x + j := ⟨m - x, by omega⟩
    exact hcomp j (by omega) (fun i hi' => by have := hg i; omega)
  have P0 : (x + 0).Prime := by have := P 0; subst ho; exact this
  obtain ⟨k, h0⟩ : ∃ k, p k = x + 0 := ⟨_, Nat.nth_count P0⟩
  have e1 : p (k+1) = x + 4 := nxt k 0 4 h0 (by have := P 1; subst ho; exact this)
    (by omega) (by omega) (by subst ho; decide)
  have e2 : p (k+2) = x + 10 := nxt (k+1) 4 10 e1 (by have := P 2; subst ho; exact this)
    (by omega) (by omega) (by subst ho; decide)
  have e3 : p (k+3) = x + 12 := nxt (k+2) 10 12 e2 (by have := P 3; subst ho; exact this)
    (by omega) (by omega) (by subst ho; decide)
  have e4 : p (k+4) = x + 18 := nxt (k+3) 12 18 e3 (by have := P 4; subst ho; exact this)
    (by omega) (by omega) (by subst ho; decide)
  have e5 : p (k+5) = x + 22 := nxt (k+4) 18 22 e4 (by have := P 5; subst ho; exact this)
    (by omega) (by omega) (by subst ho; decide)
  have e6 : p (k+6) = x + 28 := nxt (k+5) 22 28 e5 (by have := P 6; subst ho; exact this)
    (by omega) (by omega) (by subst ho; decide)
  have e7 : p (k+7) = x + 30 := nxt (k+6) 28 30 e6 (by have := P 7; subst ho; exact this)
    (by omega) (by omega) (by subst ho; decide)
  refine ⟨x, show IsTerm x from ?_, by omega⟩
  unfold IsTerm
  refine ⟨k, by omega, ?_, ?_⟩
  · rw [h0, e2, e4, e6]; omega
  · rw [e1, e3, e5, e7]; omega
