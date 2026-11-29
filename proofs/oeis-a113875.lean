import OMAStatements.S_oeis_a113875
import Mathlib

open OMA.S_oeis_a113875

def A113Good (t : List ℕ) : Prop :=
  3 ∈ t ∧ (∀ x ∈ t, x ≤ t.getLast?.getD 0 ∧ x % 4 = 3) ∧
    (∀ x ∈ t, ∀ y ∈ t, x ≠ y → ((x + y) / 2).Prime)

lemma a113_key (hP : PrimeTuples) (t : List ℕ) (h : A113Good t) : (cand t).Nonempty := by
  obtain ⟨a, ha0, has⟩ : ∃ a : Fin (t.length + 1) → ℤ,
      a 0 = 3 ∧ ∀ i, a i.succ = (((t.get i + 3) / 2 : ℕ) : ℤ) :=
    ⟨Fin.cons 3 fun i => (((t.get i + 3) / 2 : ℕ) : ℤ), by simp, fun i => by simp⟩
  obtain ⟨b, hb0, hbs⟩ : ∃ b : Fin (t.length + 1) → ℕ, b 0 = 4 ∧ ∀ i : Fin t.length, b i.succ = 2 :=
    ⟨Fin.cons 4 fun _ => 2, by simp, fun i => by simp⟩
  have hinf : Set.Infinite {n : ℕ | ∀ i, Prime (a i + (b i : ℤ) * (n : ℤ))} := by
    refine hP _ a b (fun i => ?_) (fun q hq => ?_)
    · refine Fin.cases ?_ (fun j => ?_) i <;> simp [hb0, hbs]
    have hex : ∃ n : ℕ, ¬ (q : ℤ) ∣ 3 + 4 * (n : ℤ) ∧
        ∀ x ∈ t, ¬ (q : ℤ) ∣ (((x + 3) / 2 : ℕ) : ℤ) + 2 * (n : ℤ) := by
      by_cases hq2 : q = 2
      · subst hq2
        refine ⟨0, by omega, fun x hx => ?_⟩
        have := (h.2.1 x hx).2
        omega
      by_contra hcon
      push_neg at hcon
      obtain ⟨j, hj⟩ := hq.odd_of_ne_two hq2
      have claim : ∀ s : ℕ, 0 < s → s < q → ∃ x ∈ t, q ∣ x + s := by
        intro s hs hsq
        obtain ⟨n, hd⟩ : ∃ n : ℕ, (q : ℤ) ∣ 3 + 4 * (n : ℤ) - s := by
          obtain ⟨m, hm⟩ : ∃ m : ℕ, m + 3 = s + 3 * q := ⟨s + 3 * q - 3, by omega⟩
          have hm' : (m : ℤ) = s + 3 * q - 3 := by omega
          have hq' : (q : ℤ) = 2 * j + 1 := by exact_mod_cast hj
          refine ⟨(j + 1) ^ 2 * m, ((q : ℤ) + 2) * m + 3, ?_⟩
          push_cast
          rw [hm', hq']
          ring
        have hn : ¬ (q : ℤ) ∣ 3 + 4 * (n : ℤ) := by
          intro h1
          have h2 := dvd_sub h1 hd
          rw [sub_sub_cancel] at h2
          have := Nat.le_of_dvd hs (Int.natCast_dvd_natCast.mp h2)
          omega
        obtain ⟨x, hx, hxd⟩ := hcon n hn
        have h2 : (q : ℤ) ∣ ((x + s : ℕ) : ℤ) := by
          have e : ((x + s : ℕ) : ℤ) = 2 * ((((x + 3) / 2 : ℕ) : ℤ) + 2 * (n : ℤ))
              - (3 + 4 * (n : ℤ) - s) := by
            have := (h.2.1 x hx).2
            omega
          rw [e]
          exact dvd_sub (hxd.mul_left 2) hd
        exact ⟨x, hx, Int.natCast_dvd_natCast.mp h2⟩
      have claim2 : ∀ r ∈ Finset.Ico 1 q, ∃ x, x ∈ t ∧ q ∣ x + r ∧ x < 2 * q := by
        intro r hr
        rw [Finset.mem_Ico] at hr
        obtain ⟨x, hx, h1⟩ := claim r (by omega) (by omega)
        obtain ⟨y, hy, h2⟩ := claim (q - r) (by omega) (by omega)
        have h3 : q ∣ (x + y) + q := by
          have hrq : r + (q - r) = q := Nat.add_sub_cancel' (le_of_lt hr.2)
          have e : (x + r) + (y + (q - r)) = (x + y) + q := by
            rw [add_add_add_comm, hrq]
          rw [← e]
          exact Nat.dvd_add h1 h2
        have h4 : q ∣ x + y := (Nat.dvd_add_left (dvd_refl q)).mp h3
        have hne : x ≠ y := by
          rintro rfl
          have : q ∣ 2 * x := by rwa [two_mul]
          rcases (Nat.Prime.dvd_mul hq).mp this with h5 | h5
          · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h5)
          · have := Nat.le_of_dvd (by omega : 0 < r) ((Nat.dvd_add_right h5).mp h1)
            omega
        have hp := h.2.2 x hx y hy hne
        have hx4 := (h.2.1 x hx).2
        have hy4 := (h.2.1 y hy).2
        have h6 : q ∣ 2 * ((x + y) / 2) := by
          rwa [Nat.mul_div_cancel' (show 2 ∣ x + y by omega)]
        rcases (Nat.Prime.dvd_mul hq).mp h6 with h5 | h5
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h5) hq2
        · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp h5
          exact ⟨x, hx, h1, by omega⟩
      choose! f hf using claim2
      have hcard := Finset.card_le_card_of_injOn (fun r => f r / 4)
        (s := Finset.Ico 1 q) (t := Finset.range ((q - 1) / 2))
        (by
          intro r hr
          have hr' : r ∈ Finset.Ico 1 q := by simpa using hr
          have h1 := hf r hr'
          have h2 := (h.2.1 _ h1.1).2
          show f r / 4 ∈ Finset.range ((q - 1) / 2)
          rw [Finset.mem_range]
          omega)
        (by
          intro r hr s hs he
          have hr' : r ∈ Finset.Ico 1 q := by simpa using hr
          have hs' : s ∈ Finset.Ico 1 q := by simpa using hs
          have h1 := (h.2.1 _ (hf r hr').1).2
          have h2 := (h.2.1 _ (hf s hs').1).2
          have he' : f r / 4 = f s / 4 := he
          have e : f s = f r := by omega
          have d1 := (hf r hr').2.1
          have d2 := (hf s hs').2.1
          rw [e] at d2
          have hm : f r + r ≡ f r + s [MOD q] :=
            (Nat.modEq_zero_iff_dvd.mpr d1).trans (Nat.modEq_zero_iff_dvd.mpr d2).symm
          rw [Finset.mem_Ico] at hr' hs'
          exact (Nat.ModEq.add_left_cancel' (f r) hm).eq_of_lt_of_lt hr'.2 hs'.2)
      rw [Nat.card_Ico, Finset.card_range] at hcard
      have := hq.two_le
      omega
    obtain ⟨n, h0, h1⟩ := hex
    refine ⟨n, fun hd => ?_⟩
    obtain ⟨i, _, hi⟩ := ((Nat.prime_iff_prime_int.mp hq).dvd_finset_prod_iff _).mp hd
    revert hi
    refine Fin.cases ?_ (fun j => ?_) i
    · intro hi
      rw [ha0, hb0] at hi
      exact h0 (by exact_mod_cast hi)
    · intro hi
      rw [has, hbs] at hi
      exact h1 _ (List.get_mem _ _) (by exact_mod_cast hi)
  obtain ⟨n, hn, hlt⟩ := hinf.exists_gt (t.getLast?.getD 0)
  refine ⟨4 * n + 3, ?_, by omega, fun x hx => ?_⟩
  · have h0 := hn 0
    rw [ha0, hb0] at h0
    rw [Nat.prime_iff_prime_int]
    push_cast
    rw [add_comm]
    exact_mod_cast h0
  · have h4 := (h.2.1 x hx).2
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
    have h1 := hn i.succ
    rw [has, hbs] at h1
    refine ⟨by omega, ?_⟩
    rw [Nat.prime_iff_prime_int]
    convert h1 using 1
    omega

lemma a113_step (t : List ℕ) (p : ℕ) (h : A113Good t) (hp : p ∈ cand t) :
    A113Good (t ++ [p]) := by
  obtain ⟨_, hlt, hav⟩ := hp
  have h3 : 3 ≤ t.getLast?.getD 0 := (h.2.1 3 h.1).1
  have hp4 : p % 4 = 3 := by
    have ha := hav 3 h.1
    rcases ha.2.eq_two_or_odd with h2 | h2 <;> omega
  refine ⟨List.mem_append_left _ h.1, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · have e : (t ++ [p]).getLast?.getD 0 = p := by simp
    rw [e]
    rcases List.mem_append.mp hx with hx | hx
    · have := h.2.1 x hx
      exact ⟨by omega, this.2⟩
    · rw [List.mem_singleton] at hx
      subst hx
      exact ⟨le_rfl, hp4⟩
  · simp only [List.mem_append, List.mem_singleton] at hx hy
    rcases hx with hx | rfl <;> rcases hy with hy | rfl
    · exact h.2.2 x hx y hy hxy
    · exact (hav x hx).2
    · rw [add_comm]
      exact (hav y hy).2
    · exact absurd rfl hxy

theorem OMA.solution : type_of% @OMA.S_oeis_a113875.main := by
  intro hP N
  have hG : ∀ N, A113Good (tab N) := by
    intro N
    induction N with
    | zero => simp [A113Good, tab]
    | succ N ih => exact a113_step _ _ ih (Nat.sInf_mem (a113_key hP _ ih))
  exact a113_key hP _ (hG N)
