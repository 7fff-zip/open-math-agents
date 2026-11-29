import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R1

/-!
# Two residual cases for the repeated odd prime

The forest and abundancy estimates from the Antigravity draft bound all
candidates with odd binary exponent, no simple supplier of three, or a
supplier of three at least 41. The remaining candidates have an even
binary exponent and one of four possible suppliers of three. Splitting
by the binary exponent modulo four leaves a seed-supplied five in the
first case and an even repeated-prime exponent in the second case.

Credit: @Payday1sNTtomorr0wX
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R1_H1_R1

open scoped BigOperators

section Helpers

theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hcp : (2 : ℚ) * c ≤ p + 1 := by exact_mod_cast hp
  have hp2 : (3 : ℚ) ≤ p := by linarith
  have hc1 : (0 : ℚ) < c - 1 := by linarith
  have hp1 : (0 : ℚ) < p - 1 := by linarith
  have hcc : (0 : ℚ) < c * (p - 1) := by positivity
  have lhs_eq : (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) =
      ((c + 1) * (p + 1)) / (c * (p - 1)) := by
    field_simp
  rw [lhs_eq, div_le_div_iff₀ hcc hc1]
  nlinarith

theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℚ) < p := by linarith
  have hp1 : (0 : ℚ) < p - 1 := by linarith
  rw [show (1 : ℚ) + 1 / (p : ℚ) = ((p : ℚ) + 1) / p by field_simp]
  rw [div_le_div_iff₀ hp0 hp1]
  nlinarith

theorem step_ge {c t p : ℕ} {x y : ℚ} (ht : 2 ≤ t) (hpt : t ≤ p)
    (h1 : y ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h2 : (1 + 1 / (c : ℚ)) * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ≤ x) (hc : 0 < c) :
    (1 + 1 / (c : ℚ)) * y ≤ x := by
  have h0 : (0 : ℚ) ≤ 1 + 1 / (c : ℚ) := by positivity
  exact (mul_le_mul_of_nonneg_left (h1.trans (B_anti ht hpt)) h0).trans h2

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2 * q + 1 ≤ q') →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (2 * q + 1) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) * ((((2 * q + 1 : ℕ) : ℚ) + 1) / (((2 * q + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((q : ℚ) + 1) / ((q : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

theorem q_leaf_bound_aux {q : ℕ} (hq : 5 ≤ q) :
    ∀ (d k : ℕ) (L : Finset ℕ), 1 ≤ k →
      (∀ p ∈ L, ∃ e ≥ 1, p + 1 = 2 ^ e * q ^ (p + 1).factorization q) →
      (∀ p ∈ L, k ≤ (p + 1).factorization q ∧ (p + 1).factorization q < k + d) →
      ∏ p ∈ L, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
        ((q : ℚ) ^ k) / ((q : ℚ) ^ k - 4) := by
  intro d
  induction d with
  | zero =>
    intro k L hk _ hrange
    have hL : L = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
      have := hrange p hp
      omega
    rw [hL, Finset.prod_empty]
    have hqk : (5 : ℚ) ≤ (q : ℚ) ^ k := by
      have hq' : (5 : ℚ) ≤ q := by exact_mod_cast hq
      calc (5 : ℚ) ≤ q := hq'
        _ = (q : ℚ) ^ 1 := (pow_one _).symm
        _ ≤ (q : ℚ) ^ k := pow_le_pow_right₀ (by linarith) hk
    rw [le_div_iff₀ (by linarith)]
    linarith
  | succ d ih =>
    intro k L hk hform hrange
    let L0 := L.filter (fun p => (p + 1).factorization q = k)
    let L1 := L.filter (fun p => (p + 1).factorization q ≠ k)
    have hsplit : L = L0 ∪ L1 := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, L0, L1]
      tauto
    have hdisj : Disjoint L0 L1 := by
      rw [Finset.disjoint_left]
      intro p hp0 hp1
      exact (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp0).2
    have hL0 : ∏ p ∈ L0, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
        ((q : ℚ) ^ k) / ((q : ℚ) ^ k - 2) := by
      have h5qk : 5 ≤ q ^ k := by
        have h1 : q ^ 1 ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk
        rw [pow_one] at h1
        exact hq.trans h1
      have ha4 : 4 ≤ 2 * q ^ k - 1 := by omega
      have htb := tail_bound L0.card L0 (2 * q ^ k - 1) rfl ha4
        (fun p hp => by
          obtain ⟨hpL, hvp⟩ := Finset.mem_filter.mp hp
          obtain ⟨e, he1, heq⟩ := hform p hpL
          rw [hvp] at heq
          have h2e : 2 ≤ 2 ^ e := by
            calc 2 = 2 ^ 1 := (pow_one 2).symm
              _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he1
          have : 2 * q ^ k ≤ 2 ^ e * q ^ k := Nat.mul_le_mul_right _ h2e
          omega)
        (fun p hp p' hp' hlt => by
          obtain ⟨hpL, hvp⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp'L, hvp'⟩ := Finset.mem_filter.mp hp'
          obtain ⟨e, _, heq⟩ := hform p hpL
          obtain ⟨e', _, heq'⟩ := hform p' hp'L
          rw [hvp] at heq
          rw [hvp'] at heq'
          have hqk_pos : 0 < q ^ k := pow_pos (by omega) k
          have hpow : 2 ^ e < 2 ^ e' := by nlinarith
          have hee' : e < e' := by
            by_contra hcon
            have : 2 ^ e' ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          have h2le : 2 * 2 ^ e ≤ 2 ^ e' := by
            rw [← pow_succ']
            exact Nat.pow_le_pow_right (by norm_num) hee'
          have : 2 * (p + 1) ≤ p' + 1 := by
            calc 2 * (p + 1) = 2 * (2 ^ e * q ^ k) := by rw [heq]
              _ = (2 * 2 ^ e) * q ^ k := by ring
              _ ≤ 2 ^ e' * q ^ k := Nat.mul_le_mul_right _ h2le
              _ = p' + 1 := heq'.symm
          omega)
      refine htb.trans ?_
      have hcast : ((2 * q ^ k - 1 : ℕ) : ℚ) = 2 * (q : ℚ) ^ k - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hcast]
      have hqk5 : (5 : ℚ) ≤ (q : ℚ) ^ k := by exact_mod_cast h5qk
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hL1 := ih (k + 1) L1 (by omega)
      (fun p hp => hform p (Finset.mem_filter.mp hp).1)
      (fun p hp => by
        obtain ⟨hpL, hne⟩ := Finset.mem_filter.mp hp
        have hr := hrange p hpL
        omega)
    have h5qk : 5 ≤ q ^ k := by
      have h1 : q ^ 1 ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk
      rw [pow_one] at h1
      exact hq.trans h1
    have h0 : 0 ≤ ∏ p ∈ L0, (((p : ℚ) + 1) / ((p : ℚ) - 1)) := by
      refine Finset.prod_nonneg fun p hp => ?_
      obtain ⟨hpL, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨e, he1, heq⟩ := hform p hpL
      have h2e : 2 ≤ 2 ^ e := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he1
      have hqk : 5 ≤ q ^ (p + 1).factorization q :=
        h5qk.trans (Nat.pow_le_pow_right (by omega : 1 ≤ q) (hrange p hpL).1)
      have hp2 : 2 ≤ p := by nlinarith
      have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp2
      exact div_nonneg (by linarith) (by linarith)
    have hL1_nonneg : 0 ≤ ∏ p ∈ L1, (((p : ℚ) + 1) / ((p : ℚ) - 1)) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hpL := (Finset.mem_filter.mp hp).1
      obtain ⟨e, he1, heq⟩ := hform p hpL
      have h2e : 2 ≤ 2 ^ e := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he1
      have hqk : 5 ≤ q ^ (p + 1).factorization q :=
        h5qk.trans (Nat.pow_le_pow_right (by omega : 1 ≤ q) (hrange p hpL).1)
      have hp2 : 2 ≤ p := by nlinarith
      have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp2
      exact div_nonneg (by linarith) (by linarith)
    rw [hsplit, Finset.prod_union hdisj]
    have hq' : (5 : ℚ) ≤ q := by exact_mod_cast hq
    have hqk5 : (5 : ℚ) ≤ (q : ℚ) ^ k := by exact_mod_cast h5qk
    have hmul := mul_le_mul hL0 hL1 hL1_nonneg (div_nonneg (by linarith) (by linarith))
    refine hmul.trans ?_
    set m : ℚ := (q : ℚ) ^ k
    have hqk1 : (q : ℚ) ^ (k + 1) = m * q := pow_succ _ _
    have hmq_ge : 25 ≤ m * q := by nlinarith
    have hm2_pos : 0 < m - 2 := by linarith
    have hmq4_pos : 0 < m * (q : ℚ) - 4 := by linarith
    have hm4_pos : 0 < m - 4 := by linarith
    have hden_pos : 0 < (m - 2) * (m * (q : ℚ) - 4) := mul_pos hm2_pos hmq4_pos
    rw [hqk1, div_mul_div_comm, div_le_div_iff₀ hden_pos hm4_pos]
    have hcore : 0 ≤ 2 * m * (q : ℚ) - 4 * m + 8 := by nlinarith
    have hm0 : 0 ≤ m := by linarith
    have hprod_nonneg : 0 ≤ m * (2 * m * (q : ℚ) - 4 * m + 8) := mul_nonneg hm0 hcore
    linarith

theorem q_leaf_bound {q : ℕ} (hq_prime : q.Prime) (hq : 5 ≤ q) (L : Finset ℕ)
    (hL : ∀ p ∈ L, ∃ e ≥ 1, ∃ v ≥ 1, p + 1 = 2 ^ e * q ^ v) :
    ∏ p ∈ L, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ (q : ℚ) / ((q : ℚ) - 4) := by
  have hq2 : q ≠ 2 := by omega
  have hval : ∀ p ∈ L, ∃ e ≥ 1, 1 ≤ (p + 1).factorization q ∧
      p + 1 = 2 ^ e * q ^ (p + 1).factorization q := by
    intro p hp
    obtain ⟨e, he1, v, hv1, heq⟩ := hL p hp
    have h2e : (2 : ℕ) ^ e ≠ 0 := pow_ne_zero _ two_ne_zero
    have hqv : q ^ v ≠ 0 := pow_ne_zero _ hq_prime.ne_zero
    have hv_eq : (p + 1).factorization q = v := by
      rw [heq, Nat.factorization_mul h2e hqv, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, hq_prime.factorization_pow,
        Finsupp.single_eq_of_ne hq2, Finsupp.single_eq_same, zero_add]
    exact ⟨e, he1, hv_eq ▸ hv1, hv_eq ▸ heq⟩
  let d := L.sup (fun p => (p + 1).factorization q) + 1
  have hbd := q_leaf_bound_aux hq d 1 L le_rfl
    (fun p hp => by obtain ⟨e, he1, _, heq⟩ := hval p hp; exact ⟨e, he1, heq⟩)
    (fun p hp => ⟨by obtain ⟨_, _, hv1, _⟩ := hval p hp; exact hv1,
      Nat.lt_of_le_of_lt (Finset.le_sup (f := fun p => (p + 1).factorization q) hp)
        (by omega)⟩)
  simpa using hbd

theorem exists_child_ne_q (q : ℕ) (hq : q.Prime) (_hq2 : q ≠ 2) :
    ∃ g : ℕ → ℕ, ∀ p : ℕ,
      g p ∣ p + 1 ∧
      (g p = 1 → ∃ e v, p + 1 = 2 ^ e * q ^ v) ∧
      (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ q) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ q → c ∣ p + 1 → g p ≤ c) := by
  refine ⟨fun p =>
    let o := (p + 1) / 2 ^ (p + 1).factorization 2
    let m := o / q ^ o.factorization q
    Nat.minFac m, fun p => ?_⟩
  dsimp only
  set N := p + 1
  set e := N.factorization 2
  set o := N / 2 ^ e
  set v := o.factorization q
  set m := o / q ^ v
  have hN0 : N ≠ 0 := by omega
  have hmul2 : 2 ^ e * o = N := Nat.ordProj_mul_ordCompl_eq_self N 2
  have ho0 : o ≠ 0 := fun h => by rw [h, mul_zero] at hmul2; exact hN0 hmul2.symm
  have hmulq : q ^ v * m = o := Nat.ordProj_mul_ordCompl_eq_self o q
  have hm0 : m ≠ 0 := fun h => by rw [h, mul_zero] at hmulq; exact ho0 hmulq.symm
  have hmo : m ∣ o := Dvd.intro_left _ hmulq
  have hoN : o ∣ N := Dvd.intro_left _ hmul2
  have hmN : m ∣ N := hmo.trans hoN
  have hod2 : ¬ 2 ∣ o := Nat.not_dvd_ordCompl Nat.prime_two hN0
  have hmq : ¬ q ∣ m := Nat.not_dvd_ordCompl hq ho0
  have hm2 : ¬ 2 ∣ m := fun h => hod2 (h.trans hmo)
  refine ⟨(Nat.minFac_dvd m).trans hmN, ?_, ?_, ?_⟩
  · intro hm1
    have hmeq1 : m = 1 := Nat.minFac_eq_one_iff.mp hm1
    refine ⟨e, v, ?_⟩
    rw [← hmul2, ← hmulq, hmeq1, mul_one]
  · intro hmne1
    have hm_ne : m ≠ 1 := fun h => hmne1 (Nat.minFac_eq_one_iff.mpr h)
    have hpr : (Nat.minFac m).Prime := Nat.minFac_prime hm_ne
    have hdvd : Nat.minFac m ∣ m := Nat.minFac_dvd m
    refine ⟨hpr, fun h2 => hm2 (h2 ▸ hdvd), fun hqeq => hmq (hqeq ▸ hdvd)⟩
  · intro c hc hc2 hcq hcN
    apply Nat.minFac_le_of_dvd hc.two_le
    have hcop2 : Nat.Coprime (2 ^ e) c :=
      ((Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)).pow_left e
    have hco : c ∣ o := by
      rw [← hmul2] at hcN
      exact hcop2.symm.dvd_of_dvd_mul_left (mul_comm (2 ^ e) o ▸ hcN)
    have hcopq : Nat.Coprime (q ^ v) c :=
      ((Nat.coprime_primes hq hc).mpr (Ne.symm hcq)).pow_left v
    rw [← hmulq] at hco
    exact hcopq.symm.dvd_of_dvd_mul_left (mul_comm (q ^ v) m ▸ hco)

private theorem composite_witness {n d : ℕ} (hd1 : 1 < d) (hdn : d < n) (hdvd : d ∣ n) :
    ¬ n.Prime := by
  intro hnp
  rcases hnp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

theorem mersenne_small_524287 {p k : ℕ} (hp : p.Prime) (hk : p + 1 = 2 ^ k)
    (hlt : p < 2 ^ 31 - 1) :
    p = 3 ∨ p = 7 ∨ p = 31 ∨ p = 127 ∨ p = 8191 ∨ p = 131071 ∨ p = 524287 := by
  have hk31 : k < 31 := by
    by_contra hcon
    have : 2 ^ 31 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk
  · norm_num at hp
  · norm_num at hp
  · left; rfl
  · right; left; rfl
  · exact absurd hp (composite_witness (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · right; right; left; rfl
  · exact absurd hp (composite_witness (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · right; right; right; left; rfl
  · exact absurd hp (composite_witness (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (composite_witness (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (composite_witness (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (composite_witness (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (composite_witness (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · right; right; right; right; left; rfl
  · exact absurd hp (composite_witness (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (composite_witness (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (composite_witness (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · right; right; right; right; right; left; rfl
  · exact absurd hp (composite_witness (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · right; right; right; right; right; right; rfl
  · exact absurd hp (composite_witness (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (composite_witness (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (composite_witness (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (composite_witness (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (composite_witness (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (composite_witness (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (composite_witness (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (composite_witness (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (composite_witness (d := 3) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (composite_witness (d := 233) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (composite_witness (d := 3) (by norm_num) (by norm_num) (by norm_num))

end Helpers

section Balance

theorem balance_of_H1 {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRq : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) = {q})
    (ha4 : 4 ≤ n.factorization 2) (hq_prime : q.Prime) (hq2 : q ≠ 2) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let a := n.factorization 2
    let k := n.factorization q
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
    (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (p + 1) =
      2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p := by
  intro S a k
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hsum
  have h2_mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hnpos.ne').mpr (by omega),
      hnpos.ne'⟩
  have hq_mem : q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
    rw [hRq]; exact Finset.mem_singleton_self q
  have hq_pf : q ∈ n.primeFactors := (Finset.mem_filter.mp hq_mem).1
  have hS_prop : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q := by
    intro p hp
    obtain ⟨hp_pf, hp2, hp1⟩ := Finset.mem_filter.mp hp
    have hq_ne1 : n.factorization q ≠ 1 := (Finset.mem_filter.mp hq_mem).2.2
    refine ⟨Nat.prime_of_mem_primeFactors hp_pf, hp2, fun heq => ?_⟩
    subst heq
    exact hq_ne1 hp1
  have hpart : n.primeFactors = insert 2 (insert q S) := by
    ext p
    simp only [Finset.mem_insert, S, Finset.mem_filter]
    constructor
    · intro hp
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · by_cases hp1 : n.factorization p = 1
        · exact Or.inr (Or.inr ⟨hp, hp2, hp1⟩)
        · have hpR : p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) :=
            Finset.mem_filter.mpr ⟨hp, hp2, hp1⟩
          rw [hRq, Finset.mem_singleton] at hpR
          exact Or.inr (Or.inl hpR)
    · rintro (rfl | rfl | ⟨hp, -, -⟩)
      · exact h2_mem
      · exact hq_pf
      · exact hp
  have h2_not : 2 ∉ insert q S := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hq2.symm, fun h => (hS_prop 2 h).2.1 rfl⟩
  have hq_not : q ∉ S := fun h => (hS_prop q h).2.2 rfl
  have hprod_n : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hnpos.ne'
  have hsum_lhs : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (p + 1) := by
    rw [hpart, Finset.prod_insert h2_not, Finset.prod_insert hq_not]
    have hS_fac : ∏ p ∈ S, (1 + p ^ n.factorization p) = ∏ p ∈ S, (p + 1) :=
      Finset.prod_congr rfl fun p hp => by
        rw [(Finset.mem_filter.mp hp).2.2, pow_one, add_comm]
    rw [hS_fac, add_comm 1 (2 ^ a), mul_assoc]
  have hprod_rhs : 2 * n = 2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p := by
    rw [← hprod_n, hpart, Finset.prod_insert h2_not, Finset.prod_insert hq_not]
    have hS_fac : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p :=
      Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    rw [hS_fac, pow_succ']
    ring
  rw [hsum_lhs, hprod_rhs] at hsum
  exact ⟨hS_prop, hsum⟩

theorem facts_S {a k q : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hq : q.Prime) (_hq2 : q ≠ 2)
    (E : (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (p + 1) =
      2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ q → ∀ p ∈ S, c ∣ p + 1 → c ∈ S) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ q → c ∣ 2 ^ a + 1 → c ∈ S) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ q → ∀ p ∈ S, ∀ p' ∈ S, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ q → c ∣ 2 ^ a + 1 → ∀ p ∈ S, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ q → c ∣ 1 + q ^ k → ∀ p ∈ S, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ q → ¬ c * c ∣ 2 ^ a + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ q → ∀ p ∈ S, ¬ c * c ∣ p + 1) := by
  have hmem : ∀ {c : ℕ}, c.Prime → c ≠ 2 → c ≠ q →
      c ∣ (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (p + 1) → c ∈ S := by
    intro c hc hc2 hcq hd
    rw [E] at hd
    rcases (Nat.Prime.dvd_mul hc).mp hd with hd1 | hd2
    · rcases (Nat.Prime.dvd_mul hc).mp hd1 with h2 | hqk
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2)) hc2
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hc hq).mp (hc.dvd_of_dvd_pow hqk)) hcq
    · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd2
      rwa [(Nat.prime_dvd_prime_iff_eq hc (hS p hp).1).mp hcp]
  have hsq : ∀ {c : ℕ}, c.Prime → c ≠ 2 → c ≠ q →
      ¬ c * c ∣ (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (p + 1) := by
    intro c hc hc2 hcq hd
    have hcS := hmem hc hc2 hcq ((dvd_mul_right c c).trans hd)
    rw [E, ← Finset.mul_prod_erase S (fun p => p) hcS] at hd
    rw [show 2 ^ (a + 1) * q ^ k * (c * ∏ p ∈ S.erase c, p) =
        c * (2 ^ (a + 1) * q ^ k * ∏ p ∈ S.erase c, p) by ring] at hd
    have h1 : c ∣ 2 ^ (a + 1) * q ^ k * ∏ p ∈ S.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
    rcases (Nat.Prime.dvd_mul hc).mp h1 with hd1 | hd2
    · rcases (Nat.Prime.dvd_mul hc).mp hd1 with h2 | hqk
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2)) hc2
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hc hq).mp (hc.dvd_of_dvd_pow hqk)) hcq
    · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd2
      have := (Nat.prime_dvd_prime_iff_eq hc (hS p (Finset.mem_of_mem_erase hp)).1).mp hcp
      exact (Finset.ne_of_mem_erase hp) this.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcq p hp hcp
    exact hmem hc hc2 hcq
      (dvd_mul_of_dvd_right (Dvd.dvd.trans hcp (Finset.dvd_prod_of_mem (fun x : ℕ => x + 1) hp)) _)
  · intro c hc hc2 hcq hca
    exact hmem hc hc2 hcq (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hca _) _)
  · intro c hc hc2 hcq p hp p' hp' hcp hcp'
    by_contra hne
    have hmul : c * c ∣ ∏ x ∈ S, (x + 1) := by
      have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ S, (x + 1) := by
        rw [← Finset.mul_prod_erase S _ hp]
        exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hne, hp'⟩))
      exact (mul_dvd_mul hcp hcp').trans h1
    exact hsq hc hc2 hcq (dvd_mul_of_dvd_right hmul _)
  · intro c hc hc2 hcq hca p hp hcp
    exact hsq hc hc2 hcq (by
      calc c * c ∣ (2 ^ a + 1) * (p + 1) := mul_dvd_mul hca hcp
        _ ∣ (2 ^ a + 1) * ∏ x ∈ S, (x + 1) := mul_dvd_mul_left _ (Finset.dvd_prod_of_mem _ hp)
        _ ∣ (2 ^ a + 1) * (1 + q ^ k) * ∏ x ∈ S, (x + 1) := by
          rw [mul_right_comm]; exact dvd_mul_right _ _)
  · intro c hc hc2 hcq hck p hp hcp
    exact hsq hc hc2 hcq (by
      calc c * c ∣ (1 + q ^ k) * (p + 1) := mul_dvd_mul hck hcp
        _ ∣ (1 + q ^ k) * ∏ x ∈ S, (x + 1) := mul_dvd_mul_left _ (Finset.dvd_prod_of_mem _ hp)
        _ ∣ (2 ^ a + 1) * (1 + q ^ k) * ∏ x ∈ S, (x + 1) := by
          rw [mul_assoc]; exact dvd_mul_left _ _)
  · intro c hc hc2 hcq hca
    exact hsq hc hc2 hcq (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hca _) _)
  · intro c hc hc2 hcq p hp hcp
    exact hsq hc hc2 hcq
      (dvd_mul_of_dvd_right (Dvd.dvd.trans hcp (Finset.dvd_prod_of_mem (fun x : ℕ => x + 1) hp)) _)

theorem mod4_of_dvd_sq_add_one {p x : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ x ^ 2 + 1) :
    p % 4 = 1 := by
  have hp_odd : p % 2 = 1 := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
    omega
  by_contra hne
  have hp3 : p % 4 = 3 := by omega
  let _ : Fact p.Prime := ⟨hp⟩
  have hzx : (x : ZMod p) ^ 2 + 1 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (x ^ 2 + 1) p).mpr hd
    push_cast at this
    exact this
  have hsq : (x : ZMod p) ^ 2 = -1 := eq_neg_of_add_eq_zero_left hzx
  have hx0 : (x : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hsq
    have h10 : (1 : ZMod p) = 0 := by
      have := congrArg Neg.neg hsq
      simpa using this.symm
    exact one_ne_zero h10
  have hflt : (x : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hp_split : p - 1 = 2 * (2 * (p / 4) + 1) := by omega
  rw [hp_split, pow_mul, hsq] at hflt
  have hneg : (-1 : ZMod p) ^ (2 * (p / 4) + 1) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  rw [hneg] at hflt
  have h2zero : (2 : ZMod p) = 0 := by linear_combination -hflt
  have hp_dvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2zero)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd2)

theorem rat_balance_eq {a k q : ℕ} {S : Finset ℕ} (hq : 0 < q)
    (hS : ∀ p ∈ S, 0 < p)
    (E : (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (p + 1) =
      2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p) :
    (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (q : ℚ) ^ k) * ∏ p ∈ S, (1 + 1 / (p : ℚ)) = 2 := by
  have hY : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hS p hp
  have h2a : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have hqk : (0 : ℚ) < (q : ℚ) ^ k := by
    have : (0 : ℚ) < q := by exact_mod_cast hq
    positivity
  have hcast : ((2 : ℚ) ^ a + 1) * (1 + (q : ℚ) ^ k) * ∏ p ∈ S, ((p : ℚ) + 1) =
      2 ^ (a + 1) * (q : ℚ) ^ k * ∏ p ∈ S, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have e : ∏ p ∈ S, (1 + 1 / (p : ℚ)) = (∏ p ∈ S, ((p : ℚ) + 1)) / ∏ p ∈ S, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hS p hp
    field_simp
  rw [e]
  have e2 : 1 + 1 / (2 : ℚ) ^ a = ((2 : ℚ) ^ a + 1) / (2 : ℚ) ^ a := by field_simp
  have eqk : 1 + 1 / (q : ℚ) ^ k = (1 + (q : ℚ) ^ k) / (q : ℚ) ^ k := by field_simp; ring
  rw [e2, eqk]
  field_simp
  rw [pow_succ] at hcast
  linarith

end Balance

section Master

theorem S_abund {a k q : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hq : 0 < q)
    (E : (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (p + 1) =
      2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p)
    {T : Finset ℕ} (hT : T ⊆ S) :
    ∏ p ∈ T, (p + 1) < 2 * ∏ p ∈ T, p := by
  have hposS : ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos
  have hEq := rat_balance_eq hq hposS E
  have h2a_gt : (1 : ℚ) < 1 + 1 / (2 : ℚ) ^ a := by
    have : (0 : ℚ) < 1 / (2 : ℚ) ^ a := by positivity
    linarith
  have hqk_gt : (1 : ℚ) < 1 + 1 / (q : ℚ) ^ k := by
    have hq' : (0 : ℚ) < q := by exact_mod_cast hq
    have : (0 : ℚ) < 1 / (q : ℚ) ^ k := by positivity
    linarith
  have hprodS_lt : ∏ p ∈ S, (1 + 1 / (p : ℚ)) < 2 := by
    have hprod_pos : 0 < ∏ p ∈ S, (1 + 1 / (p : ℚ)) :=
      Finset.prod_pos fun p _ => by positivity
    have h1 : 1 < (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (q : ℚ) ^ k) :=
      one_lt_mul_of_lt_of_le h2a_gt hqk_gt.le
    nlinarith
  have hprodT_le : ∏ p ∈ T, (1 + 1 / (p : ℚ)) ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le hT (fun p _ => by positivity) fun p _ _ => by
      have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith
  have hprodT_lt : ∏ p ∈ T, (1 + 1 / (p : ℚ)) < 2 := hprodT_le.trans_lt hprodS_lt
  have hT_pos : ∀ p ∈ T, (0 : ℚ) < p := fun p hp => by exact_mod_cast hposS p (hT hp)
  have hY : (0 : ℚ) < ∏ p ∈ T, (p : ℚ) := Finset.prod_pos fun p hp => hT_pos p hp
  have e : ∏ p ∈ T, (1 + 1 / (p : ℚ)) = (∏ p ∈ T, ((p : ℚ) + 1)) / ∏ p ∈ T, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have := hT_pos p hp
    field_simp
  rw [e, div_lt_iff₀ hY] at hprodT_lt
  have hcast_lt : ((∏ p ∈ T, (p + 1) : ℕ) : ℚ) < ((2 * ∏ p ∈ T, p : ℕ) : ℚ) := by
    push_cast
    exact hprodT_lt
  exact Nat.cast_lt.mp hcast_lt

theorem two_mul_le_q {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem seed_exp_ge_34 {a q : ℕ} (hqseed : q ∣ 2 ^ a + 1) (hq10 : 10 ^ 10 ≤ q) :
    34 ≤ a := by
  have hqle : q ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity) hqseed
  by_contra hlt
  have ha33 : a ≤ 33 := by omega
  have hpow : 2 ^ a ≤ 2 ^ 33 := Nat.pow_le_pow_right (by norm_num) ha33
  omega

theorem master_q {a k q : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hq : q.Prime) (hq2 : q ≠ 2) (hk2 : 2 ≤ k) (hq10 : 10 ^ 10 ≤ q)
    (hqseed : q ∣ 2 ^ a + 1)
    (E : (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (p + 1) =
      2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ S, ∀ c ∈ S, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ q → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 ∧ 1 ≤ β 8191 ∧ 1 ≤ β 131071 ∧ 1 ≤ β 524287)
    (hfin : (1 + 1 / (2 : ℚ) ^ 34) * (1 + 1 / (10 ^ 10 : ℚ) ^ 2) *
      ((β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 524287) *
        ((2 : ℚ) ^ 31 / ((2 : ℚ) ^ 31 - 4)) *
        ((10 ^ 10 : ℚ) / ((10 ^ 10 : ℚ) - 4))) < 2) : False := by
  obtain ⟨S1, -, S2, -, -, -, -⟩ := facts_S hS hq hq2 E
  obtain ⟨g, hg⟩ := exists_child_ne_q q hq hq2
  have ha34 : 34 ≤ a := seed_exp_ge_34 hqseed hq10
  have hpos : ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos
  have hβpos : ∀ p ∈ S, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ S, g p ∈ S → g p ≠ 1 := fun p _ h h1 => by
    have := (hS _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgS : ∀ p ∈ S, g p ≠ 1 → g p ∈ S := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β S.card S rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le_q hc.1 hc.2.1 (hS p hp).1 (hS p hp).2.1 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le_q hc.1 hc.2.1 (hS p hp).1 (hS p hp).2.1 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  let L := S.filter (fun p => g p ∉ S)
  have hleaf : ∀ p ∈ L, ∃ e v, p + 1 = 2 ^ e * q ^ v := fun p hp => by
    obtain ⟨hpS, hgp⟩ := Finset.mem_filter.mp hp
    by_cases h : g p = 1
    · exact (hg p).2.1 h
    · exact absurd (hgS p hpS h) hgp
  have hLP : ∀ p ∈ L, p ∈ S := fun p hp => (Finset.mem_filter.mp hp).1
  let Lq := L.filter (fun p => q ∣ p + 1)
  let LM := L.filter (fun p => ¬ q ∣ p + 1)
  have hL_split : L = Lq ∪ LM := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Lq, LM]
    tauto
  have hL_disj : Disjoint Lq LM := by
    rw [Finset.disjoint_left]
    intro p hpq hpm
    exact (Finset.mem_filter.mp hpm).2 (Finset.mem_filter.mp hpq).2
  have hLq_form : ∀ p ∈ Lq, ∃ e ≥ 1, ∃ v ≥ 1, p + 1 = 2 ^ e * q ^ v := by
    intro p hp
    obtain ⟨hpL, hqd⟩ := Finset.mem_filter.mp hp
    obtain ⟨e, v, heq⟩ := hleaf p hpL
    have hpS := hLP p hpL
    have he1 : 1 ≤ e := by
      by_contra he0
      have hez : e = 0 := by omega
      rw [hez, pow_zero, one_mul] at heq
      rcases (hS p hpS).1.eq_two_or_odd with h2 | hodd
      · exact (hS p hpS).2.1 h2
      · have hqodd : q % 2 = 1 := by
          obtain ⟨m, hm⟩ := hq.odd_of_ne_two hq2
          omega
        have hpow_odd : q ^ v % 2 = 1 := by
          clear heq
          induction v with
          | zero => simp
          | succ v ihv => rw [pow_succ, Nat.mul_mod, ihv, hqodd]
        omega
    have hv1 : 1 ≤ v := by
      by_contra hv0
      have hvz : v = 0 := by omega
      rw [hvz, pow_zero, mul_one] at heq
      rw [heq] at hqd
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hqd))
    exact ⟨e, he1, v, hv1, heq⟩
  have hLq_le : ∏ p ∈ Lq, β p ≤ (10 ^ 10 : ℚ) / ((10 ^ 10 : ℚ) - 4) := by
    have hle : ∏ p ∈ Lq, β p ≤ ∏ p ∈ Lq, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
      Finset.prod_le_prod (fun p hp => (hβpos p (hLP p (Finset.mem_filter.mp hp).1)).le)
        (fun p hp => (hB p (hLP p (Finset.mem_filter.mp hp).1)).2)
    have hqb := q_leaf_bound hq (by omega) Lq hLq_form
    refine hle.trans (hqb.trans ?_)
    have hq10' : (10 ^ 10 : ℚ) ≤ q := by exact_mod_cast hq10
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have hLM_mersenne : ∀ p ∈ LM, ∃ e, p + 1 = 2 ^ e := by
    intro p hp
    obtain ⟨hpL, hnq⟩ := Finset.mem_filter.mp hp
    obtain ⟨e, v, heq⟩ := hleaf p hpL
    have hv0 : v = 0 := by
      by_contra hvn
      apply hnq
      rw [heq]
      exact dvd_mul_of_dvd_right (dvd_pow_self q hvn) _
    rw [hv0, pow_zero, mul_one] at heq
    exact ⟨e, heq⟩
  let LMsmall := LM.filter (fun p => p < 2 ^ 31 - 1)
  let LMbig := LM.filter (fun p => ¬ p < 2 ^ 31 - 1)
  have hLM_split : LM = LMsmall ∪ LMbig := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, LMsmall, LMbig]
    tauto
  have hLM_disj : Disjoint LMsmall LMbig := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hLM_small_le : ∏ p ∈ LMsmall, β p ≤
      β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 524287 := by
    have hsub : LMsmall ⊆ ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ) := by
      intro p hp
      obtain ⟨hpM, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨e, heq⟩ := hLM_mersenne p hpM
      have hm := mersenne_small_524287 (hS p (hLP p (Finset.mem_filter.mp hpM).1)).1 heq hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hm
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hβpos i (hLP i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)).le)
      (fun i hi _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h1.1
        · exact h1.2.1
        · exact h1.2.2.1
        · exact h1.2.2.2.1
        · exact h1.2.2.2.2.1
        · exact h1.2.2.2.2.2.1
        · exact h1.2.2.2.2.2.2)
    have eprod : ∏ q ∈ ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ), β q =
        β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 524287 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [eprod] at h
  have hLM_big_le : ∏ p ∈ LMbig, β p ≤ (2 : ℚ) ^ 31 / ((2 : ℚ) ^ 31 - 4) := by
    have hle : ∏ p ∈ LMbig, β p ≤ ∏ p ∈ LMbig, (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
      Finset.prod_le_prod
        (fun p hp => (hβpos p (hLP p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)).le)
        (fun p hp => (hB p (hLP p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)).2)
    have htb := tail_bound LMbig.card LMbig (2 ^ 31 - 1) rfl (by norm_num)
      (fun p hp => by
        have h2 := (Finset.mem_filter.mp hp).2
        omega)
      (fun p hp p' hp' hlt => by
        obtain ⟨e, heq⟩ := hLM_mersenne p (Finset.mem_filter.mp hp).1
        obtain ⟨e', heq'⟩ := hLM_mersenne p' (Finset.mem_filter.mp hp').1
        have hee' : e < e' := by
          by_contra hcon
          have : 2 ^ e' ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (e + 1) ≤ 2 ^ e' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ'] at this
        omega)
    refine hle.trans (htb.trans ?_)
    have hcast : ((2 ^ 31 - 1 : ℕ) : ℚ) = (2 : ℚ) ^ 31 - 1 := by norm_num
    rw [hcast]
    norm_num
  have hprodS : ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤
      (β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 524287) *
        ((2 : ℚ) ^ 31 / ((2 : ℚ) ^ 31 - 4)) *
        ((10 ^ 10 : ℚ) / ((10 ^ 10 : ℚ) - 4)) := by
    refine hpath.trans ?_
    change ∏ q ∈ L, β q ≤ _
    rw [hL_split, Finset.prod_union hL_disj, hLM_split, Finset.prod_union hLM_disj]
    have hLq_nonneg : 0 ≤ ∏ p ∈ Lq, β p :=
      Finset.prod_nonneg fun p hp => (hβpos p (hLP p (Finset.mem_filter.mp hp).1)).le
    have hLM_big_nonneg : 0 ≤ ∏ p ∈ LMbig, β p :=
      Finset.prod_nonneg fun p hp =>
        (hβpos p (hLP p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)).le
    have hLM_small_nonneg : 0 ≤ ∏ p ∈ LMsmall, β p :=
      Finset.prod_nonneg fun p hp =>
        (hβpos p (hLP p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)).le
    have hLM_le : (∏ p ∈ LMsmall, β p) * (∏ p ∈ LMbig, β p) ≤
        (β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 524287) *
          ((2 : ℚ) ^ 31 / ((2 : ℚ) ^ 31 - 4)) := by
      refine mul_le_mul hLM_small_le hLM_big_le hLM_big_nonneg ?_
      have : 0 ≤ β 3 := by linarith [h1.1]
      have : 0 ≤ β 7 := by linarith [h1.2.1]
      have : 0 ≤ β 31 := by linarith [h1.2.2.1]
      have : 0 ≤ β 127 := by linarith [h1.2.2.2.1]
      have : 0 ≤ β 8191 := by linarith [h1.2.2.2.2.1]
      have : 0 ≤ β 131071 := by linarith [h1.2.2.2.2.2.1]
      have : 0 ≤ β 524287 := by linarith [h1.2.2.2.2.2.2]
      positivity
    have hLM_nonneg : 0 ≤ (∏ p ∈ LMsmall, β p) * (∏ p ∈ LMbig, β p) :=
      mul_nonneg hLM_small_nonneg hLM_big_nonneg
    rw [mul_comm (∏ p ∈ Lq, β p)]
    exact mul_le_mul hLM_le hLq_le hLq_nonneg (by
      have : 0 ≤ β 3 := by linarith [h1.1]
      have : 0 ≤ β 7 := by linarith [h1.2.1]
      have : 0 ≤ β 31 := by linarith [h1.2.2.1]
      have : 0 ≤ β 127 := by linarith [h1.2.2.2.1]
      have : 0 ≤ β 8191 := by linarith [h1.2.2.2.2.1]
      have : 0 ≤ β 131071 := by linarith [h1.2.2.2.2.2.1]
      have : 0 ≤ β 524287 := by linarith [h1.2.2.2.2.2.2]
      positivity)
  have hEq := rat_balance_eq hq.pos hpos E
  have h2a_le : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 34 := by
    have : (2 : ℚ) ^ 34 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha34
    have : 1 / (2 : ℚ) ^ a ≤ 1 / (2 : ℚ) ^ 34 := one_div_le_one_div_of_le (by positivity) this
    linarith
  have hqk_le : 1 + 1 / (q : ℚ) ^ k ≤ 1 + 1 / (10 ^ 10 : ℚ) ^ 2 := by
    have hq10' : (10 ^ 10 : ℚ) ≤ q := by exact_mod_cast hq10
    have h1 : (10 ^ 10 : ℚ) ^ 2 ≤ (q : ℚ) ^ 2 := pow_le_pow_left₀ (by positivity) hq10' 2
    have h2 : (q : ℚ) ^ 2 ≤ (q : ℚ) ^ k := pow_le_pow_right₀ (by linarith) hk2
    have : 1 / (q : ℚ) ^ k ≤ 1 / (10 ^ 10 : ℚ) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (h1.trans h2)
    linarith
  have hT_le : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (q : ℚ) ^ k) ≤
      (1 + 1 / (2 : ℚ) ^ 34) * (1 + 1 / (10 ^ 10 : ℚ) ^ 2) :=
    mul_le_mul h2a_le hqk_le (by positivity) (by positivity)
  have h2_le : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 34) * (1 + 1 / (10 ^ 10 : ℚ) ^ 2) *
      ((β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 524287) *
        ((2 : ℚ) ^ 31 / ((2 : ℚ) ^ 31 - 4)) *
        ((10 ^ 10 : ℚ) / ((10 ^ 10 : ℚ) - 4))) := by
    calc (2 : ℚ)
        = (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (q : ℚ) ^ k) * ∏ p ∈ S, (1 + 1 / (p : ℚ)) := hEq.symm
      _ ≤ (1 + 1 / (2 : ℚ) ^ 34) * (1 + 1 / (10 ^ 10 : ℚ) ^ 2) *
          ((β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 524287) *
            ((2 : ℚ) ^ 31 / ((2 : ℚ) ^ 31 - 4)) *
            ((10 ^ 10 : ℚ) / ((10 ^ 10 : ℚ) - 4))) :=
          mul_le_mul hT_le hprodS (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  linarith

end Master

section EasyCases

theorem case_3_out {a k q : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hq : q.Prime) (hq2 : q ≠ 2) (hk2 : 2 ≤ k) (hq10 : 10 ^ 10 ≤ q) (hqseed : q ∣ 2 ^ a + 1)
    (E : (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (p + 1) =
      2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p)
    (h3 : 3 ∉ S) : False := by
  let β : ℕ → ℚ := fun p => if p = 3 then 1 else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp3 : p ≠ 3 := fun h => h3 (h ▸ hp)
    simp only [β, if_neg hp3]
    exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
  refine master_q hS hq hq2 hk2 hq10 hqseed E β hB ?_ ?_ ?_
  · intro p hp c hc _ _ hne
    have hc3 : c ≠ 3 := fun h => h3 (h ▸ hc)
    simp only [β, if_neg hc3] at hne
    exact absurd rfl hne
  · simp only [β]; norm_num
  · simp only [β]; norm_num

theorem case_3_leaf {a k q : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hq : q.Prime) (hq2 : q ≠ 2) (hk2 : 2 ≤ k) (hq10 : 10 ^ 10 ≤ q) (hqseed : q ∣ 2 ^ a + 1)
    (E : (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (p + 1) =
      2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p)
    (hno : ∀ p ∈ S, ¬ 3 ∣ p + 1) : False := by
  let β : ℕ → ℚ := fun p => if p = 3 then 4 / 3 else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hp3 : p = 3
    · subst hp3; simp only [β, if_pos rfl]; norm_num
    · simp only [β, if_neg hp3]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
  refine master_q hS hq hq2 hk2 hq10 hqseed E β hB ?_ ?_ ?_
  · intro p hp c _ hd _ hne
    by_cases hc3 : c = 3
    · subst hc3; exact absurd hd (hno p hp)
    · simp only [β, if_neg hc3] at hne
      exact absurd rfl hne
  · simp only [β]; norm_num
  · simp only [β]; norm_num

theorem case_p0_ge_41 {a k q p0 : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hq : q.Prime) (hq2 : q ≠ 2) (hk2 : 2 ≤ k) (hq10 : 10 ^ 10 ≤ q) (hqseed : q ∣ 2 ^ a + 1)
    (E : (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (p + 1) =
      2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p)
    (hp0 : p0 ∈ S) (h3d : 3 ∣ p0 + 1) (hp0ge : 41 ≤ p0) : False := by
  obtain ⟨S1, -, S2, -, -, -, _⟩ := facts_S hS hq hq2 E
  have _h3S : 3 ∈ S := S1 3 (by norm_num) (by norm_num) (by omega) p0 hp0 h3d
  have hp0_ne_3 : p0 ≠ 3 := by omega
  have hT3 : ∀ p ∈ S, 3 ∣ p + 1 → p = p0 :=
    fun p hp hd => S2 3 (by norm_num) (by norm_num) (by omega) p hp p0 hp0 hd h3d
  let w0 : ℚ := (1 + 1 / (p0 : ℚ)) * ((4 * (p0 : ℚ)) / (4 * (p0 : ℚ) - 2))
  have hp0q : (41 : ℚ) ≤ p0 := by exact_mod_cast hp0ge
  have hw0_ge : 1 + 1 / (p0 : ℚ) ≤ w0 := by
    have h1 : (1 : ℚ) ≤ (4 * (p0 : ℚ)) / (4 * (p0 : ℚ) - 2) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have h0 : 0 ≤ 1 + 1 / (p0 : ℚ) := by positivity
    simpa [w0] using mul_le_mul_of_nonneg_left h1 h0
  have hw0_le_B : w0 ≤ ((p0 : ℚ) + 1) / ((p0 : ℚ) - 1) := by
    have h1 : 1 + 1 / (p0 : ℚ) = ((p0 : ℚ) + 1) / (p0 : ℚ) := by field_simp
    rw [show w0 = ((p0 : ℚ) + 1) / (p0 : ℚ) * ((4 * (p0 : ℚ)) / (4 * (p0 : ℚ) - 2)) by rw [← h1]]
    rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
    nlinarith
  have hw0_le_41 : w0 ≤ (42 : ℚ) / 41 * (164 / 162) := by
    have h1 : 1 + 1 / (p0 : ℚ) ≤ 42 / 41 := by
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 41) hp0q
      linarith
    have h2 : (4 * (p0 : ℚ)) / (4 * (p0 : ℚ) - 2) ≤ 164 / 162 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact mul_le_mul h1 h2 (div_nonneg (by positivity) (by linarith)) (by positivity)
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 4 / 3 * w0
    else if p = p0 then w0
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hb3 : β 3 = 4 / 3 * w0 := by simp [β]
  have hbp0 : β p0 = w0 := by simp [β, hp0_ne_3]
  have hbd : ∀ c : ℕ, c ≠ 3 → c ≠ p0 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
    intro c hc3 hcp0
    simp [β, hc3, hcp0]
  have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hp3 : p = 3
    · subst hp3
      rw [hb3]
      have h1 : (1 : ℚ) ≤ w0 := by
        have : (0 : ℚ) ≤ 1 / (p0 : ℚ) := by positivity
        linarith
      constructor
      · norm_num; linarith
      · norm_num; linarith
    · by_cases hpp0 : p = p0
      · subst hpp0; rw [hbp0]; exact ⟨hw0_ge, hw0_le_B⟩
      · rw [hbd p hp3 hpp0]; exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
  refine master_q hS hq hq2 hk2 hq10 hqseed E β hB ?_ ?_ ?_
  · intro p hp c _ hd hmin hne
    by_cases hc3 : c = 3
    · subst hc3
      obtain rfl : p = p0 := hT3 p hp hd
      rw [hb3, hbp0]
      norm_num
    · by_cases hcp0 : c = p0
      · rcases hcp0 with rfl
        have hp_ge_4c : 4 * c - 1 ≤ p := by
          have hp2 := (hS p hp).1.two_le
          have hp_even : 2 ∣ p + 1 := by
            rcases (hS p hp).1.eq_two_or_odd with h2 | _
            · exact absurd h2 (hS p hp).2.1
            · omega
          obtain ⟨m, hm⟩ := hd
          have hm_even : 2 ∣ m := by
            have hc2 : c ≠ 2 := (hS c hp0).2.1
            have hcop : Nat.Coprime 2 c :=
              (Nat.coprime_primes Nat.prime_two (hS c hp0).1).mpr (Ne.symm hc2)
            rw [hm] at hp_even
            exact (Nat.Coprime.dvd_mul_left hcop).mp hp_even
          obtain ⟨t, rfl⟩ := hm_even
          have ht0 : 1 ≤ t := by nlinarith
          have ht_ne1 : t ≠ 1 := by
            rintro rfl
            simp only [mul_one, Nat.mul_comm c 2] at hm
            have h3p : 3 ∣ p := by omega
            have hp3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS p hp).1).mp h3p
            omega
          have ht2 : 2 ≤ t := by omega
          have : 4 * c ≤ c * (2 * t) := by nlinarith
          omega
        have hstep := step_ge (c := c) (t := 4 * c - 1) (p := p) (x := w0) (y := β p)
          (by omega) hp_ge_4c (hB p hp).2
        rw [hbp0]
        refine hstep ?_ (by omega)
        have hcast : ((4 * c - 1 : ℕ) : ℚ) = 4 * (c : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast]
        have h1 : (((4 * (c : ℚ) - 1) + 1) / ((4 * (c : ℚ) - 1) - 1)) =
            (4 * (c : ℚ)) / (4 * (c : ℚ) - 2) := by ring
        rw [h1]
      · exact absurd (hbd c hc3 hcp0) hne
  · have h3mod : (p0 + 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3d
    have hb7 : β 7 = 4 / 3 := by rw [hbd 7 (by norm_num) (by omega)]; norm_num
    have hb31 : β 31 = 16 / 15 := by rw [hbd 31 (by norm_num) (by omega)]; norm_num
    have hb127 : β 127 = 64 / 63 := by rw [hbd 127 (by norm_num) (by omega)]; norm_num
    have hb8191 : β 8191 = 4096 / 4095 := by rw [hbd 8191 (by norm_num) (by omega)]; norm_num
    have hb131071 : β 131071 = 65536 / 65535 := by rw [hbd 131071 (by norm_num) (by omega)]; norm_num
    have hb524287 : β 524287 = 262144 / 262143 := by rw [hbd 524287 (by norm_num) (by omega)]; norm_num
    have hw0_ge1 : (1 : ℚ) ≤ w0 := by
      have : (0 : ℚ) ≤ 1 / (p0 : ℚ) := by positivity
      linarith
    rw [hb3, hb7, hb31, hb127, hb8191, hb131071, hb524287]
    refine ⟨by linarith, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · have h3mod : (p0 + 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3d
    have hb7 : β 7 = 4 / 3 := by rw [hbd 7 (by norm_num) (by omega)]; norm_num
    have hb31 : β 31 = 16 / 15 := by rw [hbd 31 (by norm_num) (by omega)]; norm_num
    have hb127 : β 127 = 64 / 63 := by rw [hbd 127 (by norm_num) (by omega)]; norm_num
    have hb8191 : β 8191 = 4096 / 4095 := by rw [hbd 8191 (by norm_num) (by omega)]; norm_num
    have hb131071 : β 131071 = 65536 / 65535 := by rw [hbd 131071 (by norm_num) (by omega)]; norm_num
    have hb524287 : β 524287 = 262144 / 262143 := by rw [hbd 524287 (by norm_num) (by omega)]; norm_num
    rw [hb3, hb7, hb31, hb127, hb8191, hb131071, hb524287]
    calc (1 + 1 / (2 : ℚ) ^ 34) * (1 + 1 / (10 ^ 10 : ℚ) ^ 2) *
          (4 / 3 * w0 * (4 / 3) * (16 / 15) * (64 / 63) * (4096 / 4095) *
            (65536 / 65535) * (262144 / 262143) *
            ((2 : ℚ) ^ 31 / ((2 : ℚ) ^ 31 - 4)) * ((10 ^ 10 : ℚ) / ((10 ^ 10 : ℚ) - 4)))
        ≤ (1 + 1 / (2 : ℚ) ^ 34) * (1 + 1 / (10 ^ 10 : ℚ) ^ 2) *
          (4 / 3 * ((42 : ℚ) / 41 * (164 / 162)) * (4 / 3) * (16 / 15) * (64 / 63) *
            (4096 / 4095) * (65536 / 65535) * (262144 / 262143) *
            ((2 : ℚ) ^ 31 / ((2 : ℚ) ^ 31 - 4)) * ((10 ^ 10 : ℚ) / ((10 ^ 10 : ℚ) - 4))) := by
          gcongr
      _ < 2 := by norm_num

theorem case_odd_a {a k q : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hq : q.Prime) (hq2 : q ≠ 2) (hk2 : 2 ≤ k) (hq10 : 10 ^ 10 ≤ q) (hqseed : q ∣ 2 ^ a + 1)
    (E : (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (p + 1) =
      2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p)
    (hodd : a % 2 = 1) : False := by
  obtain ⟨-, -, -, S3a, -, -, -⟩ := facts_S hS hq hq2 E
  have h3d : 3 ∣ 2 ^ a + 1 := by
    have h := Odd.nat_add_dvd_pow_add_pow 2 1 (Nat.odd_iff.mpr hodd)
    simpa using h
  exact case_3_leaf hS hq hq2 hk2 hq10 hqseed E
    (fun p hp => S3a 3 (by norm_num) (by norm_num) (by omega) h3d p hp)

theorem case_3_dvd_qseed {a k q : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hq : q.Prime) (hq2 : q ≠ 2) (hk2 : 2 ≤ k) (hq10 : 10 ^ 10 ≤ q) (hqseed : q ∣ 2 ^ a + 1)
    (E : (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (p + 1) =
      2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p)
    (h3d : 3 ∣ 1 + q ^ k) : False := by
  obtain ⟨-, -, -, -, S3b, -, -⟩ := facts_S hS hq hq2 E
  exact case_3_leaf hS hq hq2 hk2 hq10 hqseed E
    (fun p hp => S3b 3 (by norm_num) (by norm_num) (by omega) h3d p hp)

theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨m, hm⟩ := hqd
      have hm2 : m % 3 = 2 := by
        have : (N.minFac * m) % 3 = 2 := by rw [← hm]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hmlt : m < N := by
        have := hq.two_le
        have hm0 : 0 < m := by omega
        calc m < N.minFac * m := by nlinarith
          _ = N := hm.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih m hmlt hm2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hm.symm), hp2⟩

end EasyCases

/-- If the exponent is divisible by `2^t`, every odd prime divisor
of the power plus one is one modulo `2^(t+1)`. -/
theorem two_pow_dvd_sub_one_of_pow_add_one_prime {x a r t : ℕ}
    (hr : r.Prime) (hr_ne_two : r ≠ 2) (ht : 2 ^ t ∣ a) (hr_power : r ∣ x ^ a + 1) :
    2 ^ (t + 1) ∣ r - 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fact r.Prime := ⟨hr⟩
  obtain ⟨b, rfl⟩ := ht
  let y : ZMod r := (x : ZMod r) ^ b
  have hcast := (ZMod.natCast_eq_zero_iff (x ^ (2 ^ t * b) + 1) r).mpr hr_power
  have hnegative : y ^ (2 ^ t) = -1 := by
    apply eq_neg_iff_add_eq_zero.mpr
    rw [Nat.mul_comm (2 ^ t) b] at hcast
    simpa only [y, Nat.cast_add, Nat.cast_pow, Nat.cast_one, pow_mul] using hcast
  have hneg_ne_one : (-1 : ZMod r) ≠ 1 := by
    intro h
    have htwo : (2 : ZMod r) = 0 := by
      simpa only [one_add_one_eq_two] using neg_eq_iff_add_eq_zero.mp h
    have hd := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa only [Nat.cast_two] using htwo)
    exact hr_ne_two ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)
  have hnot : y ^ (2 ^ t) ≠ 1 := fun h => hneg_ne_one (hnegative.symm.trans h)
  have hfin : y ^ (2 ^ (t + 1)) = 1 := by
    rw [pow_succ (2 : ℕ) t, pow_mul, hnegative]
    simp
  have horder := orderOf_eq_prime_pow (p := 2) hnot hfin
  have hy_ne : y ≠ 0 := by
    intro h
    rw [h, zero_pow (pow_ne_zero _ two_ne_zero)] at hfin
    exact zero_ne_one hfin
  rw [← horder]
  exact ZMod.orderOf_dvd_card_sub_one hy_ne

/-- When the binary exponent is two modulo four, the seed supplies five.
Five supplies three and is absent from all successors of simple primes. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k → q ∣ 2 ^ a + 1 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    10 ^ 10 ≤ q → 3 ∈ S →
    a % 4 = 2 → 5 ∈ S → (∀ p ∈ S, ¬ 5 ∣ p + 1) →
    (∀ p ∈ S, 3 ∣ p + 1 ↔ p = 5) → q ≤ B

/-- When the binary exponent is divisible by four, both power terms
have even exponents and the supplier of three is one of four small primes. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k → q ∣ 2 ^ a + 1 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    10 ^ 10 ≤ q → 3 ∈ S →
    a % 4 = 0 → Even k → q % 3 = 2 →
    (∃ p ∈ S, p ∈ ({5, 11, 23, 29} : Finset ℕ) ∧
      (∀ r ∈ S, 3 ∣ r + 1 ↔ r = p)) → q ≤ B

private theorem seed_mod_three_of_even {a : ℕ} (ha : Even a) : (2 ^ a + 1) % 3 = 2 := by
  obtain ⟨t, ht⟩ := ha
  have hpow : 2 ^ (t + t) ≡ 1 [MOD 3] := by
    rw [← two_mul, pow_mul]
    simpa only [one_pow] using (show (2 : ℕ) ^ 2 ≡ 1 [MOD 3] from by decide).pow t
  rw [ht]
  exact hpow.add_right 1

private theorem five_dvd_seed_of_two_mod_four {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 2 ^ a + 1 := by
  have hsplit : a = 2 * (2 * (a / 4) + 1) := by omega
  have hodd : Odd (2 * (a / 4) + 1) := ⟨a / 4, rfl⟩
  have h := hodd.nat_add_dvd_pow_add_pow ((2 : ℕ) ^ 2) 1
  rw [hsplit, pow_mul]
  simpa only [one_pow, show (2 : ℕ) ^ 2 + 1 = 5 by decide] using h

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R1.H1 := by
  classical
  rintro ⟨B1, h1⟩ ⟨B2, h2⟩
  refine ⟨max (10 ^ 10) (max B1 B2), ?_⟩
  intro n q hn S R a k hsize hR ha hq hq2 hk hseed hsq hforced hval
  by_cases hbig : 10 ^ 10 ≤ q
  · obtain ⟨hS, E⟩ := balance_of_H1 hn hR ha hq hq2
    have hthree : 3 ∈ S := by
      by_contra hn3
      exact case_3_out hS hq hq2 hk hbig hseed E hn3
    have haeven : Even a := by
      rw [Nat.even_iff]
      by_contra hodd
      exact case_odd_a hS hq hq2 hk hbig hseed E (by omega)
    obtain ⟨-, hseed_mem, hunique, hseed_sole, -, -, hno_square⟩ := facts_S hS hq hq2 E
    by_cases ha2 : a % 4 = 2
    · have h5d := five_dvd_seed_of_two_mod_four ha2
      have h5 : 5 ∈ S := hseed_mem 5 Nat.prime_five (by decide) (by omega) h5d
      have h5leaf := hseed_sole 5 Nat.prime_five (by decide) (by omega) h5d
      have h3from5 : ∀ p ∈ S, 3 ∣ p + 1 ↔ p = 5 := by
        intro p hp
        refine ⟨fun hd => hunique 3 Nat.prime_three (by decide) (by omega) p hp 5 h5 hd (by decide), ?_⟩
        rintro rfl
        decide
      exact (h1 n q hn hsize hR ha hq hq2 hk hseed hsq hforced hval hbig hthree
        ha2 h5 h5leaf h3from5).trans ((le_max_left B1 B2).trans (le_max_right _ _))
    · have ha4 : a % 4 = 0 := by have := haeven.two_dvd; omega
      obtain ⟨p, hp, hpseed, hpmod⟩ := exists_prime_mod3 _ (seed_mod_three_of_even haeven)
      have hp2 : p ≠ 2 := by
        intro hp_eq
        have htwo : 2 ∣ (2 : ℕ) ^ a := dvd_pow_self 2 (by omega)
        have hpd : 2 ∣ 2 ^ a + 1 := hp_eq ▸ hpseed
        exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_right (n := 1) htwo).mpr hpd)
      have hp_eq : p = q := by
        by_contra hpq
        have hpS := hseed_mem p hp hp2 hpq hpseed
        have hp8 := two_pow_dvd_sub_one_of_pow_add_one_prime (t := 2) hp hp2 (by omega : 4 ∣ a) hpseed
        have hp3 : 3 ∣ p + 1 := by omega
        by_cases h17 : p = 17
        · have hbad := hno_square 3 Nat.prime_three (by decide) (by omega) p hpS
          exact hbad (by rw [h17]; decide)
        · exact case_p0_ge_41 hS hq hq2 hk hbig hseed E hpS hp3 (by have := hp.two_le; omega)
      have hq3 : q % 3 = 2 := hp_eq ▸ hpmod
      have hkeven : Even k := by
        by_contra hnot
        have hodd := Nat.not_even_iff_odd.mp hnot
        have h3d : 3 ∣ 2 ^ k + 1 := by
          simpa using hodd.nat_add_dvd_pow_add_pow 2 1
        have hcongr : 1 + q ^ k ≡ 1 + 2 ^ k [MOD 3] :=
          (show q ≡ 2 [MOD 3] from hq3).pow k |>.add_left 1
        have hrem : (1 + q ^ k) % 3 = (1 + 2 ^ k) % 3 := hcongr
        have hzero : (1 + 2 ^ k) % 3 = 0 :=
          Nat.dvd_iff_mod_eq_zero.mp (by simpa only [Nat.add_comm 1] using h3d)
        have h3qk : 3 ∣ 1 + q ^ k := Nat.dvd_iff_mod_eq_zero.mpr (hrem.trans hzero)
        exact case_3_dvd_qseed hS hq hq2 hk hbig hseed E h3qk
      have hex : ∃ p ∈ S, 3 ∣ p + 1 := by
        by_contra! hno
        exact case_3_leaf hS hq hq2 hk hbig hseed E hno
      obtain ⟨p0, hp0, h3d⟩ := hex
      have hp0lt : p0 < 41 := by
        by_contra! hp0ge
        exact case_p0_ge_41 hS hq hq2 hk hbig hseed E hp0 h3d hp0ge
      have h3fromp0 : ∀ p ∈ S, 3 ∣ p + 1 ↔ p = p0 := by
        intro p hp
        exact ⟨fun h => hunique 3 Nat.prime_three (by decide) (by omega) p hp p0 hp0 h h3d,
          fun h => h.symm ▸ h3d⟩
      have hp0_mem : p0 ∈ ({5, 11, 23, 29} : Finset ℕ) := by
        have hprime := (hS p0 hp0).1
        have hmod : p0 % 3 = 2 := by omega
        have hne2 := (hS p0 hp0).2.1
        have hnsq := hno_square 3 Nat.prime_three (by decide) (by omega) p0 hp0
        interval_cases p0 <;> first | decide | omega | norm_num at hprime
      exact (h2 n q hn hsize hR ha hq hq2 hk hseed hsq hforced hval hbig hthree
        ha4 hkeven hq3 ⟨p0, hp0, hp0_mem, h3fromp0⟩).trans ((le_max_right B1 B2).trans (le_max_right _ _))
  · exact (Nat.le_of_lt (Nat.lt_of_not_ge hbig)).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R1_H1_R1
