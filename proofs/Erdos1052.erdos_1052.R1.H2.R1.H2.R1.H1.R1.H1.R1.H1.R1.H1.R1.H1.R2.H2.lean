import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2. Its hypothesis is defined in reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R2.lean (already imported).
-- A step can only be proved: there is no disproof form.

/-!
The case `S = {65537, q}` with `q % 3 = 2`, `q ∣ 2 ^ a + 1`, `a % 32 = 16` is empty.

Write `a = 16 * m` with `m` odd. The order of `2` modulo `q` is `32 * g` with `g` odd, `g ∣ m`
and `32 * g ∣ q - 1`, so `g < 1264`, and `q` divides the layer `L = 2 ^ (16 * g) + 1`, which
divides `2 ^ a + 1`. Now `L % 3 = 2`, `65537 % 3 = 2`, `q % 3 = 2`, so the cofactor
`D = L / (65537 * q)` is `2` modulo `3`. The hypothesis of the leaf says that every divisor of
`2 ^ a + 1` that is `2` modulo `3` is divisible by `65537` or by `q`; but `D` is divisible by
neither (this would need `65537 ^ 2 ∣ L` or `q ^ 2 ∣ L`). The finitely many pairs `(q, g)` are
checked by one kernel computation over all `q = 96 * j + 2753 < 40422` and all odd `g < 1264`.
The only lemma taken from the reduction file is `cyclotomic_dvd_of_odd_dvd`.
-/

namespace S52H2

/-- If a prime `q` divides `2 ^ a + 1` with `a % 32 = 16`, then the order of `2` modulo `q`
is `32 * g` for an odd `g` dividing `a`, and `q` already divides the layer `2 ^ (16 * g) + 1`. -/
lemma layer_of_dvd {q a : ℕ} (hq : q.Prime) (ha : a % 32 = 16) (hd : q ∣ 2 ^ a + 1) :
    ∃ g : ℕ, Odd g ∧ g ∣ a ∧ 32 * g ∣ q - 1 ∧ q ∣ 2 ^ (16 * g) + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h')
  have h1 : (2 : ZMod q) ^ a = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) q).mpr hd
    push_cast at h
    linear_combination h
  have hne : (1 : ZMod q) ≠ -1 := by
    intro h
    apply h2ne
    linear_combination h
  obtain ⟨m, hm, hmo⟩ : ∃ m, a = 16 * m ∧ m % 2 = 1 := ⟨a / 16, by omega, by omega⟩
  have h2a : orderOf (2 : ZMod q) ∣ 32 * m := by
    apply orderOf_dvd_of_pow_eq_one
    have h : 32 * m = a * 2 := by omega
    rw [h, pow_mul, h1]
    norm_num
  have hna : ¬ orderOf (2 : ZMod q) ∣ a := by
    intro h
    have h' := orderOf_dvd_iff_pow_eq_one.mp h
    rw [h1] at h'
    exact hne h'.symm
  have ho0 : orderOf (2 : ZMod q) ≠ 0 := by
    intro h0
    rw [h0] at h2a
    have := Nat.eq_zero_of_zero_dvd h2a
    omega
  obtain ⟨k, t, ht, hkt⟩ := Nat.exists_eq_two_pow_mul_odd ho0
  have hc2t : Nat.Coprime 2 t :=
    Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun he => Nat.not_even_iff_odd.mpr ht (even_iff_two_dvd.mpr he))
  have hc2m : Nat.Coprime 2 m :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (fun he => by omega)
  have hc32 : Nat.Coprime t 32 := by
    simpa only [show (32 : ℕ) = 2 ^ 5 by decide] using (hc2t.pow_left 5).symm
  have htm : t ∣ m := by
    have h : t ∣ 32 * m := (Dvd.intro_left _ hkt.symm).trans h2a
    exact hc32.dvd_of_dvd_mul_left h
  have hk5 : k ≤ 5 := by
    by_contra hk
    have h6 : 2 ^ 6 ∣ 2 ^ k := pow_dvd_pow 2 (by omega)
    have h : 2 ^ k ∣ 32 * m := (Dvd.intro _ hkt.symm).trans h2a
    have h' : 2 ^ 6 ∣ 32 := ((hc2m.pow_left 6).dvd_of_dvd_mul_right (h6.trans h))
    omega
  have hk5' : 5 ≤ k := by
    by_contra hk
    have h4 : 2 ^ k ∣ 2 ^ 4 := pow_dvd_pow 2 (by omega)
    have h : 2 ^ k * t ∣ 2 ^ 4 * m := Nat.mul_dvd_mul h4 htm
    apply hna
    rw [hkt, hm]
    exact h
  have hk : k = 5 := le_antisymm hk5 hk5'
  subst hk
  have ho : orderOf (2 : ZMod q) = 32 * t := by rw [hkt]; norm_num
  have htpos : 0 < t := ht.pos
  refine ⟨t, ht, htm.trans (Dvd.intro_left 16 hm.symm), ?_, ?_⟩
  · rw [← ho]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne)
  · have hx : ((2 : ZMod q) ^ (16 * t)) * ((2 : ZMod q) ^ (16 * t)) = 1 := by
      rw [← pow_add]
      have h : 16 * t + 16 * t = orderOf (2 : ZMod q) := by rw [ho]; ring
      rw [h]
      exact pow_orderOf_eq_one _
    rcases mul_self_eq_one_iff.mp hx with h | h
    · exfalso
      have h' := orderOf_dvd_of_pow_eq_one h
      rw [ho] at h'
      have := Nat.le_of_dvd (by omega) h'
      omega
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [h]
      ring

/-- The check for one pair `(q, g)`: if `32 * g ∣ q - 1` and `q ∣ 2 ^ (16 * g) + 1`, then the
cofactor `(2 ^ (16 * g) + 1) / (65537 * q)` is an integer that is `2` modulo `3` and is
divisible neither by `65537` nor by `q`. -/
def chk (q g : ℕ) : Bool :=
  if (q - 1) % (32 * g) = 0 ∧ (2 ^ (16 * g) + 1) % q = 0 then
    decide ((2 ^ (16 * g) + 1) % (65537 * q) = 0 ∧
      ((2 ^ (16 * g) + 1) / (65537 * q)) % 3 = 2 ∧
      ((2 ^ (16 * g) + 1) / (65537 * q)) % 65537 ≠ 0 ∧
      ((2 ^ (16 * g) + 1) / (65537 * q)) % q ≠ 0)
  else true

theorem chk_spec {q g : ℕ} (h : chk q g = true) (h1 : (q - 1) % (32 * g) = 0)
    (h2 : (2 ^ (16 * g) + 1) % q = 0) :
    (2 ^ (16 * g) + 1) % (65537 * q) = 0 ∧
      ((2 ^ (16 * g) + 1) / (65537 * q)) % 3 = 2 ∧
      ((2 ^ (16 * g) + 1) / (65537 * q)) % 65537 ≠ 0 ∧
      ((2 ^ (16 * g) + 1) / (65537 * q)) % q ≠ 0 := by
  unfold chk at h
  rw [if_pos ⟨h1, h2⟩] at h
  exact of_decide_eq_true h

/-- A bounded universal quantifier over the naturals, as a boolean. -/
def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

theorem allBelow_spec (f : ℕ → Bool) : ∀ n, allBelow f n = true → ∀ i < n, f i = true := by
  intro n
  induction n with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro h i hi
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
    · exact ih h.2 i h'
    · exact h.1

/-- The finite table: all `q = 96 * j + 2753 < 40422` and all odd `g = 2 * i + 1 < 1264`.
(The pairs that pass the two divisibility tests are `(q, g)` = (2753, 43), (4673, 73),
(5441, 17), (5441, 85), (6977, 109), (8513, 133), (12161, 95), (14657, 229), (19841, 155),
(28097, 439), (29633, 463), (35393, 553), (36161, 565), (36929, 577).) -/
theorem table :
    allBelow (fun j => allBelow (fun i => chk (96 * j + 2753) (2 * i + 1)) 632) 393 = true := by
  decide +kernel

theorem table' {q g : ℕ} (hq1 : 2735 ≤ q) (hq2 : q < 40422) (hq3 : q % 3 = 2) (hg : Odd g)
    (h32 : 32 * g ∣ q - 1) (hd : q ∣ 2 ^ (16 * g) + 1) :
    (2 ^ (16 * g) + 1) % (65537 * q) = 0 ∧
      ((2 ^ (16 * g) + 1) / (65537 * q)) % 3 = 2 ∧
      ((2 ^ (16 * g) + 1) / (65537 * q)) % 65537 ≠ 0 ∧
      ((2 ^ (16 * g) + 1) / (65537 * q)) % q ≠ 0 := by
  have h32q : 32 ∣ q - 1 := (Dvd.intro g rfl).trans h32
  have hgle : 32 * g ≤ q - 1 := Nat.le_of_dvd (by omega) h32
  obtain ⟨j, hj⟩ : ∃ j, q = 96 * j + 2753 := ⟨(q - 2753) / 96, by omega⟩
  obtain ⟨i, hi⟩ : ∃ i, g = 2 * i + 1 := hg
  have hjlt : j < 393 := by omega
  have hilt : i < 632 := by omega
  have h : chk (96 * j + 2753) (2 * i + 1) = true :=
    allBelow_spec _ _ (allBelow_spec _ _ table j hjlt) i hilt
  rw [← hj, ← hi] at h
  exact chk_spec h (Nat.mod_eq_zero_of_dvd h32) (Nat.mod_eq_zero_of_dvd hd)

/-- The whole argument for a natural number `q`. -/
theorem core {q a : ℕ} (hqp : q.Prime) (hq1 : 2735 ≤ q) (hq2 : q < 40422) (hq3 : q % 3 = 2)
    (h32 : a % 32 = 16) (hqd : q ∣ 2 ^ a + 1)
    (hD : ∀ D : ℕ, D ∣ 2 ^ a + 1 → D % 3 = 2 → 65537 ∣ D ∨ q ∣ D) : False := by
  obtain ⟨g, hgo, hga, hgq, hgd⟩ := layer_of_dvd hqp h32 hqd
  obtain ⟨c1, c2, c3, c4⟩ := table' hq1 hq2 hq3 hgo hgq hgd
  have hDdvd : (2 ^ (16 * g) + 1) / (65537 * q) ∣ 2 ^ (16 * g) + 1 :=
    Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero c1)
  have hlayer :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2.cyclotomic_dvd_of_odd_dvd
      h32 hgo hga
  rcases hD _ (hDdvd.trans hlayer) c2 with h | h
  · exact c3 (Nat.mod_eq_zero_of_dvd h)
  · exact c4 (Nat.mod_eq_zero_of_dvd h)

end S52H2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2.H2 := by
  intro q
  refine ⟨0, ?_⟩
  intro n hn hsq S hS hs ha h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hY hcard h32 h65
    hq hSeq h128 n17 n31 n47 n67 hq3 hex hD
  obtain ⟨D0, hD0, -, -, hqD0⟩ := hex
  have hmem : q.val ∈ S := by
    rw [hSeq]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact (S52H2.core ((hS q.val).mp hmem).1 hq q.isLt hq3 h32 (hqD0.trans hD0) hD).elim
