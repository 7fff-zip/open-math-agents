import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1

/-!
# Bounded-support finiteness, Mersenne-leaf count and support-from-leaves split

Reduction of `Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R1.H2` (single even-power core `c = q ^ e`, odd-exponent witnesses with the 3-adic and cyclotomic invariants of R1).

For a witness `(a, S)` every odd prime of `1 + p` (`p ∈ S`) is `q` or lies in `S`, and every prime
of `S` is used exactly once on the left of the balance, so `S` is a forest whose leaves are the
primes with `1 + p = 2 ^ x * q ^ y`. At most `e` leaves have `q ∣ 1 + p` (the `q`-adic budget), so
the leaves are boundedly many exactly when the Mersenne leaves `M = {t ∈ S | 1 + t = 2 ^ x}` are.

* `H1` (**proved below**, `H1_holds`): for an odd `c > 1` and any `s`, only finitely many `a` admit
  a set `S` of at most `s` odd numbers with `(1 + 2^a)(1 + c) ∏ (1 + p) = 2^(a+1) c ∏ p`.
  This is the Dickson–Kanold finiteness for bounded support: `∏ (1 + 1/p) = 2c/(1+c) · 2^a/(1+2^a)`
  tends to `2c/(1+c)` from below, products over at most `s` odd numbers stay a fixed distance below
  that value (induction on `s`, splitting off the largest element), and the value itself is never
  attained (`v₂` of `(1+c) ∏ (1+p)` is at least `1 + |F|`, while `v₂(2c ∏ p) = 1`).
* `H2`: a uniform bound on the Mersenne leaves `M` (the open count of the fixed-core approach).
* `H3`: for each bound on `M`, a uniform bound on `|S|` (the single-child chains `p' + 1 = 2^x p`).

`main` combines them: `H2` and `H3` bound `|S|`, then `H1` makes the set of `a` finite.
-/

-- Credit: @usjpin

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R1

open Finset

/-- `H1` (proved below as `H1_holds`): finiteness for bounded support. For an odd `c > 1` and any
`s`, only finitely many `a` admit a set `S` of at most `s` odd numbers with
`(1 + 2^a)(1 + c) ∏ (1 + p) = 2^(a+1) c ∏ p`. -/
def H1 : Prop :=
  ∀ c s : ℕ, Odd c → 1 < c →
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ s ∧ (∀ p ∈ S, Odd p) ∧
      (1 + 2 ^ a) * (1 + c) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * (∏ p ∈ S, p)}.Finite

/-- `H2`: a uniform bound on the Mersenne leaves `{t ∈ S | 1 + t = 2^x}` of the witnesses. -/
def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 2 ≤ e → Even e → q ^ e ≠ 9 →
    (1 + q ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      5 ≤ a → Odd a →
      (q ≠ 3 → ¬ 3 ∣ a ∧
        (a.primeFactors.filter (fun d => d % 6 = 5)).card ≤ (if q % 3 = 2 then 1 else 0)) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) →
      4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (S.filter (fun p => p % 3 = 2)).card ≤ (if q = 3 then e else 1) →
      (q ≠ 3 → 3 ∈ S ∧ ∀ p ∈ S, p % 3 ≠ 2) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) →
      (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
      (S.filter (fun t => ordCompl[2] (1 + t) = 1)).card ≤ L

/-- `H3`: for every bound on the Mersenne leaves, a uniform bound on the support `S`. -/
def H3 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 2 ≤ e → Even e → q ^ e ≠ 9 →
    (1 + q ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∀ L : ℕ, ∃ s : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      5 ≤ a → Odd a →
      (q ≠ 3 → ¬ 3 ∣ a ∧
        (a.primeFactors.filter (fun d => d % 6 = 5)).card ≤ (if q % 3 = 2 then 1 else 0)) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) →
      4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (S.filter (fun p => p % 3 = 2)).card ≤ (if q = 3 then e else 1) →
      (q ≠ 3 → 3 ∈ S ∧ ∀ p ∈ S, p % 3 ≠ 2) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) →
      (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
      (S.filter (fun t => ordCompl[2] (1 + t) = 1)).card ≤ L →
      S.card ≤ s

/-- `(∏ (1 + 1/p)) * ∏ p = ∏ (1 + p)` over a finset of nonzero naturals, in `ℚ`. -/
lemma prod_inv_mul (S : Finset ℕ) (h : ∀ p ∈ S, p ≠ 0) :
    (∏ p ∈ S, (1 + 1 / (p : ℚ))) * (∏ p ∈ S, (p : ℚ)) = ∏ p ∈ S, (1 + (p : ℚ)) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro p hp
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast h p hp
  field_simp
  ring

/-- The product of odd naturals is odd. -/
lemma odd_prod_of_odd (F : Finset ℕ) (hF : ∀ p ∈ F, Odd p) : Odd (∏ p ∈ F, p) :=
  Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one hF

/-- No finite set of odd numbers has `∏ (1 + 1/p) = 2c/(1+c)` for odd `c > 1`
(2-adic parity: the left side would need `v₂ = 1`). -/
lemma no_exact (c : ℕ) (hc : Odd c) (hc1 : 1 < c) (F : Finset ℕ) (hF : ∀ p ∈ F, Odd p) :
    (∏ p ∈ F, (1 + 1 / (p : ℚ))) ≠ 2 * c / (1 + c) := by
  intro h
  have hpos : ∀ p ∈ F, p ≠ 0 := fun p hp => (hF p hp).pos.ne'
  have hc0 : (1 + (c : ℚ)) ≠ 0 := by positivity
  have hXc : (∏ p ∈ F, (1 + 1 / (p : ℚ))) * (1 + c) = 2 * c := by
    rw [h]; field_simp
  have hQ : (∏ p ∈ F, (1 + (p : ℚ))) * (1 + c) = 2 * c * ∏ p ∈ F, (p : ℚ) := by
    rw [← prod_inv_mul F hpos]
    calc (∏ p ∈ F, (1 + 1 / (p : ℚ))) * (∏ p ∈ F, (p : ℚ)) * (1 + c)
        = ((∏ p ∈ F, (1 + 1 / (p : ℚ))) * (1 + c)) * (∏ p ∈ F, (p : ℚ)) := by ring
      _ = 2 * c * ∏ p ∈ F, (p : ℚ) := by rw [hXc]
  have hN : (∏ p ∈ F, (1 + p)) * (1 + c) = 2 * (c * ∏ p ∈ F, p) := by
    have : (∏ p ∈ F, (1 + p)) * (1 + c) = 2 * c * ∏ p ∈ F, p := by
      apply @Nat.cast_injective ℚ _ _
      push_cast
      exact hQ
    rw [this, mul_assoc]
  have hodd : Odd (c * ∏ p ∈ F, p) := hc.mul (odd_prod_of_odd F hF)
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · subst hFe
    simp at hN
    omega
  · obtain ⟨p0, hp0⟩ := hFne
    have h2p : 2 ∣ 1 + p0 := by
      obtain ⟨k, hk⟩ := hF p0 hp0
      exact ⟨k + 1, by omega⟩
    have h2c : 2 ∣ 1 + c := by
      obtain ⟨k, hk⟩ := hc
      exact ⟨k + 1, by omega⟩
    have h2prod : 2 ∣ ∏ p ∈ F, (1 + p) :=
      h2p.trans (Finset.dvd_prod_of_mem (fun p => 1 + p) hp0)
    have h4 : 2 * 2 ∣ (∏ p ∈ F, (1 + p)) * (1 + c) := mul_dvd_mul h2prod h2c
    rw [hN] at h4
    generalize c * ∏ p ∈ F, p = Y at h4 hodd
    obtain ⟨t, ht⟩ := hodd
    obtain ⟨k, hk⟩ := h4
    omega

/-- Gap lemma (Dickson-Kanold type): products `∏ (1 + 1/p)` over at most `s` odd numbers stay a
fixed distance below `2c/(1+c)` whenever they do not exceed it. -/
lemma gap (c : ℕ) (hc : Odd c) (hc1 : 1 < c) :
    ∀ s : ℕ, ∃ ε : ℚ, 0 < ε ∧ ∀ F : Finset ℕ, F.card ≤ s → (∀ p ∈ F, Odd p) →
      (2 * c / (1 + c) : ℚ) - ε < ∏ p ∈ F, (1 + 1 / (p : ℚ)) →
      ∏ p ∈ F, (1 + 1 / (p : ℚ)) ≤ 2 * c / (1 + c) → False := by
  classical
  have hc0 : (0 : ℚ) < 1 + c := by positivity
  have hc1' : (1 : ℚ) < c := by exact_mod_cast hc1
  have hr1 : (1 : ℚ) < 2 * c / (1 + c) := by
    rw [lt_div_iff₀ hc0]; linarith
  have hr2 : (2 * c / (1 + c) : ℚ) < 2 := by
    rw [div_lt_iff₀ hc0]; linarith
  intro s
  induction s with
  | zero =>
    refine ⟨2 * c / (1 + c) - 1, by linarith, ?_⟩
    intro F hF _ hlow _
    have : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hF)
    subst this
    simp at hlow
  | succ s ih =>
    obtain ⟨ε, hε, hF⟩ := ih
    set r : ℚ := 2 * c / (1 + c) with hr
    obtain ⟨M, hM⟩ := exists_nat_gt (4 / ε)
    set G : Finset (Finset ℕ) := ((Finset.range (M + 1)).powerset.filter
      (fun F : Finset ℕ => (∀ p ∈ F, Odd p) ∧ ∏ p ∈ F, (1 + 1 / ((p : ℕ) : ℚ)) < r)) with hG
    obtain ⟨g, hg0, hg⟩ : ∃ g : ℚ, 0 < g ∧ ∀ F ∈ G, g ≤ r - ∏ p ∈ F, (1 + 1 / (p : ℚ)) := by
      rcases G.eq_empty_or_nonempty with hGe | hGne
      · exact ⟨1, one_pos, by simp [hGe]⟩
      · obtain ⟨F0, hF0, hmin⟩ := G.exists_min_image
          (fun F => r - ∏ p ∈ F, (1 + 1 / (p : ℚ))) hGne
        refine ⟨r - ∏ p ∈ F0, (1 + 1 / (p : ℚ)), ?_, hmin⟩
        have := (Finset.mem_filter.mp hF0).2.2
        linarith
    refine ⟨min (ε / 2) g, lt_min (by linarith) hg0, ?_⟩
    intro F hcard hodd hlow hup
    have hmin1 : min (ε / 2) g ≤ ε / 2 := min_le_left _ _
    have hmin2 : min (ε / 2) g ≤ g := min_le_right _ _
    have hne_r : ∏ p ∈ F, (1 + 1 / (p : ℚ)) ≠ r := no_exact c hc hc1 F hodd
    have hlt : ∏ p ∈ F, (1 + 1 / (p : ℚ)) < r := lt_of_le_of_ne hup hne_r
    by_cases hcs : F.card ≤ s
    · exact hF F hcs hodd (by linarith) hup
    · have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
      have hmF : F.max' hFne ∈ F := F.max'_mem hFne
      by_cases hmM : F.max' hFne ≤ M
      · have hsub : F ⊆ Finset.range (M + 1) := fun p hp =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le ((F.le_max' p hp).trans hmM))
        have hFG : F ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hodd, hlt⟩
        have := hg F hFG
        linarith
      · push_neg at hmM
        set m := F.max' hFne with hm
        have hcardF' : (F.erase m).card ≤ s := by
          rw [Finset.card_erase_of_mem hmF]; omega
        have hoddF' : ∀ p ∈ F.erase m, Odd p := fun p hp => hodd p (Finset.mem_of_mem_erase hp)
        have hprod : (1 + 1 / (m : ℚ)) * ∏ p ∈ F.erase m, (1 + 1 / (p : ℚ)) =
            ∏ p ∈ F, (1 + 1 / (p : ℚ)) :=
          Finset.mul_prod_erase F (fun p => 1 + 1 / (p : ℚ)) hmF
        have hm0 : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
        have hinv0 : (0 : ℚ) ≤ 1 / (m : ℚ) := by positivity
        have hF'pos : 0 < ∏ p ∈ F.erase m, (1 + 1 / (p : ℚ)) :=
          Finset.prod_pos (fun p _ => by positivity)
        have hF'le : ∏ p ∈ F.erase m, (1 + 1 / (p : ℚ)) ≤ ∏ p ∈ F, (1 + 1 / (p : ℚ)) := by
          rw [← hprod]; nlinarith
        apply hF (F.erase m) hcardF' hoddF' _ (hF'le.trans hup)
        by_contra hcon
        push_neg at hcon
        have hMm : (M : ℚ) < m := by exact_mod_cast hmM
        have h4m : 4 < ε * m := by
          have h1 : 4 / ε < m := lt_trans hM hMm
          rw [div_lt_iff₀ hε] at h1
          linarith
        have h1m : 1 / (m : ℚ) < ε / 4 := by
          rw [div_lt_iff₀ hm0]; linarith
        have hX2 : ∏ p ∈ F.erase m, (1 + 1 / (p : ℚ)) ≤ 2 := by linarith
        have key : (∏ p ∈ F.erase m, (1 + 1 / (p : ℚ))) * (1 / (m : ℚ)) ≤ 2 * (1 / (m : ℚ)) :=
          mul_le_mul_of_nonneg_right hX2 hinv0
        have hbound : ∏ p ∈ F, (1 + 1 / (p : ℚ)) ≤ (r - ε) + 2 * (1 / (m : ℚ)) := by
          rw [← hprod]
          nlinarith
        linarith

/-- Finiteness for bounded support: for an odd `c > 1` and any `s`, only finitely many `a` admit
a set `S` of at most `s` odd numbers with `(1+2^a)(1+c)∏(1+p) = 2^(a+1) c ∏ p`. -/
theorem H1_holds : H1 := by
  intro c s hc hc1
  obtain ⟨ε, hε, hgap⟩ := gap c hc hc1 s
  obtain ⟨A, hA⟩ := pow_unbounded_of_one_lt (2 / ε) (by norm_num : (1 : ℚ) < 2)
  apply (Set.finite_lt_nat A).subset
  intro a ha
  obtain ⟨S, hcard, hodd, hbal⟩ := ha
  show a < A
  by_contra hge
  push_neg at hge
  have hpos : ∀ p ∈ S, p ≠ 0 := fun p hp => (hodd p hp).pos.ne'
  have hX := prod_inv_mul S hpos
  have hbalQ : ((1 : ℚ) + 2 ^ a) * (1 + c) * (∏ p ∈ S, (1 + (p : ℚ))) =
      2 ^ (a + 1) * c * (∏ p ∈ S, (p : ℚ)) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) hbal
    push_cast at h
    exact h
  have hP : (∏ p ∈ S, (p : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => by exact_mod_cast hpos p hp)
  have ht0 : (0 : ℚ) < 2 ^ a := by positivity
  have ht1 : (0 : ℚ) < 1 + 2 ^ a := by positivity
  have hc0 : (0 : ℚ) < 1 + c := by positivity
  have hcpos : (0 : ℚ) < c := by exact_mod_cast (show 0 < c by omega)
  have hXval : (∏ p ∈ S, (1 + 1 / (p : ℚ))) * ((1 + 2 ^ a) * (1 + c)) = 2 * 2 ^ a * c := by
    have h2 : ((∏ p ∈ S, (1 + 1 / (p : ℚ))) * ((1 + 2 ^ a) * (1 + c))) * (∏ p ∈ S, (p : ℚ)) =
        (2 * 2 ^ a * c) * (∏ p ∈ S, (p : ℚ)) := by
      calc ((∏ p ∈ S, (1 + 1 / (p : ℚ))) * ((1 + 2 ^ a) * (1 + c))) * (∏ p ∈ S, (p : ℚ))
          = ((1 : ℚ) + 2 ^ a) * (1 + c) *
              ((∏ p ∈ S, (1 + 1 / (p : ℚ))) * (∏ p ∈ S, (p : ℚ))) := by ring
        _ = ((1 : ℚ) + 2 ^ a) * (1 + c) * (∏ p ∈ S, (1 + (p : ℚ))) := by rw [hX]
        _ = 2 ^ (a + 1) * c * (∏ p ∈ S, (p : ℚ)) := hbalQ
        _ = (2 * 2 ^ a * c) * (∏ p ∈ S, (p : ℚ)) := by rw [pow_succ]; ring
    exact mul_right_cancel₀ hP h2
  have htA : (2 : ℚ) ^ A ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) hge
  have hεt : 2 < ε * 2 ^ a := by
    rw [div_lt_iff₀ hε] at hA
    nlinarith [mul_le_mul_of_nonneg_right htA hε.le]
  have hεtc : 2 * c < ε * 2 ^ a * c := by nlinarith [mul_lt_mul_of_pos_right hεt hcpos]
  apply hgap S hcard hodd
  · -- r - ε < X
    have hgoal : 2 * (c : ℚ) - ε * (1 + c) < (∏ p ∈ S, (1 + 1 / (p : ℚ))) * (1 + c) := by
      by_contra hneg
      push_neg at hneg
      have hmul := mul_le_mul_of_nonneg_right hneg ht1.le
      nlinarith [mul_pos hε hcpos, mul_pos hε ht0]
    have hc0' : (1 + (c : ℚ)) ≠ 0 := hc0.ne'
    have : (2 * c / (1 + c) : ℚ) - ε = (2 * c - ε * (1 + c)) / (1 + c) := by
      field_simp
    rw [this, div_lt_iff₀ hc0]
    exact hgoal
  · -- X ≤ r
    rw [le_div_iff₀ hc0]
    by_contra hneg
    push_neg at hneg
    have hmul := mul_lt_mul_of_pos_right hneg ht1
    nlinarith

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 q e hq hq2 he heven hq9 hmod hsq
  obtain ⟨L, hL⟩ := h2 q e hq hq2 he heven hq9 hmod hsq
  obtain ⟨s, hs⟩ := h3 q e hq hq2 he heven hq9 hmod hsq L
  have hodd : Odd (q ^ e) := (hq.odd_of_ne_two hq2).pow
  have hgt : 1 < q ^ e := Nat.one_lt_pow (by omega) hq.one_lt
  refine (h1 (q ^ e) s hodd hgt).subset ?_
  intro a ha
  obtain ⟨h5, hoddA, h3c, hsqa, hcop, S, hS4, hSsub, hSprime, hmod3, hq3, hseed1, hseed2, hbal⟩ := ha
  have hleaf := hL a S h5 hoddA h3c hsqa hcop hS4 hSsub hSprime hmod3 hq3 hseed1 hseed2 hbal
  have hcard := hs a S h5 hoddA h3c hsqa hcop hS4 hSsub hSprime hmod3 hq3 hseed1 hseed2 hbal hleaf
  exact ⟨S, hcard, fun p hp => (hSprime p hp).1.odd_of_ne_two (hSprime p hp).2.1, hbal⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R1
