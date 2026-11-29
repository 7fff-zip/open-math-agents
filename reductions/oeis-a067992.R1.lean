import OMAStatements.S_oeis_a067992

namespace OMA.R_oeis_a067992_R1
open OMA.S_oeis_a067992

/-- Binary dilation: the least absent primitive neighbor of 2*x
is less than twice the least absent primitive neighbor of x. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (n : ℕ), a 0 = 1 →
    (∀ k, 0 < k → k < n → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →
    (∀ k, k + 1 < n → Nat.Coprime (a k) (a (k + 1))) →
    ∀ x y : ℕ, 0 < x → 0 < y → Nat.Coprime x y →
      (∀ k, 0 < k → k < n → ratio (a k) (a (k - 1)) ≠ ratio y x) →
      ∃ z : ℕ, 0 < z ∧ z < 2 * y ∧ Nat.Coprime (2 * x) z ∧
        ∀ k, 0 < k → k < n → ratio (a k) (a (k - 1)) ≠ ratio z (2 * x)

/-- Odd prime dilation: the corresponding estimate for every odd prime. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (n : ℕ), a 0 = 1 →
    (∀ k, 0 < k → k < n → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →
    (∀ k, k + 1 < n → Nat.Coprime (a k) (a (k + 1))) →
    ∀ p x y : ℕ, Nat.Prime p → 2 < p → 0 < x → 0 < y → Nat.Coprime x y →
      (∀ k, 0 < k → k < n → ratio (a k) (a (k - 1)) ≠ ratio y x) →
      ∃ z : ℕ, 0 < z ∧ z < p * y ∧ Nat.Coprime (p * x) z ∧
        ∀ k, 0 < k → k < n → ratio (a k) (a (k - 1)) ≠ ratio z (p * x)

lemma ratio_scale (d x y : ℕ) (hd : 0 < d) :
    ratio (d * y) (d * x) = ratio y x := by
  unfold ratio
  push_cast
  have h : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  rw [mul_div_mul_left _ _ h, mul_div_mul_left _ _ h]

lemma composite_dilation
    (a : ℕ → ℕ) (n : ℕ)
    (hprime : ∀ p x y : ℕ, Nat.Prime p → 0 < x → 0 < y → Nat.Coprime x y →
      (∀ k, 0 < k → k < n → ratio (a k) (a (k - 1)) ≠ ratio y x) →
      ∃ z : ℕ, 0 < z ∧ z < p * y ∧ Nat.Coprime (p * x) z ∧
        ∀ k, 0 < k → k < n → ratio (a k) (a (k - 1)) ≠ ratio z (p * x)) :
    ∀ d : ℕ, 0 < d → ∀ x y : ℕ, 0 < x → 0 < y → Nat.Coprime x y →
      (∀ k, 0 < k → k < n → ratio (a k) (a (k - 1)) ≠ ratio y x) →
      ∃ z : ℕ, 0 < z ∧ z ≤ d * y ∧ (1 < d → z < d * y) ∧ Nat.Coprime (d * x) z ∧
        ∀ k, 0 < k → k < n → ratio (a k) (a (k - 1)) ≠ ratio z (d * x) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd x y hx hy hco hf
    by_cases hd1 : d = 1
    · subst d
      exact ⟨y, hy, by simp, by omega, by simpa, by simpa⟩
    · obtain ⟨p, hp, q, hq⟩ := Nat.exists_prime_and_dvd hd1
      have hqpos : 0 < q := by
        by_contra! hh
        have : q = 0 := by omega
        simp [this] at hq
        omega
      have hq_lt : q < d := by
        rw [hq]
        nlinarith [hp.two_le, hqpos]
      obtain ⟨z, hz, hzle, _, hzco, hzf⟩ := ih q hq_lt hqpos x y hx hy hco hf
      obtain ⟨w, hw, hwl, hwco, hwf⟩ := hprime p (q*x) z hp (Nat.mul_pos hqpos hx) hz hzco hzf
      have hscale : p * (q * x) = d * x := by rw [hq, mul_assoc]
      rw [hscale] at hwco hwf
      have hwlt : w < d * y := by
        rw [hq, mul_assoc]
        exact lt_of_lt_of_le hwl (Nat.mul_le_mul_left p hzle)
      exact ⟨w, hw, Nat.le_of_lt hwlt, fun _ => hwlt, hwco, hwf⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a067992.main := by
  intro h2 hodd a ha hg n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hprev : ∀ k, k + 1 < n + 1 → Nat.Coprime (a k) (a (k + 1)) :=
      fun k hk => ih k (by omega)
    have hpre : ∀ k, 0 < k → k < n + 1 → 0 < a k ∧ Admissible a k (a k) ∧
        ∀ m, 0 < m → m < a k → ¬ Admissible a k m :=
      fun k hk _ => hg k hk
    have hp : ∀ p x y : ℕ, Nat.Prime p → 0 < x → 0 < y → Nat.Coprime x y →
        (∀ k, 0 < k → k < n + 1 → ratio (a k) (a (k - 1)) ≠ ratio y x) →
        ∃ z : ℕ, 0 < z ∧ z < p * y ∧ Nat.Coprime (p * x) z ∧
          ∀ k, 0 < k → k < n + 1 → ratio (a k) (a (k - 1)) ≠ ratio z (p * x) := by
      intro p x y hp hx hy hc hf
      by_cases hp2 : p = 2
      · subst p
        exact h2 a (n+1) ha hpre hprev x y hx hy hc hf
      · exact hodd a (n+1) ha hpre hprev p x y hp (by have := hp.two_le; omega) hx hy hc hf
    have hapos : 0 < a n := by
      by_cases hn : n = 0
      · simp [hn, ha]
      · exact (hg n (by omega)).1
    obtain ⟨hbpos, hbfresh, hminimal⟩ := hg (n+1) (by omega)
    by_contra hbad
    let d := Nat.gcd (a n) (a (n+1))
    have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hapos
    have hdgt : 1 < d := by
      change Nat.gcd (a n) (a (n+1)) ≠ 1 at hbad
      omega
    let x := a n / d
    let y := a (n+1) / d
    have hx_eq : d * x = a n := by
      dsimp [x]
      rw [Nat.mul_comm]
      exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hy_eq : d * y = a (n+1) := by
      dsimp [y]
      rw [Nat.mul_comm]
      exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hx : 0 < x := Nat.pos_of_ne_zero (fun hx0 => by
      rw [hx0, mul_zero] at hx_eq
      exact (Nat.ne_of_gt hapos) hx_eq.symm)
    have hy : 0 < y := Nat.pos_of_ne_zero (fun hy0 => by
      rw [hy0, mul_zero] at hy_eq
      exact (Nat.ne_of_gt hbpos) hy_eq.symm)
    have hxy : Nat.Coprime x y :=
      Nat.coprime_div_gcd_div_gcd hd
    have hf : ∀ k, 0 < k → k < n+1 → ratio (a k) (a (k - 1)) ≠ ratio y x := by
      have hr := ratio_scale d x y hd
      rw [hx_eq, hy_eq] at hr
      intro k hk hkn
      rw [← hr]
      exact hbfresh k hk hkn
    obtain ⟨z, hz, _, hzlt, _, hzf⟩ := composite_dilation a (n+1) hp d hd x y hx hy hxy hf
    rw [hx_eq] at hzf
    have hzlt' : z < a (n+1) := by simpa [hy_eq] using hzlt hdgt
    apply hminimal z hz hzlt'
    exact hzf
end OMA.R_oeis_a067992_R1
