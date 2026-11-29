import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4

/-! A square-divisor sieve on a factorial progression reduces the cofactor
condition to testing prime divisibility of a single central binomial coefficient
at each endpoint. The cutoff exceeds twice the window length, so doubling
each offset produces no carry in the units digit. -/

-- Credit: @bennybuoy
-- The square-divisor bound is the square sieve of Erdos396.erdos_396.R2.

namespace OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R2

open Finset

/-- Upper bound for parameters at which a large prime occurs twice in a shift.
Each shift gives at most T / p² + 1 hits, and p is at most the square root
of the largest endpoint. -/
def H1 : Prop :=
  ∀ k B T : ℕ, 2 * (k + 1) ≤ B →
    let M := B.factorial ^ 2
    ∃ bad : Finset ℕ, bad.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) ∧
      ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        p ^ 2 ∣ M * (t + 1) - 1 - i → t ∈ bad

/-- Count endpoints where every large prime factor of the window divides
the central binomial coefficient of the endpoint at least once. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B T : ℕ, 2 * (k + 1) ≤ B ∧
    let M := B.factorial ^ 2
    ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        let n := M * (t + 1) - 1
        p ∣ n - i → p ∣ n.centralBinom

lemma squarefree_carry {x p : ℕ} (hp : p.Prime) (hx : x ≠ 0)
    (hd : p ∣ x) (hs : ¬ p ^ 2 ∣ x)
    (hc : p ∣ (x / p).centralBinom) :
    let v := padicValNat p x
    let m := x / p ^ v
    v ≤ ((Ico 1 (2 * m + 1)).filter fun j => p ^ j ≤ 2 * (m % p ^ j)).card := by
  let : Fact p.Prime := ⟨hp⟩
  have hv : padicValNat p x = 1 := by
    have h₁ := (padicValNat_dvd_iff_le hx).mp (show p ^ 1 ∣ x by simpa using hd)
    have h₂ : ¬ 2 ≤ padicValNat p x := fun h => hs ((padicValNat_dvd_iff_le hx).mpr h)
    omega
  dsimp only
  rw [hv, pow_one]
  let m := x / p
  have hc' : 1 ≤ padicValNat p m.centralBinom :=
    (padicValNat_dvd_iff_le (Nat.centralBinom_ne_zero m)).mp (by simpa using hc : p ^ 1 ∣ m.centralBinom)
  rw [Nat.centralBinom_eq_two_mul_choose, padicValNat_choose (by omega : m ≤ 2 * m)
    (Nat.lt_succ_of_le (Nat.log_le_self p (2 * m))), show 2 * m - m = m by omega] at hc'
  simpa only [two_mul, m] using hc'

lemma cofactor_dvd_of_endpoint {n p i : ℕ} (hp : p.Prime)
    (hi : i ≤ n) (hsmall : 2 * i < p) (hd : p ∣ n - i)
    (hc : p ∣ n.centralBinom) : p ∣ ((n - i) / p).centralBinom := by
  let : Fact p.Prime := ⟨hp⟩
  let m := (n - i) / p
  have hm : p * m = n - i := Nat.mul_div_cancel' hd
  have hform : n = i + p * m := by omega
  have hdouble : 2 * n = 2 * i + p * (2 * m) := by rw [hform]; ring
  have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := 2 * n) (k := n)
  have hzero := Nat.modEq_zero_iff_dvd.mpr hc
  rw [Nat.centralBinom_eq_two_mul_choose] at hzero
  have hprod := Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans hzero)
  have h₁ : n % p = i := by rw [hform, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h₂ : (2 * n) % p = 2 * i := by
    rw [hdouble, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall]
  have h₃ : n / p = m := by
    rw [hform, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add]
  have h₄ : (2 * n) / p = 2 * m := by
    rw [hdouble, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hsmall, zero_add]
  rw [h₁, h₂, h₃, h₄] at hprod
  rcases hp.dvd_mul.mp hprod with hlo | hhi
  · have hf : p ∣ (2 * i).factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial (show i ≤ 2 * i by omega)]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hlo _) _
    exact (hsmall.not_ge (hp.dvd_factorial.mp hf)).elim
  · simpa only [Nat.centralBinom_eq_two_mul_choose, m] using hhi

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R4.H3 := by
  intro hsieve hcount k
  obtain ⟨B, T, hB, G, hGT, hsize, hgood⟩ := hcount k
  obtain ⟨bad, hb, hbad⟩ := hsieve k B T hB
  obtain ⟨t, ht, hnot⟩ := Finset.not_subset.mp
    (show ¬ G ⊆ bad from fun h => (hb.trans_lt hsize).not_ge (card_le_card h))
  let M := B.factorial ^ 2
  let n := M * (t + 1) - 1
  have hfac : B ≤ B.factorial := Nat.self_le_factorial B
  have hM : B ≤ M := hfac.trans (by dsimp [M]; nlinarith [Nat.factorial_pos B])
  have hn : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hk : k < n := by dsimp [n]; omega
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show k + 1 ≤ B by omega)
  have hdpos : 0 < d := by
    have := Nat.factorial_pos B
    by_contra! hz
    simp [show d = 0 by omega] at hd
    omega
  have heq : (k + 1).factorial ^ 2 * ((d ^ 2 * (t + 1) - 1) + 1) = M * (t + 1) := by
    rw [Nat.sub_add_cancel (show 1 ≤ d ^ 2 * (t + 1) from Nat.succ_le_of_lt (by positivity))]
    dsimp [M]
    rw [hd]
    ring
  refine ⟨d ^ 2 * (t + 1) - 1, ?_⟩
  dsimp only
  rw [heq]
  refine ⟨hk, ?_⟩
  intro i hi p hp hkp hdvd
  change p ∣ n - i at hdvd
  have hlarge : B < p := by
    by_contra! hle
    have hf := hp.dvd_factorial.mpr hle
    have hdiv : p ∣ M * (t + 1) :=
      dvd_mul_of_dvd_left (dvd_pow hf (by decide : 2 ≠ 0)) _
    have he : (n - i) + (i + 1) = M * (t + 1) := by dsimp [n]; omega
    rw [← he] at hdiv
    have hpi := Nat.le_of_dvd (Nat.succ_pos i) ((Nat.dvd_add_iff_right hdvd).mpr hdiv)
    omega
  have hsq : ¬ p ^ 2 ∣ n - i := fun h =>
    hnot (hbad t (mem_range.mp (hGT ht)) i hi p hp hlarge h)
  have hc := hgood t ht i hi p hp hlarge hdvd
  exact squarefree_carry hp (show n - i ≠ 0 by omega) hdvd hsq
    (cofactor_dvd_of_endpoint hp (by omega) (by omega) hdvd hc)

end OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R2
