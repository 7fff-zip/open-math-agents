import OMAStatements.S_oeis_a351410
import Mathlib

namespace OMA.P_oeis_a351410

/-- The entry's notion with positivity conditions, used internally. -/
def IsExp (b n k : ℕ) : Prop :=
  0 < b ∧ 0 < n ∧ 0 < k ∧ k < 10 ^ n ∧ b ^ k ≡ k [MOD 10 ^ n]

/-- If p divides b and b^k ≡ k mod p^m with k positive, then p^m divides k. -/
theorem dvd_of_fix {p b k m : ℕ} (hp : p.Prime) (hb : p ∣ b) (hk : 0 < k)
    (h : b ^ k ≡ k [MOD p ^ m]) : p ^ m ∣ k := by
  rcases le_or_gt m k with hmk | hmk
  · have h1 : p ^ m ∣ b ^ k := (pow_dvd_pow p hmk).trans (pow_dvd_pow_of_dvd hb k)
    exact (Nat.modEq_zero_iff_dvd.mp (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr h1)))
  · exfalso
    have h2 : b ^ k ≡ k [MOD p ^ k] := h.of_dvd (pow_dvd_pow p hmk.le)
    have h1 : p ^ k ∣ b ^ k := pow_dvd_pow_of_dvd hb k
    have h3 : p ^ k ∣ k := Nat.modEq_zero_iff_dvd.mp (h2.symm.trans (Nat.modEq_zero_iff_dvd.mpr h1))
    have h4 : k < p ^ k := Nat.lt_pow_self hp.one_lt
    exact absurd (Nat.le_of_dvd hk h3) (not_le.mpr h4)

/-- Shifting the exponent by d does not change b^x mod p^(n+1). -/
theorem shift {p b x d n : ℕ} (hp : p.Prime)
    (h : (¬ p ∣ b ∧ p ^ n * (p - 1) ∣ d) ∨ (p ∣ b ∧ n + 1 ≤ x)) :
    b ^ (x + d) ≡ b ^ x [MOD p ^ (n + 1)] := by
  rcases h with ⟨hb, c, rfl⟩ | ⟨hb, hx⟩
  · have hc : Nat.Coprime b (p ^ (n + 1)) :=
      Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hb).symm
    have ht : b ^ (p ^ n * (p - 1)) ≡ 1 [MOD p ^ (n + 1)] := by
      have := Nat.ModEq.pow_totient hc
      rwa [Nat.totient_prime_pow_succ hp] at this
    calc b ^ (x + p ^ n * (p - 1) * c) = b ^ x * (b ^ (p ^ n * (p - 1))) ^ c := by
          rw [pow_add, pow_mul]
      _ ≡ b ^ x * 1 ^ c [MOD p ^ (n + 1)] := (ht.pow c).mul_left _
      _ = b ^ x := by simp
  · have h1 : p ^ (n + 1) ∣ b ^ x := (pow_dvd_pow p hx).trans (pow_dvd_pow_of_dvd hb x)
    have h2 : p ^ (n + 1) ∣ b ^ (x + d) := h1.trans (pow_dvd_pow b (Nat.le_add_right x d))
    exact (Nat.modEq_zero_iff_dvd.mpr h2).trans (Nat.modEq_zero_iff_dvd.mpr h1).symm

theorem ten_pow (n : ℕ) : 10 ^ n = 2 ^ n * 5 ^ n := by
  rw [← mul_pow]; norm_num

theorem cop (n : ℕ) : Nat.Coprime (2 ^ n) (5 ^ n) :=
  Nat.Coprime.pow _ _ (by norm_num)

/-- Combination of the two primes. -/
theorem shift10 {b x d n : ℕ} (hd : 10 ^ n ∣ d)
    (h2 : 2 ∣ b → n + 1 ≤ x) (h5 : 5 ∣ b → n + 1 ≤ x) (hn : 5 ∣ b ∨ 2 ≤ n) :
    b ^ (x + d) ≡ b ^ x [MOD 10 ^ (n + 1)] := by
  rw [ten_pow (n + 1)]
  refine (Nat.modEq_and_modEq_iff_modEq_mul (cop (n + 1))).mp ⟨?_, ?_⟩
  · refine shift Nat.prime_two ?_
    by_cases hb : 2 ∣ b
    · exact Or.inr ⟨hb, h2 hb⟩
    · refine Or.inl ⟨hb, ?_⟩
      simp only [Nat.add_one_sub_one, mul_one]
      exact (Dvd.intro _ (ten_pow n).symm).trans hd
  · refine shift Nat.prime_five ?_
    by_cases hb : 5 ∣ b
    · exact Or.inr ⟨hb, h5 hb⟩
    · refine Or.inl ⟨hb, ?_⟩
      have hn2 : 2 ≤ n := hn.resolve_left hb
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn2
      refine dvd_trans ?_ hd
      rw [ten_pow (2 + m)]
      refine ⟨2 ^ m, ?_⟩
      rw [pow_add 2 2 m]; ring

/-- A positive fixed point with p | b has exponent above the level. -/
theorem big_of_fix {p b k m : ℕ} (hp : p.Prime) (hb : p ∣ b) (hk : 0 < k)
    (h : b ^ k ≡ k [MOD p ^ m]) : m + 1 ≤ k :=
  (Nat.lt_pow_self hp.one_lt).trans_le (Nat.le_of_dvd hk (dvd_of_fix hp hb hk h))

theorem two_dvd (n : ℕ) : 2 ^ n ∣ 10 ^ n := Dvd.intro _ (ten_pow n).symm
theorem five_dvd (n : ℕ) : 5 ^ n ∣ 10 ^ n := Dvd.intro_left _ (ten_pow n).symm

/-- Existence: the last n+1 digits of b^k are expomorphic. -/
theorem up {b n k : ℕ} (hn : 5 ∣ b ∨ 2 ≤ n) (h : IsExp b n k) :
    IsExp b (n + 1) (b ^ k % 10 ^ (n + 1)) := by
  obtain ⟨hb, hn0, hk, hlt, hfix⟩ := h
  set K := b ^ k % 10 ^ (n + 1) with hK
  have hKmod : K ≡ b ^ k [MOD 10 ^ (n + 1)] := Nat.mod_modEq _ _
  have hKk : K ≡ k [MOD 10 ^ n] := (hKmod.of_dvd (pow_dvd_pow 10 (Nat.le_succ n))).trans hfix
  have hKk' : K % 10 ^ n = k := by
    have := hKk
    unfold Nat.ModEq at this
    rw [this, Nat.mod_eq_of_lt hlt]
  have hdecomp : K = k + 10 ^ n * (K / 10 ^ n) := by
    have := Nat.mod_add_div K (10 ^ n)
    rw [hKk'] at this
    exact this.symm
  have hKpos : 0 < K := by
    rw [hdecomp]; exact Nat.add_pos_left hk _
  refine ⟨hb, Nat.succ_pos n, hKpos, Nat.mod_lt _ (by positivity), ?_⟩
  have hs : b ^ (k + 10 ^ n * (K / 10 ^ n)) ≡ b ^ k [MOD 10 ^ (n + 1)] :=
    shift10 (Dvd.intro _ rfl)
      (fun h2 => big_of_fix Nat.prime_two h2 hk (hfix.of_dvd (two_dvd n)))
      (fun h5 => big_of_fix Nat.prime_five h5 hk (hfix.of_dvd (five_dvd n))) hn
  rw [← hdecomp] at hs
  exact hs.trans hKmod.symm
end OMA.P_oeis_a351410

theorem OMA.solution : type_of% @OMA.S_oeis_a351410.main := by
  intro n k hn h
  obtain ⟨hlt, heq⟩ := h
  have hn2 : 2 ≤ n := by
    by_contra hc
    have h1 : n = 1 := by omega
    subst h1
    norm_num at hlt
    revert heq
    interval_cases k <;> decide
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exfalso
      have h1 : (1 : ℕ) < 10 ^ n := Nat.one_lt_pow (by omega) (by norm_num)
      rw [pow_zero, Nat.mod_eq_of_lt h1] at heq
      exact absurd heq (by norm_num)
    · exact hk
  have h' : OMA.P_oeis_a351410.IsExp 8 n k :=
    ⟨by norm_num, by omega, hk, hlt, by unfold Nat.ModEq; rw [heq, Nat.mod_eq_of_lt hlt]⟩
  have r := OMA.P_oeis_a351410.up (Or.inr hn2) h'
  obtain ⟨_, _, _, r4, r5⟩ := r
  refine ⟨r4, ?_⟩
  have := r5
  unfold Nat.ModEq at this
  rw [this, Nat.mod_eq_of_lt r4]
