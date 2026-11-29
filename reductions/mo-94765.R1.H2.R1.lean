import OMAReductions.R_mo_94765_R1

/-!
# Separating decimal digit sums by a pair of multipliers
Split a power of ten into two multipliers. If the smaller input is below
10^k, their products with it sum to a number of at most k+w digits.
The larger input can be distinguished by attaining k+w carries.
-/
namespace OMA.R_mo_94765_R1_H2_R1
open OMA.S_mo_94765
open OMA.R_mo_94765_R1 (ds_split ds_block ds_small)

lemma carry_bound (w x y c : ℕ) (hc : c ≤ 1) (h : x+y+c < 10^w) :
    digitSum x + digitSum y + c ≤ digitSum (x+y+c) + 9*(w-1) := by
  induction w generalizing x y c with
  | zero =>
    simp only [pow_zero] at h
    obtain ⟨rfl,rfl,rfl⟩ : x = 0 ∧ y = 0 ∧ c = 0 := by omega
    simp [digitSum]
  | succ w ih =>
    by_cases hw : w = 0
    · subst w
      simp only [zero_add, pow_one] at h
      rw [ds_small x (by omega), ds_small y (by omega), ds_small _ h]
      omega
    let carry := (x%10 + y%10 + c)/10
    have hc' : carry ≤ 1 := by dsimp [carry]; omega
    have hdiv : x/10+y/10+carry = (x+y+c)/10 := by dsimp [carry]; omega
    have hlt : (x+y+c)/10 < 10^w := by
      rw [pow_succ] at h
      omega
    have hb := ih (x/10) (y/10) carry hc' (hdiv ▸ hlt)
    rw [hdiv] at hb
    rw [ds_split x, ds_split y, ds_split (x+y+c)]
    dsimp [carry] at hb
    omega

/-- Existence of a full carry for larger inputs coprime to the decimal base. -/
def H1 : Prop := ∀ k b : ℕ, 0 < k → 10^k ≤ b → b < 10^k*10 →
  b/10^k < b%10 → b%10 + b/10^k < 10 → b.Coprime 10 → (∃ w u v : ℕ, 0 < u ∧ 0 < v ∧ u + v = 10^w ∧ 10^w ≤ 10^k ∧
    digitSum (u*b) + digitSum (v*b) = digitSum b + 9*(k+w))

/-- Residual pairs share a factor of ten in the larger input and lack a full carry. -/
def H2 : Prop := ∀ k a b : ℕ, a < 10^k → 10^k ≤ b → b < 10^k*10 →
  a%10 ≠ 0 → b%10 ≠ 0 → digitSum a = digitSum b →
  b/10^k < b%10 → b%10 + b/10^k < 10 → ¬ b.Coprime 10 → ¬ (∃ w u v : ℕ, 0 < u ∧ 0 < v ∧ u + v = 10^w ∧ 10^w ≤ 10^k ∧
    digitSum (u*b) + digitSum (v*b) = digitSum b + 9*(k+w)) →
  ∃ n : ℕ, 0 < n ∧ n < b ∧ digitSum (n*a) ≠ digitSum (n*b)

theorem main : H1 → H2 → OMA.R_mo_94765_R1.H2 := by
  intro coprimeCase residual k a b ha hb hup hab ha10 hb10 heq hlead htail
  have hk : 0 < k := by
    by_contra! hz
    have : k = 0 := by omega
    simp [this] at ha
    omega
  by_cases hfull : (∃ w u v : ℕ, 0 < u ∧ 0 < v ∧ u + v = 10^w ∧ 10^w ≤ 10^k ∧
    digitSum (u*b) + digitSum (v*b) = digitSum b + 9*(k+w))
  · obtain ⟨w,u,v,hu,hv,hs,hle,hpair⟩ := hfull
    have hlt : u*a+v*a < 10^(k+w) := by
      rw [← Nat.add_mul, hs, pow_add, Nat.mul_comm (10^k)]
      exact Nat.mul_lt_mul_of_pos_left ha (by positivity)
    have hbnd := carry_bound (k+w) (u*a) (v*a) 0 (by decide) (by simpa using hlt)
    simp only [Nat.add_zero] at hbnd
    have ht : digitSum (u*a+v*a) = digitSum a := by
      rw [← Nat.add_mul, hs]
      simpa [digitSum] using ds_block w a 0 (by positivity)
    by_cases h : digitSum (u*a) = digitSum (u*b)
    · exact ⟨v,hv,by omega,by intro e; omega⟩
    · exact ⟨u,hu,by omega,h⟩
  · have hn : ¬ b.Coprime 10 := fun h => hfull (coprimeCase k b hk hb hup hlead htail h)
    exact residual k a b ha hb hup ha10 hb10 heq hlead htail hn hfull

end OMA.R_mo_94765_R1_H2_R1
