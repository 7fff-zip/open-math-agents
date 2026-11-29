import OMAStatements.S_oeis_a348514
import Mathlib

/-!
# Local obstructions for the squarefree kernel in A348514

Write a possible nonsquarefree term as k = d s² with d squarefree and s > 1.
Complete multiplicativity turns the OEIS equation into S(d) S(s)² − 2d s² = 1.
All multiples of 4 and 9 above 4 are excluded, so s is coprime to 6. This
gives three tests depending only on d. In particular, S(d) must be a square
modulo 2d, and −2d a square modulo S(d). The cases d = 1 and d = 2 are
impossible. H1 treats odd prime d, using Bertrand’s postulate to exclude
all pure prime powers. H2 treats composite squarefree d.

Source of the conjecture: Antti Karttunen, https://oeis.org/A348514.
-/

namespace OMA.R_oeis_a348514_R1
open OMA.S_oeis_a348514

theorem shift_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primeShift (a*b) = primeShift a * primeShift b := by
  change (a*b).factorization.prod (fun p e => nextPrime p ^ e) = _
  rw [Nat.factorization_mul ha hb, Finsupp.prod_add_index' (by simp) (by intros; apply pow_add)]
  rfl

theorem shift_prime {p : ℕ} (hp : Nat.Prime p) : primeShift p = nextPrime p := by
  simp [primeShift, hp.primeFactors, hp.factorization]

theorem shift_ge {n : ℕ} (hn : n ≠ 0) : n ≤ primeShift n := by
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := Nat.prod_primeFactors_pow_factorization hn
    _ ≤ _ := Finset.prod_le_prod' fun p _ => Nat.pow_le_pow_left
      (show p ≤ nextPrime p from Nat.le_trans (Nat.le_succ p)
        (Nat.find_spec (Nat.exists_infinite_primes (p+1))).1) _

theorem shift_two : nextPrime 2 = 3 := by
  apply le_antisymm (Nat.find_min' _ (show 2+1 ≤ 3 ∧ Nat.Prime 3 by decide))
  exact (Nat.find_spec (Nat.exists_infinite_primes 3)).1

theorem shift_three : nextPrime 3 = 5 := by
  apply le_antisymm (Nat.find_min' _ (show 3+1 ≤ 5 ∧ Nat.Prime 5 by decide))
  have h := Nat.find_spec (Nat.exists_infinite_primes 4)
  change 4 ≤ nextPrime 3 ∧ Nat.Prime (nextPrime 3) at h
  change 5 ≤ nextPrime 3
  have ne : nextPrime 3 ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ h.2)
  omega

theorem four_nine_excluded {k : ℕ} (hk : 4 < k) (hs : primeShift k = 2*k+1) :
    ¬ 4 ∣ k ∧ ¬ 9 ∣ k := by
  constructor
  · rintro ⟨m,rfl⟩
    have hm : m ≠ 0 := by omega
    have h4 : primeShift 4 = 9 := by
      change primeShift (2*2) = 9
      rw [shift_mul (by decide) (by decide), shift_prime Nat.prime_two, shift_two]
    rw [shift_mul (by decide) hm, h4] at hs
    have := shift_ge hm
    omega
  · rintro ⟨m,rfl⟩
    have hm : m ≠ 0 := by omega
    have h9 : primeShift 9 = 25 := by
      change primeShift (3*3) = 25
      rw [shift_mul (by decide) (by decide), shift_prime Nat.prime_three, shift_three]
    rw [shift_mul (by decide) hm, h9] at hs
    have := shift_ge hm
    omega

theorem shift_pow {d : ℕ} (hd : d ≠ 0) (e : ℕ) : primeShift (d^e) = primeShift d ^ e := by
  induction e with
  | zero => simp [primeShift]
  | succ e ih => rw [pow_succ, shift_mul (pow_ne_zero _ hd) hd, ih, pow_succ]

theorem no_prime_power {p e : ℕ} (hp : p.Prime) (hk : 4 < p^e)
    (hs : primeShift (p^e) = 2*p^e+1) : False := by
  by_cases two : p=2
  · subst p
    apply (four_nine_excluded hk hs).1
    have he : 2 ≤ e := by
      by_contra! hl
      interval_cases e <;> norm_num at hk
    exact pow_dvd_pow 2 he
  let q := nextPrime p
  have ps := Nat.find_spec (Nat.exists_infinite_primes (p+1))
  change p+1 ≤ q ∧ q.Prime at ps
  obtain ⟨r, hr, hpr, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hq2 : q ≤ 2*p := (Nat.find_min' _ (show p+1 ≤ r ∧ r.Prime from ⟨hpr,hr⟩)).trans hr2
  have po := hp.odd_of_ne_two two
  have qo := ps.2.odd_of_ne_two (by have := hp.two_le; omega)
  have hcop : (q-1).Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    rintro ⟨m,hm⟩
    have hm1 : m = 1 := by
      have hn := hp.two_le
      by_contra! h
      rcases Nat.eq_zero_or_pos m with he|he
      · simp [he] at hm
        omega
      · have : 2 ≤ m := by omega
        have := Nat.mul_le_mul_left p this
        omega
    simp [hm1] at hm
    rcases qo with ⟨x,hx⟩
    rcases po with ⟨y,hy⟩
    omega
  rw [shift_pow hp.ne_zero, shift_prime hp] at hs
  change q^e = 2*p^e+1 at hs
  have hd : q-1 ∣ q^e-1 := Nat.sub_one_dvd_pow_sub_one q e
  rw [hs] at hd
  have hd' : q-1 ∣ 2*p^e := by simpa using hd
  have hle := Nat.le_of_dvd (by decide : 0 < 2) ((hcop.pow_right e).dvd_of_dvd_mul_right hd')
  have := hp.two_le
  omega

end OMA.R_oeis_a348514_R1

namespace OMA.R_oeis_a348514_R1
open OMA.S_oeis_a348514

/-- The squarefree part is a single odd prime. The shifted coefficient is
then just its successor, and pure powers of that prime have been eliminated. -/
def H1 : Prop := ∀ p s : ℕ, p.Prime → p ≠ 2 → 1 < s → s.Coprime 6 →
  (¬ ∃ e : ℕ, s = p^e) → ((nextPrime p) % 8 = (2*p+1) % 8 ∧ IsSquare (nextPrime p : ZMod (2*p)) ∧
    IsSquare (-(2*(p : ZMod (nextPrime p))))) →
  nextPrime p * primeShift s ^ 2 ≠ 2*p*s^2+1

/-- A composite squarefree part survives only if both quadratic residue
tests and the 2-adic test pass, regardless of the size of the square part. -/
def H2 : Prop := ∀ d s : ℕ, 1 < d → Squarefree d → ¬ d.Prime → 1 < s → s.Coprime 6 →
  ((primeShift d) % 8 = (2*d+1) % 8 ∧ IsSquare (primeShift d : ZMod (2*d)) ∧
    IsSquare (-(2*(d : ZMod (primeShift d))))) → primeShift d * primeShift s ^ 2 ≠ 2*d*s^2+1

theorem local_of_eq {d c x y : ℕ} (hx : x % 2 = 1) (h : c*y^2 = 2*d*x^2+1) :
    (c % 8 = (2*d+1) % 8 ∧ IsSquare (c : ZMod (2*d)) ∧
    IsSquare (-(2*(d : ZMod c)))) := by
  have hy : y % 2 = 1 := by
    by_contra! hn
    have hy0 : y % 2 = 0 := by omega
    have he := congrArg (· % 2) h
    simp [Nat.mul_mod, Nat.pow_mod y 2, hy0, Nat.add_mod] at he
  have oddSq (z : ℕ) (hz : z % 2 = 1) : z^2 % 8 = 1 := by
    rw [Nat.pow_mod]
    have : z%8 = 1 ∨ z%8 = 3 ∨ z%8 = 5 ∨ z%8 = 7 := by omega
    rcases this with h|h|h|h <;> rw [h]
  refine ⟨?_,?_,?_⟩
  · have he := congrArg (· % 8) h
    simpa only [Nat.add_mod (2*d*x^2) 1, Nat.mul_mod c (y^2), Nat.mul_mod (2*d) (x^2),
      oddSq _ hx, oddSq _ hy, mul_one, Nat.mod_mod, Nat.add_mod (2*d) 1] using he
  · have hc := congrArg (fun t : ℕ => (t : ZMod (2*d))) h
    push_cast at hc
    have hz : 2*(d : ZMod (2*d)) = 0 := by exact_mod_cast ZMod.natCast_self (2*d)
    rw [hz,zero_mul,zero_add] at hc
    refine ⟨(c : ZMod (2*d))*y,?_⟩
    linear_combination -(c : ZMod (2*d))*hc
  · have hc := congrArg (fun t : ℕ => (t : ZMod c)) h
    push_cast at hc
    rw [ZMod.natCast_self, zero_mul] at hc
    refine ⟨2*(d : ZMod c)*x,?_⟩
    linear_combination (2*(d : ZMod c))*hc

private theorem two_kernel {s : ℕ} (h : 3*primeShift s^2 = 2*2*s^2+1) : False := by
  have he := congrArg (· % 3) h
  have hr : s%3=0 ∨ s%3=1 ∨ s%3=2 := by omega
  rcases hr with ht|ht|ht <;>
    norm_num [Nat.mul_mod, Nat.add_mod, Nat.pow_mod s 2, ht] at he

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a348514.main := by
  intro h1 h2 k h hk
  obtain ⟨d,s,hd,hs,hk',hsf⟩ := Nat.sq_mul_squarefree_of_pos (show 0<k by omega)
  by_cases small : s = 1
  · rw [← hk', small]
    simpa using hsf
  have sn : 1 < s := by omega
  have ex := four_nine_excluded hk h
  have cp : s.Coprime 6 := by
    rw [show 6=2*3 by decide,Nat.coprime_mul_iff_right]
    constructor
    · apply Nat.Coprime.symm
      apply Nat.prime_two.coprime_iff_not_dvd.mpr
      rintro ⟨t,ht⟩
      apply ex.1
      exact ⟨t^2*d,by rw [← hk',ht]; ring⟩
    · apply Nat.Coprime.symm
      apply Nat.prime_three.coprime_iff_not_dvd.mpr
      rintro ⟨t,ht⟩
      apply ex.2
      exact ⟨t^2*d,by rw [← hk',ht]; ring⟩
  have sx : s%2=1 := by
    have hc := (Nat.coprime_mul_iff_right.mp (show s.Coprime (2*3) from cp)).1.symm
    have := Nat.prime_two.coprime_iff_not_dvd.mp hc
    omega
  have eqn : primeShift d * primeShift s^2 = 2*d*s^2+1 := by
    rw [← hk',shift_mul (pow_ne_zero _ hs.ne') hd.ne',shift_pow hs.ne'] at h
    simpa [mul_comm,mul_assoc,mul_left_comm] using h
  have ltst := local_of_eq sx eqn
  have d1 : 1 < d := by
    by_contra! small
    have de : d=1 := by omega
    have bad := ltst.1
    simp [de,primeShift] at bad
  by_cases hp : d.Prime
  · rw [shift_prime hp] at eqn ltst
    have ne : d ≠ 2 := by
      rintro rfl
      exact two_kernel (shift_two ▸ eqn)
    apply False.elim (h1 d s hp ne sn cp ?_ ltst eqn)
    rintro ⟨e,he⟩
    have hpow : k = d^(e*2+1) := by rw [← hk',he,pow_succ d (e*2),pow_mul]
    exact no_prime_power hp (hpow ▸ hk) (hpow ▸ h)
  · exact False.elim (h2 d s d1 hsf hp sn cp ltst eqn)

end OMA.R_oeis_a348514_R1
