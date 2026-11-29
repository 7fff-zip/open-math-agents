import OMAStatements.S_oeis_a375345
import Mathlib.Tactic.IntervalCases

/-!
Kurkov's recurrence scans r = n-1, ..., 1. Before processing r let C = b(n,m)+r.
The next total is C + gcd(C,r) - 1. A composite total is safe so long as some
divisor between 2 and the remaining countdown will be visited. Unit-gcd steps
preserve this invariant. After a jump below r² the least prime divisor of a
composite new total is strictly less than r. Thus only late jumps need study.
-/
namespace OMA.R_oeis_a375345_R1

open OMA.S_oeis_a375345

/-- A late jump in which the whole countdown divides the running total. -/
def H1 : Prop :=
  ∀ n m r : ℕ, 2 ≤ n → m + r + 1 = n → 1 < r → r ∣ b n m →
    let v := b n m + r + (r-1)
    r^2 ≤ v → ¬ v.Prime → ∃ d, 2 ≤ d ∧ d < r ∧ d ∣ v

/-- A late jump that adds a proper nontrivial divisor of the countdown. -/
def H2 : Prop :=
  ∀ n m r : ℕ, 2 ≤ n → m + r + 1 = n →
    let g := Nat.gcd (b n m) r
    let v := b n m + g + (r-1)
    1 < g → g < r → r^2 ≤ v → ¬ v.Prime → ∃ d, 2 ≤ d ∧ d < r ∧ d ∣ v

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375345.main := by
  intro full partialJump n hn
  have safe (m r : ℕ) (time : m+r+1=n) :
      (b n m+r).Prime ∨ ∃ d, 2 ≤ d ∧ d ≤ r ∧ d ∣ b n m+r := by
    induction m generalizing r with
    | zero =>
      simp only [b]
      by_cases hp : (n+r).Prime
      · exact Or.inl hp
      · have two : 2 ≤ n+r := by omega
        have small := (Nat.not_prime_iff_minFac_lt two).mp hp
        have dvd := Nat.minFac_dvd (n+r)
        obtain ⟨q,hq⟩ := dvd
        have big : 2 ≤ q := by
          by_contra! h
          interval_cases q <;> simp only [Nat.mul_zero, Nat.mul_one] at hq <;> omega
        have half := Nat.mul_le_mul_left (n+r).minFac big
        exact Or.inr ⟨_, (Nat.minFac_prime (by omega : n+r ≠ 1)).two_le, by omega, ⟨q,hq⟩⟩
    | succ m ih =>
      have prev := ih (r+1) (by omega)
      let g := Nat.gcd (b n m) (r+1)
      let v := b n m+g+r
      have step : b n (m+1)+r = v := by
        simp only [b, show n-(m+1)=r+1 by omega, v, g]
      rw [step]
      by_cases hp : v.Prime
      · exact Or.inl hp
      right
      have gd : g ∣ r+1 := Nat.gcd_dvd_right _ _
      have gpos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
      by_cases unit : g=1
      · have same : v=b n m+(r+1) := by dsimp [v]; omega
        rw [same] at hp ⊢
        obtain p | ⟨d,hd,hlo,dvd⟩ := prev
        · exact (hp p).elim
        refine ⟨d,hd,?_,dvd⟩
        by_contra! hh
        have eq : d=r+1 := by omega
        subst d
        have dx : r+1 ∣ b n m := (Nat.dvd_add_iff_left (dvd_refl (r+1))).mpr dvd
        have dg : r+1 ∣ g := Nat.dvd_gcd dx (dvd_refl _)
        rw [unit] at dg
        exact (by have := Nat.le_of_dvd (by decide : 0<1) dg; omega : False)
      have vpos : 0 < v := by dsimp [v]; omega
      by_cases early : v < (r+1)^2
      · have two : v ≠ 1 := by dsimp [v]; omega
        have sq := Nat.minFac_sq_le_self vpos hp
        refine ⟨_,(Nat.minFac_prime two).two_le,?_,Nat.minFac_dvd _⟩
        by_contra! h
        have := Nat.pow_le_pow_left (by omega : r+1 ≤ v.minFac) 2
        omega
      have le := Nat.le_of_dvd (by omega : 0 < r+1) gd
      have small : ∃ d, 2 ≤ d ∧ d < r+1 ∧ d ∣ v := by
        by_cases eq : g=r+1
        · have dx := Nat.gcd_dvd_left (b n m) (r+1)
          change g ∣ b n m at dx
          rw [eq] at dx
          have h := full n m (r+1) hn (by omega) (by omega) dx
          simpa [v, eq] using h (by simpa [v, eq] using Nat.le_of_not_gt early)
            (by simpa [v, eq] using hp)
        · exact partialJump n m (r+1) hn (by omega) (by change 1 < g; omega)
            (by change g < r+1; omega) (by simpa [v,g] using Nat.le_of_not_gt early)
            (by simpa [v,g] using hp)
      simpa only [Nat.lt_succ_iff] using small
  have last := safe (n-1) 0 (by omega)
  simpa [a375345] using last
end OMA.R_oeis_a375345_R1
