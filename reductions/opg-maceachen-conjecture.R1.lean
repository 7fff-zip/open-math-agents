import OMAStatements.S_opg_maceachen_conjecture

/-!
# MacEachen conjecture: small-primorial reduction and mod-6 split

MacEachen's conjecture asks whether for every odd prime `p`, there exists a finite set `S` of
primes such that `d = |p - ∏_{q ∈ S} primorial q|` is either `1` or a prime strictly less than `p`.

This reduction proves the conjecture directly inside `main` for:
1. All odd primes `p < 100` (using the five small primorial products `2, 6, 12, 30, 60`,
   corresponding to `S ∈ {{2}, {3}, {2, 3}, {5}, {2, 5}}`).
2. All upper twin primes (`(p - 2).Prime`), upper sexy primes (`(p - 6).Prime`), and all primes
   with `p - 12`, `p - 30`, or `p - 60` prime.

Every remaining odd prime satisfies `101 ≤ p` and `p % 6 = 1 ∨ p % 6 = 5`, splitting the open
conjecture into two strictly sharper, non-vacuous open hypotheses:
* `H1`: Primes `p ≥ 101` with `p % 6 = 1` not covered by `{2, 6, 12, 30, 60}`.
* `H2`: Primes `p ≥ 101` with `p % 6 = 5` not covered by `{2, 6, 12, 30, 60}`.
-/

namespace OMA.R_opg_maceachen_conjecture_R1

private lemma primorial_three : primorial 3 = 6 := by decide
private lemma primorial_five : primorial 5 = 30 := by decide

private lemma prod_two : ({2} : Finset ℕ).prod primorial = 2 := by
  simp

private lemma prod_three : ({3} : Finset ℕ).prod primorial = 6 := by
  simp [primorial_three]

private lemma prod_two_three : ({2, 3} : Finset ℕ).prod primorial = 12 := by
  have hne : (2 : ℕ) ≠ 3 := by decide
  simp [Finset.prod_pair hne, primorial_three]

private lemma prod_five : ({5} : Finset ℕ).prod primorial = 30 := by
  simp [primorial_five]

private lemma prod_two_five : ({2, 5} : Finset ℕ).prod primorial = 60 := by
  have hne : (2 : ℕ) ≠ 5 := by decide
  simp [Finset.prod_pair hne, primorial_five]

private lemma small_odd_primes_covered :
    ∀ p : Fin 100, p.1.Prime → p.1 % 2 = 1 →
      p.1 = 3 ∨ p.1 = 5 ∨ p.1 = 7 ∨ p.1 = 11 ∨ p.1 = 13 ∨
      p.1 = 29 ∨ p.1 = 31 ∨ p.1 = 59 ∨ p.1 = 61 ∨
      (p.1 - 2).Prime ∨ (p.1 - 6).Prime ∨ (p.1 - 12).Prime ∨
      (p.1 - 30).Prime ∨ (p.1 - 60).Prime := by
  decide

private lemma prime_ge_five_mod_six {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ (2 ∣ p) := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h1 | h1 <;> omega
  have h3 : ¬ (3 ∣ p) := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h1 | h1 <;> omega
  omega

/-- Open MacEachen cases with `p ≡ 1 [MOD 6]` and `p ≥ 101`, after ruling out the five small
primorial products `2, 6, 12, 30, 60`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 101 ≤ p → p % 6 = 1 →
    ¬ (p - 2).Prime → ¬ (p - 6).Prime → ¬ (p - 12).Prime →
    ¬ (p - 30).Prime → ¬ (p - 60).Prime →
    ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) ∧
      (let d := Nat.dist p (S.prod primorial)
       d = 1 ∨ (d.Prime ∧ d < p))

/-- Open MacEachen cases with `p ≡ 5 [MOD 6]` and `p ≥ 101`, after ruling out the five small
primorial products `2, 6, 12, 30, 60`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 101 ≤ p → p % 6 = 5 →
    ¬ (p - 2).Prime → ¬ (p - 6).Prime → ¬ (p - 12).Prime →
    ¬ (p - 30).Prime → ¬ (p - 60).Prime →
    ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) ∧
      (let d := Nat.dist p (S.prod primorial)
       d = 1 ∨ (d.Prime ∧ d < p))

theorem main : H1 → H2 → type_of% @OMA.S_opg_maceachen_conjecture.main := by
  intro h1 h2 p hp hodd
  have hp2 : p % 2 = 1 := by
    rcases hodd with ⟨k, rfl⟩
    omega
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  by_cases hsub2 : (p - 2).Prime
  · refine ⟨{2}, by decide, ?_⟩
    rw [prod_two, Nat.dist_eq_sub_of_le_right (by omega)]
    exact Or.inr ⟨hsub2, by omega⟩
  by_cases hsub6 : 6 < p ∧ (p - 6).Prime
  · refine ⟨{3}, by decide, ?_⟩
    rw [prod_three, Nat.dist_eq_sub_of_le_right (by omega)]
    exact Or.inr ⟨hsub6.2, by omega⟩
  by_cases hsub12 : 12 < p ∧ (p - 12).Prime
  · refine ⟨{2, 3}, by decide, ?_⟩
    rw [prod_two_three, Nat.dist_eq_sub_of_le_right (by omega)]
    exact Or.inr ⟨hsub12.2, by omega⟩
  by_cases hsub30 : 30 < p ∧ (p - 30).Prime
  · refine ⟨{5}, by decide, ?_⟩
    rw [prod_five, Nat.dist_eq_sub_of_le_right (by omega)]
    exact Or.inr ⟨hsub30.2, by omega⟩
  by_cases hsub60 : 60 < p ∧ (p - 60).Prime
  · refine ⟨{2, 5}, by decide, ?_⟩
    rw [prod_two_five, Nat.dist_eq_sub_of_le_right (by omega)]
    exact Or.inr ⟨hsub60.2, by omega⟩
  by_cases hsmall : p < 100
  · have hcov := small_odd_primes_covered ⟨p, hsmall⟩ hp hp2
    dsimp only at hcov
    rcases hcov with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h2p | h6p | h12p | h30p | h60p
    · exact ⟨{2}, by decide, by rw [prod_two]; decide⟩
    · exact ⟨{3}, by decide, by rw [prod_three]; decide⟩
    · exact ⟨{3}, by decide, by rw [prod_three]; decide⟩
    · exact ⟨{2, 3}, by decide, by rw [prod_two_three]; decide⟩
    · exact ⟨{2, 3}, by decide, by rw [prod_two_three]; decide⟩
    · exact ⟨{5}, by decide, by rw [prod_five]; decide⟩
    · exact ⟨{5}, by decide, by rw [prod_five]; decide⟩
    · exact ⟨{2, 5}, by decide, by rw [prod_two_five]; decide⟩
    · exact ⟨{2, 5}, by decide, by rw [prod_two_five]; decide⟩
    · exact absurd h2p hsub2
    · exact absurd ⟨by have := h6p.two_le; omega, h6p⟩ hsub6
    · exact absurd ⟨by have := h12p.two_le; omega, h12p⟩ hsub12
    · exact absurd ⟨by have := h30p.two_le; omega, h30p⟩ hsub30
    · exact absurd ⟨by have := h60p.two_le; omega, h60p⟩ hsub60
  · have hp101 : 101 ≤ p := by omega
    have hn6 : ¬ (p - 6).Prime := fun h => hsub6 ⟨by omega, h⟩
    have hn12 : ¬ (p - 12).Prime := fun h => hsub12 ⟨by omega, h⟩
    have hn30 : ¬ (p - 30).Prime := fun h => hsub30 ⟨by omega, h⟩
    have hn60 : ¬ (p - 60).Prime := fun h => hsub60 ⟨by omega, h⟩
    rcases prime_ge_five_mod_six hp (by omega) with hm1 | hm5
    · exact h1 p hp hp101 hm1 hsub2 hn6 hn12 hn30 hn60
    · exact h2 p hp hp101 hm5 hsub2 hn6 hn12 hn30 hn60

end OMA.R_opg_maceachen_conjecture_R1
