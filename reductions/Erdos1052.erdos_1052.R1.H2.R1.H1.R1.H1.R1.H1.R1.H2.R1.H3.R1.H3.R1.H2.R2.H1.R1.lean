import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R1.H2.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R1.H2.R2.H1
-- Credit: @Nutcasey

/-!
# Excluding Fermat levels by a forced visit to 23

If `2^k = 1` modulo `d` and `k` divides the Fermat level `t`, then
`d` divides `2^t - 1`. An odd prime factor `q` of `2^d + 1` must then
appear when the Fermat prime expands. If `23` divides `q + 1`, this
contradicts the condition forbidding any visit to 23. The remaining
cases split according to whether `2^t - 1` is divisible by three,
which is determined by the parity of `t`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R2_H1_R1

private theorem modular_divisor {q d : ℕ} (h : (2 : ZMod q)^d + 1 = 0) :
    q ∣ 2^d + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ q).mp
  push_cast
  exact h

private theorem exclude_forbidden {weight : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ}
    (rules : ∀ (a b : ℕ) (g : ℕ → ℕ), let w := weight a b g
      w 2 = a ∧ w 3 = b ∧ (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y) ∧
      (∀ p : ℕ, p.Prime → 3 < p → w p = w (p+1) + g p))
    {t k d q : ℕ} (ht : 0 < t) (prime : Nat.Prime (2^2^t+1))
    (distinct : ∀ r : ℕ, weight 0 0 (fun p => if r=p then 1 else 0) (2^2^t+1) ≤
      if r ∈ ({23,137,547} : Finset ℕ) then 0 else 1)
    (hq : q.Prime) (hd23 : 23 ∣ q+1) (seed : q ∣ 2^d+1)
    (period : 2^k ≡ 1 [MOD d]) : ¬ k ∣ t := by
  rintro ⟨u, rfl⟩
  let f := 2^2^(k*u)+1
  let mark (p : ℕ) := if 23=p then 1 else 0
  let w := weight 0 0 mark
  obtain ⟨_,_,add,step⟩ := rules 0 0 mark
  have monotone {x y : ℕ} (hy : y ≠ 0) (hxy : x ∣ y) : w x ≤ w y := by
    obtain ⟨z,rfl⟩ := hxy
    have add_xz := add x z (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)
    change w (x*z) = w x + w z at add_xz
    rw [add_xz]
    omega
  have modexp : 1 ≡ 2^(k*u) [MOD d] := by
    simpa only [one_pow, ← pow_mul] using (period.pow u).symm
  obtain ⟨v,hv⟩ := modexp.dvd'
  have odd_exp : Odd (2^(k*u)-1) := by
    obtain ⟨x,hx⟩ := (show Even (2^(k*u)) from
      (by decide : Even (2:ℕ)).pow_of_ne_zero ht.ne')
    exact ⟨x-1, by have := Nat.two_pow_pos (k*u); omega⟩
  have odd_v := (Nat.odd_mul.mp (hv ▸ odd_exp)).2
  have lift : 2^d+1 ∣ 2^(d*v)+1 := by
    simpa only [one_pow, ← pow_mul] using odd_v.nat_add_dvd_pow_add_pow (2^d) 1
  have factor : f+1 = 2*(2^(2^(k*u)-1)+1) := by
    dsimp [f]
    rw [Nat.mul_add, Nat.mul_one, ← pow_succ', Nat.sub_add_cancel (Nat.two_pow_pos (k*u))]
  have seed_f : q ∣ f+1 := by
    rw [factor, hv]
    exact dvd_mul_of_dvd_right (seed.trans lift) 2
  have mark23 : 1 ≤ w 23 := by
    have s := step 23 (by norm_num) (by decide)
    change w 23 = w (23+1) + mark 23 at s
    simp only [mark, if_pos rfl] at s
    omega
  have qbig : 3 < q := by
    have := Nat.le_of_dvd (Nat.succ_pos q) hd23
    omega
  have qchild : w (q+1) ≤ w q := by
    have s := step q hq qbig
    change w q = w (q+1) + mark q at s
    rw [s]
    exact Nat.le_add_right _ _
  have fchild : w (f+1) ≤ w f := by
    have fbig : 3 < f := by
      have hpow : (2:ℕ)^1 ≤ 2^(k*u) := pow_le_pow_right₀ (by decide) ht
      have hlarge : (2:ℕ)^2 ≤ 2^2^(k*u) := pow_le_pow_right₀ (by decide) hpow
      dsimp [f]
      norm_num at hlarge
      omega
    have s := step f prime fbig
    change w f = w (f+1) + mark f at s
    rw [s]
    exact Nat.le_add_right _ _
  have visit : 1 ≤ w f := mark23.trans ((monotone (Nat.succ_ne_zero q) hd23).trans
    (qchild.trans ((monotone (Nat.succ_ne_zero f) seed_f).trans fchild)))
  have forbidden : w f ≤ 0 := by simpa [w, mark, f] using distinct 23
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ (t : ℕ) (weight : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ), 33≤t →
    (∀ (a b : ℕ) (g : ℕ → ℕ), let w := weight a b g
      w 2=a ∧ w 3=b ∧ (∀ x y : ℕ, x≠0 → y≠0 → w (x*y)=w x+w y) ∧
      (∀ p : ℕ, p.Prime → 3<p → w p=w (p+1)+g p)) →
    let f := 2^2^t+1
    (weight 1 0 (fun _ => 0)) f + 7 = 2^t → (weight 0 1 (fun _ => 0)) f = 5 →
    (∀ r : ℕ, (weight 0 0 (fun p => if r=p then 1 else 0)) f ≤ if r ∈ ({23,137,547} : Finset ℕ) then 0 else 1) →
    f.Prime → Even t → (∀ k ∈ ([5,6,7,8,11,46,51,52,57,68,82,87,94,116,117,129,146,148,151,158] : List ℕ), ¬ k ∣ t) →
    (∀ k ∈ ([106,166,226,236,388,428,431,524,556,578] : List ℕ), ¬ k ∣ t) →
    (∀ d u : ℕ, 2^t-1=d*u →
      (weight 0 1 (fun _ => 0)) (2^d+1) + (u.primeFactorsList.filter (fun r => r%3 ≠ 1)).length ≤ 5) → t ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ (t : ℕ) (weight : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ), 33≤t →
    (∀ (a b : ℕ) (g : ℕ → ℕ), let w := weight a b g
      w 2=a ∧ w 3=b ∧ (∀ x y : ℕ, x≠0 → y≠0 → w (x*y)=w x+w y) ∧
      (∀ p : ℕ, p.Prime → 3<p → w p=w (p+1)+g p)) →
    let f := 2^2^t+1
    (weight 1 0 (fun _ => 0)) f + 7 = 2^t → (weight 0 1 (fun _ => 0)) f = 5 →
    (∀ r : ℕ, (weight 0 0 (fun p => if r=p then 1 else 0)) f ≤ if r ∈ ({23,137,547} : Finset ℕ) then 0 else 1) →
    f.Prime → Odd t → (∀ k ∈ ([5,6,7,8,11,46,51,52,57,68,82,87,94,116,117,129,146,148,151,158] : List ℕ), ¬ k ∣ t) →
    (∀ k ∈ ([106,166,226,236,388,428,431,524,556,578] : List ℕ), ¬ k ∣ t) →
    (∀ d u : ℕ, 2^t-1=d*u →
      (weight 0 1 (fun _ => 0)) (2^d+1) + (u.primeFactorsList.filter (fun r => r%3 ≠ 1)).length ≤ 5) → t ≤ A

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R2.H1 := by
  intro ⟨A, even_bound⟩ ⟨B, odd_bound⟩
  refine ⟨max A B, ?_⟩
  intro t weight ht rules
  dsimp only
  intro h2 h3 visits prime prior budget
  have extra : ∀ k ∈ ([106,166,226,236,388,428,431,524,556,578] : List ℕ), ¬ k ∣ t := by
    intro k hk
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact exclude_forbidden rules (by omega) prime visits (q := 643) (d := 107)
        (by norm_num) (by decide) (modular_divisor (by reduce_mod_char)) (by decide +kernel)
    · exact exclude_forbidden rules (by omega) prime visits (q := 1211593) (d := 7971)
        (by norm_num) (by decide) (modular_divisor (by reduce_mod_char)) (by decide +kernel)
    · exact exclude_forbidden rules (by omega) prime visits (q := 698371) (d := 69837)
        (by norm_num) (by decide) (modular_divisor (by reduce_mod_char)) (by decide +kernel)
    · exact exclude_forbidden rules (by omega) prime visits (q := 1115131) (d := 557565)
        (by norm_num) (by decide) (modular_divisor (by reduce_mod_char)) (by decide +kernel)
    · exact exclude_forbidden rules (by omega) prime visits (q := 9337) (d := 1167)
        (by norm_num) (by decide) (modular_divisor (by reduce_mod_char)) (by decide +kernel)
    · exact exclude_forbidden rules (by omega) prime visits (q := 899851) (d := 4285)
        (by norm_num) (by decide) (modular_divisor (by reduce_mod_char)) (by decide +kernel)
    · exact exclude_forbidden rules (by omega) prime visits (q := 6899) (d := 3449)
        (by norm_num) (by decide) (modular_divisor (by reduce_mod_char)) (by decide +kernel)
    · exact exclude_forbidden rules (by omega) prime visits (q := 472051) (d := 15735)
        (by norm_num) (by decide) (modular_divisor (by reduce_mod_char)) (by decide +kernel)
    · exact exclude_forbidden rules (by omega) prime visits (q := 317491) (d := 8355)
        (by norm_num) (by decide) (modular_divisor (by reduce_mod_char)) (by decide +kernel)
    · exact exclude_forbidden rules (by omega) prime visits (q := 1900489) (d := 237561)
        (by norm_num) (by decide) (modular_divisor (by reduce_mod_char)) (by decide +kernel)
  rcases Nat.even_or_odd t with even | odd
  · exact (even_bound t weight ht rules h2 h3 visits prime even prior extra budget).trans (le_max_left A B)
  · exact (odd_bound t weight ht rules h2 h3 visits prime odd prior extra budget).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R2_H1_R1
