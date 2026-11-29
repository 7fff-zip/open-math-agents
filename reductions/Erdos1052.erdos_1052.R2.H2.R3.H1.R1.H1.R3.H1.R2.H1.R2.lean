import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2
import Mathlib

/-! The dyadic component estimate is adapted from futurum-dev's proof in PR
65946. The forest traversal and balance are due to adammcarter; the component
construction and tail bound follow VestigeClub's PR 46557. We use the common
budget for a list of disjoint factors in dyadic intervals. -/
namespace OMA.LayerBudget
open Finset
theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem exists_child (N : Finset ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ N) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → g p ≤ c) := by
  have key : ∀ p : ℕ, ∃ x : ℕ, x ∣ p + 1 ∧
      (x = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
      (x ≠ 1 → x.Prime ∧ x ≠ 2 ∧ x ∉ N) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → x ≤ c) := by
    intro p
    by_cases h : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∉ N ∧ c ∣ p + 1
    · classical
      refine ⟨Nat.find h, (Nat.find_spec h).2.2.2, fun h1 => ?_,
        fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2.1⟩,
        fun c hc hc2 hcN hcd => Nat.find_min' h ⟨hc, hc2, hcN, hcd⟩⟩
      exact absurd (h1 ▸ (Nat.find_spec h).1) Nat.not_prime_one
    · refine ⟨1, one_dvd _, fun _ c hc hc2 hcd => ?_, fun h1 => absurd rfl h1,
        fun c hc hc2 hcN hcd => absurd ⟨c, hc, hc2, hcN, hcd⟩ h⟩
      by_contra hcN
      exact h ⟨c, hc, hc2, hcN, hcd⟩
  exact ⟨fun p => (key p).choose, fun p => (key p).choose_spec⟩

theorem geom_bound {z c v : ℕ} (hz : c + 1 ≤ z) : ∀ (n : ℕ) (T : Finset ℕ) (i : ℕ), T.card = n →
    c + 2 ≤ v * z ^ i → (∀ j ∈ T, i ≤ j) →
    ∏ j ∈ T, (((v : ℚ) * (z : ℚ) ^ j) / ((v : ℚ) * (z : ℚ) ^ j - (c : ℚ))) ≤
      ((v : ℚ) * (z : ℚ) ^ i) / ((v : ℚ) * (z : ℚ) ^ i - ((c : ℚ) + 1)) := by
  have hc0 : (0 : ℚ) ≤ c := Nat.cast_nonneg c
  have hzq : (c : ℚ) + 1 ≤ z := by exact_mod_cast hz
  have hz1 : (1 : ℚ) ≤ z := by linarith
  have hv0 : (0 : ℚ) ≤ v := Nat.cast_nonneg v
  intro n
  induction n with
  | zero =>
    intro T i hT hi _
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    rw [Finset.card_eq_zero.mp hT, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro T i hcard hi hge
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j0, hj0T, hj0min⟩ : ∃ q ∈ T, ∀ p ∈ T, q ≤ p :=
      ⟨T.min' hne, Finset.min'_mem T hne, fun p hp => Finset.min'_le T p hp⟩
    have hij0 : i ≤ j0 := hge j0 hj0T
    have hzpos : 0 < z := by omega
    have hi' : c + 2 ≤ v * z ^ (j0 + 1) :=
      hi.trans (Nat.mul_le_mul_left v (Nat.pow_le_pow_right hzpos (by omega)))
    have ih' := ih (T.erase j0) (j0 + 1) (by rw [Finset.card_erase_of_mem hj0T, hcard]; rfl)
      hi'
      (fun x hx => by
        have h1 := hj0min x (Finset.mem_of_mem_erase hx)
        have h2 := Finset.ne_of_mem_erase hx
        omega)
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    have hYX : (v : ℚ) * (z : ℚ) ^ i ≤ (v : ℚ) * (z : ℚ) ^ j0 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hij0) hv0
    have e : (v : ℚ) * (z : ℚ) ^ (j0 + 1) = (v : ℚ) * (z : ℚ) ^ j0 * z := by ring
    rw [← Finset.mul_prod_erase T _ hj0T]
    rw [e] at ih'
    generalize (v : ℚ) * (z : ℚ) ^ j0 = X at ih' hYX ⊢
    generalize (v : ℚ) * (z : ℚ) ^ i = Y at hY hYX ⊢
    have hX0 : (0 : ℚ) ≤ X := by linarith
    have hB0 : (0 : ℚ) ≤ X / (X - c) := div_nonneg hX0 (by linarith)
    have hXz : X ≤ X * z := by nlinarith
    calc X / (X - c) * ∏ x ∈ T.erase j0, ((v : ℚ) * (z : ℚ) ^ x / ((v : ℚ) * (z : ℚ) ^ x - c))
        ≤ X / (X - c) * (X * z / (X * z - (c + 1))) := mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ X / (X - (c + 1)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
          nlinarith [mul_nonneg (mul_nonneg hX0 hX0) (by linarith : (0 : ℚ) ≤ (z : ℚ) - c - 1),
            mul_nonneg hX0 (mul_nonneg hc0 (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1))]
      _ ≤ Y / (Y - (c + 1)) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_left hYX (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)]

theorem two_pow_of_no_odd_prime {M : ℕ} (h : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ M) :
    ∃ k, M = 2 ^ k := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd M with hk | ⟨p, hp, hpd, hodd⟩
  · exact hk
  · refine absurd hpd (h p hp ?_)
    rintro rfl
    exact absurd hodd (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Group the simple primes descending from one divisor C of the binary source. -/
theorem component_set {P : Finset ℕ} {C S D : ℕ} (hCS : C ∣ S)
    (unique : ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, q ∣ r+1 → q ∣ s+1 → r=s)
    (separate : ∀ q ∈ P, q ∣ S → ∀ r ∈ P, ¬q ∣ r+1)
    (seeds : ∀ q ∈ P, q ∣ D → ¬q ∣ S)
    (reserved : ∀ q ∈ P, q ∣ D → ∀ r ∈ P, ¬q ∣ r+1) :
    ∃ T : Finset ℕ, T ⊆ P ∧
      (∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C)) ∧
      (∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T)) ∧
      (∀ q ∈ P, q ∣ D → q ∉ T) ∧
      (∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1) := by
  classical
  let edge : ℕ → ℕ → Prop := fun r q => r ∈ P ∧ q ∈ P ∧ q ∣ r+1
  let reachable : ℕ → Prop := fun q =>
    ∃ r ∈ P, r ∣ C ∧ Relation.ReflTransGen edge r q
  let T := P.filter reachable
  have hTP : T ⊆ P := Finset.filter_subset _ _
  have inc {q} (hq : q ∈ T) : q ∣ C ∨ ∃ r ∈ T, q ∣ r+1 := by
    obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hxc
    | tail prev step =>
      exact Or.inr ⟨_, Finset.mem_filter.mpr ⟨step.1,x,hx,hxc,prev⟩,step.2.2⟩
  refine ⟨T,hTP,?_,?_,?_,fun _ h => inc h⟩
  · intro q hq hroot
    constructor
    · intro h
      rcases inc h with h | ⟨r,hr,hd⟩
      · exact h
      · exact False.elim (separate q hq hroot r (hTP hr) hd)
    · intro h
      exact Finset.mem_filter.mpr ⟨hq,q,hq,h,Relation.ReflTransGen.refl⟩
  · intro q hq r hr hqr
    constructor
    · intro ht
      rcases inc ht with root | ⟨s,hs,hqs⟩
      · exact False.elim (separate q hq (root.trans hCS) r hr hqr)
      · exact (unique q hq s (hTP hs) r hr hqs hqr) ▸ hs
    · intro ht
      obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hq,x,hx,hxc,path.tail ⟨hr,hq,hqr⟩⟩
  · intro q hq hD ht
    rcases inc ht with root | ⟨r,hr,hqr⟩
    · exact seeds q hq hD (root.trans hCS)
    · exact reserved q hq hD r (hTP hr) hqr

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Factor a component product into its powers of two and three and its simple primes. -/
theorem component_factorization {X : ℕ} {T : Finset ℕ} (hX : X ≠ 0)
    (two : 2 ∣ X) (three : 3 ∣ X)
    (entries : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (support : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → (q ∣ X ↔ q ∈ T))
    (simple : ∀ p ∈ T, ¬p^2 ∣ X)
    (hprod : ∏ p ∈ X.primeFactors, p ^ X.factorization p = X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ p ∈ T, p := by
  classical
  have ht2 : 2 ∉ T := fun h => (entries 2 h).2.1 rfl
  have ht3 : 3 ∉ T := fun h => (entries 3 h).2.2 rfl
  have heq : X.primeFactors = insert 2 (insert 3 T) := by
    ext p
    by_cases h2 : p = 2
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_two, two, hX]
    by_cases h3 : p = 3
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_three, three, hX]
    simp only [Finset.mem_insert, h2, h3, false_or]
    constructor
    · intro h
      obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp h
      exact (support p hpp h2 h3).mp hpd
    · intro h
      have hp := (entries p h).1
      exact Nat.mem_primeFactors.mpr ⟨hp,(support p hp h2 h3).mpr h,hX⟩
  have hsimple : ∀ p ∈ T, X.factorization p = 1 := by
    intro p hp
    obtain ⟨pr,h2,h3⟩ := entries p hp
    have pos := pr.factorization_pos_of_dvd hX ((support p pr h2 h3).mpr hp)
    have small : ¬ 2 ≤ X.factorization p := fun h =>
      simple p hp ((pr.pow_dvd_iff_le_factorization hX).mpr h)
    omega
  have hp : (∏ p ∈ T, p^X.factorization p) = ∏ p ∈ T, p :=
    Finset.prod_congr rfl fun p h => by rw [hsimple p h, pow_one]
  have hn : 2 ∉ insert 3 T := by simp [ht2]
  rw [heq, Finset.prod_insert hn, Finset.prod_insert ht3, hp] at hprod
  simpa only [mul_assoc] using hprod.symm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem progression {q b : ℕ} (hq : q.Prime) (hb : Odd b) (hb3 : 3 ≤ b)
    (hsize : 2^b < q) (hm : ∃ e, q+1 = 2^e) :
    ∃ j : ℕ, q+1 = (4*2^b)*4^j := by
  obtain ⟨e,he⟩ := hm
  have h8 : 8 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb3
  have hbe : b < e := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have heodd : Odd e := by
    rcases Nat.even_or_odd e with ev | od
    · obtain ⟨k,hk⟩ := ev
      have hz : (2:ZMod 3)^e = 1 := by
        rw [show e=2*k by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
      have hqz : (q:ZMod 3)+1 = (2:ZMod 3)^e := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
          congrArg (fun n : ℕ => (n : ZMod 3)) he
      have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination hqz + hz)
      have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    · exact od
  have bb := Nat.odd_iff.mp hb
  have ee := Nat.odd_iff.mp heodd
  let j := (e-b-2)/2
  have hade : e=b+2+2*j := by dsimp [j]; omega
  refine ⟨j,?_⟩
  rw [he,hade,pow_add,pow_add,pow_mul]
  norm_num
  ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The Graham bound on a set of Mersenne leaves strictly above a binary threshold.
The exponents are odd, so the admissible powers form a progression of ratio four. -/
theorem leaf_bound {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (L : Finset ℕ)
    (leaves : ∀ q ∈ L, q.Prime ∧ 2^b < q ∧ ∃ e, q+1=2^e) :
    (∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) ≤
      (4*(2:ℚ)^b)/(4*(2:ℚ)^b-3) := by
  classical
  have witnesses : ∀ q ∈ L, ∃ j : ℕ, q+1=(4*2^b)*4^j := fun q hq =>
    progression (leaves q hq).1 hb hb3 (leaves q hq).2.1 (leaves q hq).2.2
  choose! J hJ using witnesses
  let f (j : ℕ) : ℚ := (4*(2:ℚ)^b*4^j)/(4*(2:ℚ)^b*4^j-2)
  have hinj : Set.InjOn J L := by
    intro q hq q' hq' he
    have h := hJ q hq
    rw [he, ←hJ q' hq'] at h
    omega
  calc
    _ = ∏ q ∈ L, f (J q) := by
      apply Finset.prod_congr rfl
      intro q hq
      have he : (q:ℚ)+1=4*2^b*4^(J q) := by exact_mod_cast hJ q hq
      have he' : (q:ℚ)-1=4*2^b*4^(J q)-2 := by linarith
      simp only [f,he,he']
    _ = ∏ j ∈ L.image J, f j := (Finset.prod_image hinj).symm
    _ ≤ _ := by
      have h := geom_bound (v := 4*2^b) (z := 4) (c := 2) (by decide)
        (L.image J).card (L.image J) 0 rfl (by
          have h := Nat.one_le_pow b 2 (by decide)
          simpa using (show 4 ≤ 4*2^b by omega)) (fun _ _ => Nat.zero_le _)
      simpa [f, show (2:ℚ)+1=3 by norm_num] using h

private theorem away_six {q : ℕ} (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : ¬q∣6 := by
  intro h
  change q ∣ 2*3 at h
  rcases hq.dvd_mul.mp h with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem component_factor_all {X : ℕ} {T : Finset ℕ} (hX : X≠0)
    (entries : ∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3)
    (support : ∀ q, q.Prime → q≠2 → q≠3 → (q∣X ↔ q∈T))
    (simple : ∀ q∈T, ¬q^2∣X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ q∈T,q := by
  have h6 : 6*X≠0 := Nat.mul_ne_zero (by decide) hX
  have s6 (q : ℕ) (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : q∣6*X ↔ q∈T := by
    rw [hq.dvd_mul, or_iff_right (away_six hq h2 h3)]
    exact support q hq h2 h3
  have sim6 (q : ℕ) (hq : q∈T) : ¬q^2∣6*X := by
    obtain ⟨hpr,h2,h3⟩ := entries q hq
    have cop := (hpr.coprime_iff_not_dvd.mpr (away_six hpr h2 h3)).pow_left 2
    exact fun hd => simple q hq (cop.dvd_of_dvd_mul_left hd)
  have h := component_factorization h6 ((by decide : 2∣6).mul_right X)
    ((by decide : 3∣6).mul_right X) entries s6 sim6 (Nat.prod_primeFactors_pow_factorization h6).symm
  have hv (p : ℕ) (hp : (6:ℕ).factorization p=1) :
      (6*X).factorization p=X.factorization p+1 := by
    rw [Nat.factorization_mul (by decide) hX, Finsupp.add_apply, hp]; omega
  rw [hv 2 (by decide +kernel), hv 3 (by decide +kernel), pow_succ, pow_succ] at h
  nlinarith only [h]


theorem abundance {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
    (∏ q∈T,(1+1/(q:ℚ))) =
      ((∏ q∈T,(q+1) : ℕ):ℚ)/((∏ q∈T,q : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have h : (0:ℚ)<q := by exact_mod_cast (hT q hq).pos
  field_simp


namespace Generic
open Finset
theorem S_mem {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ V * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ V * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ k * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ V) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * (V * ∏ p ∈ P, (p + 1)) = V * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      V
    rwa [← mul_assoc] at h

end Generic
theorem forest_leaves (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r) :
    ∃ L : Finset ℕ, L ⊆ Q ∧ (∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e) ∧
      (∏ p∈Q,(1+1/(p:ℚ))) ≤ ∏ q∈L,(((q:ℚ)+1)/(q-1:ℚ)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  let L := Q.filter (fun q => g q ∉ Q)
  have positive (p : ℕ) (hp : p ∈ Q) : 0 < p := (hQ p hp).1.pos
  have path := path_bound g β Q.card Q rfl positive
    (fun p hp hc => by
      have h := two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1
      have := (hQ _ hc).1.two_le
      omega)
    (fun p hp r hr hc he => unique (g p) hc p hp r hr (hg p).1 (he ▸ (hg r).1))
    (fun p hp => one_add_le_B (hQ p hp).1.two_le)
    (fun p hp hc => B_step (hQ _ hc).1.two_le
      (two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1))
  have hleaves : ∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e := by
    intro q hq
    obtain ⟨hQq,hgq⟩ := Finset.mem_filter.mp hq
    have hg1 : g q=1 := by
      by_contra hn
      obtain ⟨hprime,hodd,_⟩ := (hg q).2.2.1 hn
      exact hgq (closed q hQq (g q) hprime hodd (hg q).1)
    refine ⟨(hQ _ hQq).1, two_pow_of_no_odd_prime ?_⟩
    intro c hc hc2 hcd
    exact Finset.notMem_empty c ((hg q).2.1 hg1 c hc hc2 hcd)
  exact ⟨L,Finset.filter_subset ..,hleaves,path⟩

theorem pure_bound (Q : Finset ℕ) (hp : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (closed : ∀p∈Q,∀q,q.Prime → q≠2 → q∣p+1 → q∈Q)
    (unique : ∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) :
    (∏p∈Q,(1+1/(p:ℚ)))≤3/2 := by
  classical
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  obtain ⟨L,sub,hleaves,path⟩ := forest_leaves Q (fun q h => ⟨(hp q h).1,(hp q h).2.1⟩) closed unique
  have late := leaf_bound (b:=3) (by decide) (by decide) (L.erase 7) (by
    intro q hq
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    obtain ⟨pr,e,eq⟩ := hleaves q mem
    refine ⟨pr,?_,e,eq⟩
    have nq := (hp q (sub mem)).2.2
    by_contra! low
    have four := mersenne_small pr eq (by norm_num at low; omega)
    norm_num at low
    omega)
  have bound : (∏q∈L,β q)≤(4/3:ℚ)*(32/29) := by
    by_cases seven : 7∈L
    · rw [←mul_prod_erase L β seven]
      rw [show β 7=(4/3:ℚ) by norm_num [β]]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      norm_num [β] at late ⊢
      exact late
    · rw [erase_eq_of_notMem seven] at late
      norm_num [β] at late ⊢
      linarith
  exact (path.trans bound).trans (by norm_num)

private theorem dyadic_is_one (x : ℚ) (hlo : 1/2<x) (hhi : x<2) {t k : ℕ}
    (eq : x*(2:ℚ)^k=2^t) : x=1 := by
  have pos : 0<(2:ℚ)^k := by positivity
  rcases lt_trichotomy k t with h|rfl|h
  · have h' := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show k+1≤t by omega)
    rw [pow_succ,←eq] at h'
    nlinarith only [h',mul_lt_mul_of_pos_right hhi pos]
  · exact mul_right_cancel₀ pos.ne' (by simpa using eq : x*(2:ℚ)^k=1*2^k)
  · have h' := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show t+1≤k by omega)
    rw [pow_succ] at h'
    nlinarith only [eq,h',mul_lt_mul_of_pos_right hlo pos]

set_option maxHeartbeats 1200000 in
theorem family_budget {a k c extra : ℕ} (co : Odd c) (has3 : 3∣c) {Q : Finset ℕ} (hQ : ∀ q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (divides : (2^a+1)*extra*(∏ q∈Q,(q+1))∣2^k*c*(∏ q∈Q,q))
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (C : ι→ℕ)
    (src : (∏ i∈I,C i) ∣ 2^a+1)
    (impossible : ∀ i∈I, ∀ (T : Finset ℕ), (∀p∈T,p.Prime ∧ p≠2 ∧ p≠3) →
      (∀p∈T,∀q,q.Prime → q≠2 → q∣p+1 → q∈T) →
      (∀q∈T,∀p∈T,∀r∈T,q∣p+1 → q∣r+1 → p=r) →
      ∀t:ℕ, C i*(∏p∈T,(p+1))=2^t*(∏p∈T,p) → False) :
    I.card ≤ ArithmeticFunction.cardFactors c := by
  classical
  obtain ⟨w,hw⟩ := divides
  let K := extra*w
  have E : (2^a+1)*K*(∏q∈Q,(q+1))=2^k*c*(∏q∈Q,q) := by rw [hw]; dsimp [K]; ring
  have pair (q : ℕ) (hq : q∈Q) := And.intro (hQ q hq).1 (hQ q hq).2.1
  have cnz := co.pos.ne'
  have kernel : ∀ q : ℕ, q.Prime → q∣c → q∈c.primeFactors :=
    fun q pr d => Nat.mem_primeFactors.mpr ⟨pr,d,cnz⟩
  have off {q : ℕ} (h : ¬q∣c) : q∉c.primeFactors := fun hq => h (Nat.dvd_of_mem_primeFactors hq)
  obtain ⟨child,root,uni,sep,sq,_,_,_⟩ := Generic.facts pair kernel E
  have unique (q : ℕ) (hq : q∈Q) := uni q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have separ (q : ℕ) (hq : q∈Q) := sep q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have divis (i : ι) (hi : i∈I) := (dvd_prod_of_mem C hi).trans src
  have groups (i : ι) (hi : i∈I) := component_set (P:=Q) (D:=1) (divis i hi) unique separ
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
  choose! T sub roots edge _ inc using groups
  let X (i : ι) := C i * ∏ p∈T i,(p+1)
  have dis : ∀ i∈I,∀ j∈I,i≠j → Disjoint (T i) (T j) := by
    intro i hi j hj ne
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra bad
    let U := T i ∩ T j
    have non : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr bad
    let q := U.max' non
    obtain ⟨qi,qj⟩ := mem_inter.mp (U.max'_mem non)
    have hq := sub i hi qi
    rcases inc i hi q qi with d|⟨p,pi,dp⟩
    · have s := d.trans (divis i hi)
      have dj := (roots j hj q hq s).mp qj
      have both : ({i,j}:Finset ι) ⊆ I := insert_subset hi (singleton_subset_iff.mpr hj)
      have dv := prod_dvd_prod_of_subset {i,j} I C both
      rw [prod_pair ne] at dv
      exact sq q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2) ((mul_dvd_mul d dj).trans (dv.trans src))
    · have hp := sub i hi pi
      have pj := (edge j hj q hq p hp dp).mp qj
      have ple := U.le_max' p (mem_inter.mpr ⟨pi,pj⟩)
      have ge := two_mul_le (hQ q hq).1 (hQ q hq).2.1 (hQ p hp).1 (hQ p hp).2.1 dp
      have := (hQ q hq).1.two_le
      change p≤q at ple
      omega
  have unite : I.biUnion T ⊆ Q := by intro p hp; obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hp; exact sub i hi ht
  let G := (2^a+1)*K*(∏ p∈Q,(p+1))
  have all : (∏ i∈I,X i) ∣ G := by
    simp only [X,prod_mul_distrib]
    rw [←prod_biUnion (fun i hi j hj ne => dis i hi j hj ne)]
    exact mul_dvd_mul (src.trans (dvd_mul_right ..)) (prod_dvd_prod_of_subset _ _ _ unite)
  have Gpos : 0<G := by dsimp only [G]; rw [E]; exact Nat.mul_pos (Nat.mul_pos (by positivity) co.pos) (prod_pos (fun q h => (hQ q h).1.pos))
  have prodpos := Nat.pos_of_dvd_of_pos all Gpos
  have xpos (i : ι) (hi : i∈I) := Nat.pos_of_dvd_of_pos (dvd_prod_of_mem X hi) prodpos
  have hit (i : ι) (hi : i∈I) : ∃ r : ℕ, r.Prime ∧ r∣c ∧ r∣X i := by
    by_contra! none
    have corefree {q : ℕ} (pr : q.Prime) (dvd : q∣X i) : ¬q∣c :=
      fun dc => none q pr dc dvd
    have entries (q : ℕ) (h : q∈T i) : q.Prime ∧ q≠2 ∧ q≠3 := by
      obtain ⟨pr,ne,nd⟩ := hQ q (sub i hi h)
      exact ⟨pr,ne,fun eq => nd (eq ▸ has3)⟩
    have updiv {p q : ℕ} (hp : p∈T i) (dq : q∣p+1) : q∣X i :=
      (dq.trans (dvd_prod_of_mem (fun z : ℕ => z+1) hp)).mul_left (C i)
    have subX := (dvd_prod_of_mem X hi).trans all
    have support (q : ℕ) (pr : q.Prime) (n2 : q≠2) (_n3 : q≠3) : q∣X i ↔ q∈T i := by
      constructor
      · intro hd
        have no := off (corefree pr hd)
        rcases pr.dvd_mul.mp hd with hd|dp
        · have hs := hd.trans (divis i hi)
          exact (roots i hi q (root q pr n2 no hs) hs).mpr hd
        · obtain ⟨r,hr,dr⟩ := (pr.prime.dvd_finsetProd_iff _).mp dp
          exact (edge i hi q (child q pr n2 no r (sub i hi hr) dr) r (sub i hi hr) dr).mpr hr
      · intro hq
        rcases inc i hi q hq with ds|⟨r,hr,dr⟩
        · exact ds.mul_right _
        · exact updiv hr dr
    have EQ := component_factor_all (xpos i hi).ne' entries support
      (fun q hq hd => Generic.S_sq pair kernel E (hQ q (sub i hi hq)).1 (hQ q (sub i hi hq)).2.1
        (off (hQ q (sub i hi hq)).2.2) ((show q*q∣X i by simpa [pow_two] using hd).trans subX))
    have z : (X i).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
      (none 3 Nat.prime_three has3)
    rw [z,pow_zero,mul_one] at EQ
    refine impossible i hi (T i) entries ?_ ?_ _ EQ
    · intro p hp q pr h2 d
      have hq := child q pr h2 (off (corefree pr (updiv hp d))) p (sub i hi hp) d
      exact (edge i hi q hq p (sub i hi hp) d).mpr hp
    · exact fun q hq p hp r hr => unique q (sub i hi hq) p (sub i hi hp) r (sub i hi hr)
  choose! r prime core pay using hit
  let R := ∏i∈I,r i
  have payR : R∣G := (prod_dvd_prod_of_dvd (fun i => r i) X pay).trans all
  have two : R.Coprime (2^k) := Nat.Coprime.prod_left fun i hi =>
    ((prime i hi).coprime_iff_not_dvd.mpr (fun d => (Nat.not_even_iff_odd.mpr co)
      (even_iff_two_dvd.mpr (((Nat.prime_dvd_prime_iff_eq (prime i hi) Nat.prime_two).mp d) ▸ core i hi)))).pow_right _
  have ordinary : R.Coprime (∏p∈Q,p) := Nat.Coprime.prod_left fun i hi =>
    Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes (prime i hi) (hQ q hq).1).mpr
      (fun eq => (hQ q hq).2.2 (eq ▸ core i hi))
  change R∣(2^a+1)*K*(∏p∈Q,(p+1)) at payR
  rw [E] at payR
  have dv := two.dvd_of_dvd_mul_left (ordinary.dvd_of_dvd_mul_right payR)
  have count (F : Finset ι) (hf : F ⊆ I) :
      ArithmeticFunction.cardFactors (∏i∈F,r i)=F.card := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert i F hi ih =>
      have ii := hf (mem_insert_self i F)
      have sub : F⊆I := fun j h => hf (mem_insert_of_mem h)
      rw [prod_insert hi,ArithmeticFunction.cardFactors_mul (prime i ii).ne_zero
        (prod_pos (fun j h => (prime j (sub h)).pos)).ne',
        ArithmeticFunction.cardFactors_apply_prime (prime i ii),ih sub,card_insert_of_notMem hi]
      omega
  obtain ⟨z,hz⟩ := dv
  have pn : R ≠ 0 := (prod_pos (fun i hi => (prime i hi).pos)).ne'
  have zn : z ≠ 0 := fun eq => cnz (by simpa [eq] using hz)
  have quota := ArithmeticFunction.cardFactors_mul pn zn
  rw [←hz,show ArithmeticFunction.cardFactors R=I.card from count I (Subset.rfl)] at quota
  omega

theorem remove_three {a c : ℕ} (hc : Odd c) (ha : 0<a) (S : Finset ℕ)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏p∈S,(1+p))=2*(2^a*c)*(∏p∈S,p)) :
    (∀q∈S.erase 3,q.Prime ∧ q≠2 ∧ ¬q∣3*c) ∧
    (2^a+1)*1*(∏q∈S.erase 3,(q+1)) ∣ 2^(a+1)*(3*c)*(∏q∈S.erase 3,q) := by
  classical
  constructor
  · intro q hq
    obtain ⟨n3,qS⟩ := mem_erase.mp hq
    obtain ⟨pp,off⟩ := pr q qS
    exact ⟨pp,fun e => off (e ▸ (dvd_pow_self 2 ha.ne').mul_right c),fun d =>
      (pp.dvd_mul.mp d).elim (fun dv => n3 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp dv))
        (fun dv => off (dv.mul_left _))⟩
  · let U := ∏p∈c.primeFactors,(1+p^c.factorization p)
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc] at bal
    have h : (2^a+1)*U*(∏q∈S,(q+1))=2*(2^a*c)*(∏q∈S,q) := by simpa only [U,Nat.add_comm 1] using bal
    have nsub := prod_dvd_prod_of_subset (S.erase 3) S (fun q : ℕ => q+1) (erase_subset ..)
    have d : (2^a+1)*1*(∏q∈S.erase 3,(q+1)) ∣ (2^a+1)*U*(∏q∈S,(q+1)) :=
      mul_dvd_mul (mul_dvd_mul_left _ (one_dvd U)) nsub
    rw [h] at d
    apply d.trans
    have den : (∏q∈S,q) ∣ 3*(∏q∈S.erase 3,q) := by
      by_cases mem : 3∈S
      · rw [mul_prod_erase S (fun q : ℕ => q) mem]
      · rw [erase_eq_of_notMem mem]; exact dvd_mul_left ..
    convert mul_dvd_mul_left (2*(2^a*c)) den using 1; first | rfl | (rw [pow_succ]; ring)

end OMA.LayerBudget

/- The Mersenne leaf bound and forest decomposition invoked below are due to
VestigeClub, adammcarter and futurum-dev (lefttosolve2/open-math-agents PRs
46557 and 65946). Futurum-dev also gives exclusion from the absence of a
Mersenne prime in PR 63486. This version proves membership of the forced
prime in the component and applies to an arbitrary odd core. -/
namespace OMA.LayerBudget
open Finset

/-- A pure component for a quotient `(Y*D+1)/(Y+1)`, where both `Y` and `D`
are powers of two and `Y ≤ D`, must have the Mersenne prime `2*Y−1` as a
leaf, and the exponent of `Y` must be even. -/
theorem forced_mersenne_leaf {M E C t : ℕ} (high : 3 ≤ M) (size : M ≤ E)
    (source : C*(2^M+1) = 2^M*2^E+1) (T : Finset ℕ)
    (pr : ∀p∈T,p.Prime ∧ p≠2 ∧ p≠3)
    (closed : ∀p∈T,∀q,q.Prime → q≠2 → q∣p+1 → q∈T)
    (unique : ∀q∈T,∀p∈T,∀r∈T,q∣p+1 → q∣r+1 → p=r)
    (eqn : C*(∏p∈T,(p+1)) = 2^t*(∏p∈T,p)) :
    Even M ∧ ∃ q∈T, q.Prime ∧ q+1=2^(M+1) ∧ (M+1).Prime := by
  classical
  let A : ℚ := ∏p∈T,(1+1/(p:ℚ))
  let Y : ℚ := 2^M
  let D : ℚ := 2^E
  have Y8 : 8 ≤ Y := by
    change (8:ℚ) ≤ 2^M
    exact (by norm_num : (8:ℚ) = 2^3) ▸ pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) high
  have DY : Y ≤ D := pow_le_pow_right₀ (by norm_num) size
  have prodid : (C:ℚ)*(Y+1) = Y*D+1 := by dsimp [Y,D]; exact_mod_cast source
  have point : ∀ p∈T, (1:ℚ) ≤ 1+1/(p:ℚ) := fun _ _ => le_add_of_nonneg_right (by positivity)
  have lo : 1≤A := one_le_prod point
  have hi : A≤3/2 := pure_bound T pr closed unique
  have eqpow : A*(C:ℚ) = 2^t := by
    have prodpos : (0:ℚ)<((∏p∈T,p : ℕ):ℚ) := by exact_mod_cast prod_pos (fun p h => (pr p h).1.pos)
    dsimp only [A]
    rw [abundance (fun p h => (pr p h).1),div_mul_eq_mul_div]
    apply (div_eq_iff prodpos.ne').mpr
    rw [mul_comm _ (C:ℚ)]
    exact_mod_cast eqn
  have cpos : (0:ℚ) ≤ C := by positivity
  have CD : (C:ℚ) < D := by
    by_contra! h
    nlinarith only [prodid,Y8,DY,mul_le_mul_of_nonneg_right h (by linarith : 0≤Y+1)]
  have DC : D < 2*(C:ℚ) := by
    by_contra! h
    have YD := mul_le_mul_of_nonneg_right Y8 (by linarith : 0≤D)
    nlinarith only [prodid,YD,Y8,DY,mul_le_mul_of_nonneg_right h (by linarith : 0≤Y+1)]
  have same : t=E := by
    rcases lt_trichotomy t E with h|h|h
    · have hpow := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show t+1≤E by omega)
      rw [pow_succ,←eqpow] at hpow
      change A*C*2 ≤ D at hpow
      nlinarith only [DC,hpow,mul_le_mul_of_nonneg_right lo cpos]
    · exact h
    · have hpow := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show E+1≤t by omega)
      rw [pow_succ,←eqpow] at hpow
      change D*2 ≤ A*C at hpow
      nlinarith only [CD,hpow,mul_le_mul_of_nonneg_right hi cpos]
  have ac : A*C=D := by simpa only [D,same] using eqpow
  have far (q : ℕ) (hq : q∈T) : 2^M < q := by
    by_contra! bad
    have qpos : (0:ℚ)<q := by exact_mod_cast (pr q hq).1.pos
    have cmp : (q:ℚ) ≤ Y := by dsimp [Y]; exact_mod_cast bad
    have h1 : 1 + 1/(q:ℚ) ≤ A := by
      rw [show A = (1 + 1/(q:ℚ)) * ∏p∈T.erase q,(1+1/(p:ℚ)) from
        (Finset.mul_prod_erase T (fun p : ℕ => 1+1/(p:ℚ)) hq).symm]
      exact le_mul_of_one_le_right (by positivity) (one_le_prod fun p h => point p (mem_of_mem_erase h))
    have hY : 1+1/Y ≤ A := by linarith [one_div_le_one_div_of_le qpos cmp]
    have hYY := mul_le_mul_of_nonneg_right hY (by linarith : 0≤Y)
    have simplify : (1+1/Y)*Y=Y+1 := by field_simp [show Y≠0 by linarith]
    rw [simplify] at hYY
    nlinarith only [prodid,mul_le_mul_of_nonneg_right hYY cpos,congrArg (fun r:ℚ => r*Y) ac]
  obtain ⟨L,sub,leaves,pth⟩ := forest_leaves T (fun p h => ⟨(pr p h).1,(pr p h).2.1⟩) closed unique
  have boundary (k : ℕ) (hk : Odd k) (lower : M≤k) (hL : ∀q∈L,2^k < q) : False := by
    let W : ℚ := 2^k
    have YW : Y≤W := pow_le_pow_right₀ (by norm_num) lower
    have tbound := leaf_bound hk (high.trans lower) L (fun q h => ⟨(leaves q h).1,hL q h,(leaves q h).2⟩)
    have beyond : A ≤ (4*W)/(4*W-3) := pth.trans tbound
    have monotone : (4*W)/(4*W-3) ≤ (4*Y)/(4*Y-3) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith only [YW]
    have hu := (le_div_iff₀ (by linarith : 0<4*Y-3)).mp (beyond.trans monotone)
    have hdc : D*(4*Y-3) ≤ 4*Y*C := by
      rw [←ac]
      nlinarith only [mul_le_mul_of_nonneg_right hu cpos]
    have h := mul_le_mul_of_nonneg_right hdc (show 0≤Y+1 by linarith)
    have algebra := congrArg (fun r:ℚ => 4*Y*r) prodid
    have ge := mul_le_mul_of_nonneg_right Y8 (show 0≤D by linarith)
    nlinarith only [h,algebra,ge,DY,Y8]
  rcases Nat.even_or_odd M with ev | od
  · refine ⟨ev, ?_⟩
    by_contra! none
    have oddk : Odd (M+1) := ev.add_odd (by decide)
    apply boundary (M+1) oddk (by omega)
    intro q hq
    obtain ⟨pq,e,he⟩ := leaves q hq
    have qlarge := far q (sub hq)
    have egt : M < e := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0<2) h
      omega
    by_cases eq : e=M+1
    · have hmer : (2^(M+1)-1).Prime := by rwa [←eq,←he,Nat.add_sub_cancel]
      have ep := (Nat.prime_of_pow_sub_one_prime (by omega : M+1≠1) hmer).2
      exact False.elim (none q (sub hq) pq (eq ▸ he) ep)
    · have upper := Nat.pow_le_pow_right (by decide : 0<2) (show M+2≤e by omega)
      rw [show M+2=M+1+1 by omega,pow_succ] at upper
      have pos := Nat.one_le_pow (M+1) 2 (by decide)
      have two : 2≤(2:ℕ)^(M+1) := Nat.le_self_pow (by omega) 2
      omega
  · exact False.elim (boundary M od le_rfl (fun q h => far q (sub h)))

end OMA.LayerBudget

/- Prime-power times prime cyclotomic blocks. The product computations generalize
Acelogic’s SquarefreeBlocks.blocks_product and @futurum-dev’s product_pair from
lefttosolve2/open-math-agents PR 65946. The variable-base bounds and tower identity are new here. -/
namespace PrimePairLayers
open Finset Polynomial
open scoped BigOperators Classical



theorem blocks_product (X : ℕ) {m : ℕ} (hm : Odd m) :
    (∏ d ∈ m.divisors, (fun (X d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (-(X:ℤ))).natAbs) X d) = X^m+1 := by
  have ev := congrArg (Polynomial.eval (-(X:ℤ))) (prod_cyclotomic_eq_X_pow_sub_one hm.pos ℤ)
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at ev
  have hprod (I : Finset ℕ) (f : ℕ → ℤ) : (∏ i ∈ I, f i).natAbs = ∏ i ∈ I, (f i).natAbs := by
    classical
    induction I using Finset.induction_on with
    | empty => simp
    | insert t I ht ih => simp [prod_insert ht, Int.natAbs_mul, ih]
  dsimp only
  rw [←hprod, ev, hm.neg_pow, show -(X:ℤ)^m-1 = -((X:ℤ)^m+1) by ring, Int.natAbs_neg]
  exact_mod_cast Int.natAbs_natCast (X^m+1)

theorem product_pair (X : ℕ) {p q : ℕ} (pp : p.Prime) (pq : q.Prime) (hp : Odd p) (hq : Odd q) (ne : p≠q) :
    (fun (X d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (-(X:ℤ))).natAbs) X (p*q)*(X^p+1)*(X^q+1) = (X+1)*(X^(p*q)+1) := by
  classical
  have pn := pp.ne_one
  have qn := pq.ne_one
  have gp : p<p*q := by simpa using Nat.mul_lt_mul_of_pos_left pq.one_lt pp.pos
  have gq : q<p*q := by simpa using Nat.mul_lt_mul_of_pos_right pp.one_lt pq.pos
  have g1 : 1<p*q := pp.one_lt.trans gp
  have seteq : ({1,p,q,p*q} : Finset ℕ) = (p*q).divisors := by
    apply eq_of_subset_of_card_le
    · intro t ht
      simp only [mem_insert,mem_singleton] at ht
      apply Nat.mem_divisors.mpr
      refine ⟨?_,by positivity⟩
      rcases ht with rfl|rfl|rfl|rfl
      · exact one_dvd _
      · exact dvd_mul_right ..
      · exact dvd_mul_left ..
      · exact dvd_refl _
    · rw [((Nat.coprime_primes pp pq).mpr ne).card_divisors_mul,pp.divisors,pq.divisors]
      simp [pn.symm,qn.symm,g1.ne,gp.ne,gq.ne,ne]
  let cf := (fun (X d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (-(X:ℤ))).natAbs) X
  have b1 : cf 1=X+1 := by
    simp only [cf, Polynomial.cyclotomic_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    rw [show -(X:ℤ) - 1 = -((X:ℤ)+1) by ring, Int.natAbs_neg]
    exact_mod_cast Int.natAbs_natCast (X+1)
  have p1 := blocks_product X hp
  have q1 := blocks_product X hq
  change (∏i∈p.divisors,cf i)=X^p+1 at p1
  change (∏i∈q.divisors,cf i)=X^q+1 at q1
  simp [pp.divisors,pn.symm,b1] at p1
  simp [pq.divisors,qn.symm,b1] at q1
  have both := blocks_product X (hp.mul hq)
  change (∏i∈(p*q).divisors,cf i)=X^(p*q)+1 at both
  rw [←seteq] at both
  simp [pn.symm,qn.symm,g1.ne,gp.ne,gq.ne,ne,b1] at both
  change cf (p*q)*(X^p+1)*(X^q+1) = (X+1)*(X^(p*q)+1)
  rw [←p1,←q1,←both]; ring

/-- `p` may divide the index arbitrarily often. Repeated expansion moves those
extra copies to the base and leaves one copy of each prime in the index. -/
theorem factor_tower (X p q j : ℕ) (hp : p.Prime) (ho : Odd p) :
    (fun (X d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (-(X:ℤ))).natAbs) X (p^(j+1)*q) = (fun (X d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (-(X:ℤ))).natAbs) (X^(p^j)) (p*q) := by
  induction j generalizing X with
  | zero => simp
  | succ j ih =>
    have hd : p ∣ p^(j+1)*q := (dvd_pow_self p (by omega : j+1≠0)).mul_right q
    have hidx : p^(j+1+1)*q = (p^(j+1)*q)*p := by rw [pow_succ]; ring
    calc
      (fun (X d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (-(X:ℤ))).natAbs) X (p^(j+1+1)*q) = (fun (X d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (-(X:ℤ))).natAbs) (X^p) (p^(j+1)*q) := by
        simp only [hidx, ←cyclotomic_expand_eq_cyclotomic hp hd ℤ, expand_eval,
          ho.neg_pow, Nat.cast_pow]
      _ = (fun (X d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (-(X:ℤ))).natAbs) ((X^p)^(p^j)) (p*q) := ih _
      _ = (fun (X d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (-(X:ℤ))).natAbs) (X^(p^(j+1))) (p*q) := by rw [←pow_mul, pow_succ'];

/-- For every base at least four, the normalized two-prime block lies
strictly between one and four thirds. -/
theorem pair_bounds {X p q : ℕ} (hX : 4 ≤ X) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (ne : p ≠ q) :
    X^((p-1)*(q-1)) < (fun (X d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (-(X:ℤ))).natAbs) X (p*q) ∧
    3*(fun (X d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (-(X:ℤ))).natAbs) X (p*q) < 4*X^((p-1)*(q-1)) := by
  let x := X^p
  let y := X^q
  let z := X^(p*q)
  let C := (fun (X d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (-(X:ℤ))).natAbs) X (p*q)
  let D := X^((p-1)*(q-1))
  have pos : 0 < D := pow_pos (by omega) _
  have p1 := hp.one_lt
  have q1 := hq.one_lt
  have big (r : ℕ) (hr : 2 ≤ r) : 4*X ≤ X^r := by
    calc 4*X ≤ X^2 := by simpa [pow_two] using Nat.mul_le_mul_right X hX
         _ ≤ X^r := Nat.pow_le_pow_right (by omega) hr
  have hx : 4*X ≤ x := big _ p1
  have hy : 4*X ≤ y := big _ q1
  have hz : 4*X ≤ z := big _ (by nlinarith [Nat.mul_le_mul p1.le q1.le])
  have main : C*(x+1)*(y+1) = (X+1)*(z+1) := product_pair X hp hq op oq ne
  have exponents : (p-1)*(q-1)+p+q = p*q+1 := by
    obtain ⟨p',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    obtain ⟨q',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
    simp; ring
  have convert_eq : D*x*y = X*z := by
    dsimp [D,x,y,z]
    rw [←pow_add, ←pow_add, exponents, pow_succ, mul_comm]
  have dominates : X*(x+y+1) < x*y := by
    have h1 := Nat.mul_le_mul_right y (show 2*X+1 ≤ x by omega)
    have h2 := Nat.mul_le_mul_right x (show 2*X+1 ≤ y by omega)
    nlinarith only [hx,hy,hX,h1,h2]
  have low : D*(x+y+1) < z := by
    have h := Nat.mul_lt_mul_of_pos_left dominates pos
    by_contra! hnot
    nlinarith only [h,convert_eq,Nat.mul_le_mul_left X hnot]
  have upper : 3*(X+1)*(z+1) < 4*X*z := by
    nlinarith only [hX, hz, Nat.mul_le_mul_right z hX]
  change D < C ∧ 3*C < 4*D
  constructor
  · by_contra! h
    have bad := Nat.mul_le_mul_right (y+1) (Nat.mul_le_mul_right (x+1) h)
    nlinarith only [main,convert_eq,low,bad]
  · by_contra! h
    have bad := Nat.mul_le_mul_right (y+1) (Nat.mul_le_mul_right (x+1) h)
    nlinarith only [main,convert_eq,upper,bad]

theorem tower_window {b p q j : ℕ} (large : 4 ≤ (2^b)^(p^j))
    (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q) (ne : p ≠ q) :
    ∃ e : ℕ, 2^e < (fun (X d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (-(X:ℤ))).natAbs) (2^b) (p^(j+1)*q) ∧
      3 * (fun (X d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (-(X:ℤ))).natAbs) (2^b) (p^(j+1)*q) < 4*2^e := by
  refine ⟨b*(p^j*((p-1)*(q-1))), ?_⟩
  simp only [factor_tower _ _ _ _ hp op, pow_mul]
  simpa only [pow_mul] using pair_bounds large hp hq op oq ne

theorem higher_layer_large {b p j : ℕ} (hb : 0 < b) (hp : p.Prime) (hj : 0 < j) :
    4 ≤ (2^b)^(p^j) := by
  have big : 2 ≤ (2:ℕ)^b := Nat.le_self_pow hb.ne' 2
  have exponent : 2 ≤ p^j := hp.two_le.trans (Nat.le_self_pow hj.ne' p)
  calc 4 = (2:ℕ)^2 := by decide
       _ ≤ (2^b)^2 := Nat.pow_le_pow_left big _
       _ ≤ (2^b)^(p^j) := Nat.pow_le_pow_right (by omega) exponent

/-- A block in this dyadic window cannot be accounted for by a collection of
ordinary primes whose abundancy product is at most three halves. -/
theorem window_excludes {C e t : ℕ} {A : ℚ} (lo : 1 ≤ A) (hi : A ≤ 3/2)
    (left : 2^e < C) (right : 3*C < 4*2^e) (eq : A*C = 2^t) : False := by
  have pos : (0:ℚ) ≤ C := by positivity
  have hl : (2:ℚ)^e < C := by exact_mod_cast left
  have hr : (3:ℚ)*C < 4*2^e := by exact_mod_cast right
  by_cases h : t ≤ e
  · have hpow := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) h
    nlinarith only [hpow,hl,eq,mul_le_mul_of_nonneg_right lo pos]
  · have hpow := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show e+1 ≤ t by omega)
    rw [pow_succ] at hpow
    nlinarith only [hpow,hr,eq,mul_le_mul_of_nonneg_right hi pos]

theorem blocks_subset {X m : ℕ} (hm : Odd m) {I : Finset ℕ} (sub : I ⊆ m.divisors) :
    (∏ i ∈ I, (fun (X d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (-(X:ℤ))).natAbs) X i) ∣ X^m + 1 := by
  rw [←blocks_product X hm]
  exact Finset.prod_dvd_prod_of_subset _ _ _ sub

/-- When the index is an odd prime and the base is two, the sharper ordinary
abundancy bound 128/87 charges the block for every prime at least seven. -/
theorem single_window {p : ℕ} (hp : p.Prime) (op : Odd p) (large : 7 ≤ p) :
    ∃ e : ℕ, 2^e < (fun (X d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (-(X:ℤ))).natAbs) 2 p ∧ 64*(fun (X d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (-(X:ℤ))).natAbs) 2 p < 87*2^e := by
  let cf := (fun (X d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (-(X:ℤ))).natAbs) 2
  have b1 : cf 1 = 3 := by norm_num [cf, Polynomial.cyclotomic_one]
  have product := blocks_product 2 op
  change (∏ i ∈ p.divisors, cf i) = 2^p+1 at product
  simp [hp.divisors,hp.ne_one.symm,b1] at product
  change ∃ e : ℕ, 2^e < cf p ∧ 64*cf p < 87*2^e
  refine ⟨p-2, ?_⟩
  have height : 16 ≤ (2:ℕ)^(p-2) := by
    calc 16 = (2:ℕ)^4 := by decide
         _ ≤ 2^(p-2) := Nat.pow_le_pow_right (by decide) (by omega)
  have fac : (2:ℕ)^p = 2^(p-2)*4 := by
    calc (2:ℕ)^p = 2^((p-2)+2) := by congr 1; omega
         _ = 2^(p-2)*4 := by rw [pow_add]; norm_num
  rw [fac] at product
  omega

theorem single_window_excludes {C e t : ℕ} {A : ℚ} (lo : 1 ≤ A) (hi : A ≤ 128/87)
    (left : 2^e < C) (right : 64*C < 87*2^e) (eq : A*C = 2^t) : False := by
  have pos : (0:ℚ) ≤ C := by positivity
  have hl : (2:ℚ)^e < C := by exact_mod_cast left
  have hr : (64:ℚ)*C < 87*2^e := by exact_mod_cast right
  by_cases h : t ≤ e
  · have hpow := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) h
    nlinarith only [hpow,hl,eq,mul_le_mul_of_nonneg_right lo pos]
  · have hpow := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show e+1 ≤ t by omega)
    rw [pow_succ] at hpow
    nlinarith only [hpow,hr,eq,mul_le_mul_of_nonneg_right hi pos]

theorem window_of_tower {b p q j : ℕ} (large : 4 ≤ (2^b)^(p^j))
    (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q) (ne : p ≠ q) :
    (fun (X d : ℕ) => ∃ e : ℕ, 2^e < (fun (X d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (-(X:ℤ))).natAbs) X d ∧ 64*(fun (X d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (-(X:ℤ))).natAbs) X d < 87*2^e) (2^b) (p^(j+1)*q) := by
  obtain ⟨e,lo,hi⟩ := tower_window large hp hq op oq ne
  exact ⟨e,lo,by omega⟩

/-- If the odd part has two different primes, a second prime can be paired
with every repeated power of either. Thus the forest budget bounds every
multiplicity as well as the number of distinct primes. -/
theorem multisupport_bound {b m B : ℕ} (hb : 0 < b) (hm : Odd m)
    (two : 2 ≤ m.primeFactors.card) (budget : ∀ I : Finset ℕ, I ⊆ m.divisors →
      (∀ d ∈ I, (fun (X d : ℕ) => ∃ e : ℕ, 2^e < (fun (X d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (-(X:ℤ))).natAbs) X d ∧ 64*(fun (X d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (-(X:ℤ))).natAbs) X d < 87*2^e) (2^b) d) → I.card ≤ B) :
    m.divisors.card ≤ (B+2)^(B+2) := by
  classical
  have nonzero := hm.pos.ne'
  have od (p : ℕ) (h : p∈m.primeFactors) := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors h)
  have val (p : ℕ) (hp : p∈m.primeFactors) : m.factorization p ≤ B+1 := by
    obtain ⟨q,hq,ne⟩ := m.primeFactors.exists_mem_ne two p
    have pp := Nat.prime_of_mem_primeFactors hp
    have pq := Nat.prime_of_mem_primeFactors hq
    let J := Finset.range (m.factorization p-1)
    let idx := fun j : ℕ => p^(j+2)*q
    have cop := (Nat.coprime_primes pp pq).mpr ne.symm
    have sub : J.image idx ⊆ m.divisors := by
      intro k hk
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
      have lim : j < m.factorization p-1 := Finset.mem_range.mp hj
      apply Nat.mem_divisors.mpr ⟨?_,nonzero⟩
      exact (cop.pow_left (j+2)).mul_dvd_of_dvd_of_dvd
        ((pp.pow_dvd_iff_le_factorization nonzero).mpr (by omega)) (Nat.dvd_of_mem_primeFactors hq)
    have count := budget (J.image idx) sub (by
      intro k hk
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hk
      exact window_of_tower (j:=j+1) (higher_layer_large hb pp (by omega)) pp pq (od _ hp) (od _ hq) ne.symm)
    have inj : Set.InjOn idx J := by
      intro j _ k _ eq
      have h : p^(j+2) = p^(k+2) := Nat.eq_of_mul_eq_mul_right pq.pos eq
      have := Nat.pow_right_injective pp.two_le h
      omega
    rw [Finset.card_image_of_injOn inj,Finset.card_range] at count
    omega
  have cnt : m.primeFactors.card ≤ B+2 := by
    by_cases unit : b=1
    · let I := (m.primeFactors.erase 3).erase 5
      have count := budget I (by
        intro p h
        obtain ⟨_,h⟩ := Finset.mem_erase.mp h
        obtain ⟨_,h⟩ := Finset.mem_erase.mp h
        exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors h,nonzero⟩) (by
        intro p h
        obtain ⟨ne5,h⟩ := Finset.mem_erase.mp h
        obtain ⟨ne3,h⟩ := Finset.mem_erase.mp h
        have pp := Nat.prime_of_mem_primeFactors h
        have op := od _ h
        have large : 7 ≤ p := by
          by_contra! small
          interval_cases p <;> norm_num at *
        simpa [unit] using single_window pp op large)
      have h3 : m.primeFactors.card-1 ≤ (m.primeFactors.erase 3).card := Finset.pred_card_le_card_erase
      have h5 : (m.primeFactors.erase 3).card-1 ≤ I.card := Finset.pred_card_le_card_erase
      omega
    · obtain ⟨p,hp,_,_,_⟩ := Finset.one_lt_card.mp two
      let I := m.primeFactors.erase p
      let idx := fun q : ℕ => p*q
      have pp := Nat.prime_of_mem_primeFactors hp
      have large : 4 ≤ (2:ℕ)^b := calc
        4 = (2:ℕ)^2 := by decide
        _ ≤ 2^b := Nat.pow_le_pow_right (by decide) (by omega)
      have count := budget (I.image idx) (by
        intro t ht
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨ne,h⟩ := Finset.mem_erase.mp hq
        exact Nat.mem_divisors.mpr ⟨Nat.Prime.dvd_mul_of_dvd_ne ne.symm pp (Nat.prime_of_mem_primeFactors h)
          (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors h),nonzero⟩) (by
        intro t ht
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨ne,h⟩ := Finset.mem_erase.mp hq
        simpa [idx] using window_of_tower (j:=0) (by simpa using large) pp
          (Nat.prime_of_mem_primeFactors h) (od _ hp) (od _ h) ne.symm)
      have inj : Set.InjOn idx I := fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_left pp.pos eq
      rw [Finset.card_image_of_injOn inj] at count
      have add : I.card + 1 = m.primeFactors.card := Finset.card_erase_add_one hp
      omega
  rw [Nat.card_divisors nonzero]
  calc (∏ p ∈ m.primeFactors, (m.factorization p + 1)) ≤ ∏ _p ∈ m.primeFactors, (B+2) :=
         Finset.prod_le_prod' (fun p hp => by have := val p hp; omega)
       _ = (B+2)^m.primeFactors.card := by simp
       _ ≤ (B+2)^(B+2) := Nat.pow_le_pow_right (by omega) cnt

end PrimePairLayers
/- The periodic obstruction of futurum-dev in PR 63486 uses the modulus
`b*p+1` for a fixed prime and a power-of-three core. Choosing between `b+1`
and `b*p+1` bounds the period independently of `p`. The forest budget permits
an arbitrary fixed odd core. -/
namespace OMA.FixedValuation
open Finset

private theorem sieve_start {b p : ℕ} (hb : 0<b) (hp : p.Prime) :
    ∃ s : ℕ, s≤1 ∧ p.Coprime (b*p^s+1) ∧ b*p^s+1 ≤ b*(b+1)+1 := by
  by_cases dvd : p ∣ b+1
  · refine ⟨1,by decide,?_,?_⟩
    · apply hp.coprime_iff_not_dvd.mpr
      intro h
      have h1 : p∣1 := (Nat.dvd_add_right (show p∣b*p^1 by simp)).mp h
      exact hp.not_dvd_one h1
    · simp only [pow_one]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left b (Nat.le_of_dvd (by omega) dvd)) 1
  · refine ⟨0,by decide,by simpa using hp.coprime_iff_not_dvd.mpr dvd,?_⟩
    simpa using Nat.mul_le_mul_left b (show 1 ≤ b+1 by omega)

/-- The same period bound works for every odd prime `p` dividing the odd
part `m`. The quantities `b` and `B` can be fixed before `p` is chosen. -/
theorem uniform_power_obstruction {b m p B : ℕ} (hb : 0<b) (hm : Odd m)
    (hp : p.Prime) (op : Odd p)
    (budget : ∀ (N : ℕ) (C : ℕ → ℕ), (∏ i∈range N, C i) ∣ 2^(b*m)+1 →
      (∀ i < N, ∃ M E : ℕ, 3≤M ∧ M≤E ∧ ¬(M+1).Prime ∧ C i*(2^M+1)=2^M*2^E+1) → N≤B) :
    m.factorization p ≤ 1+(b*(b+1)+1)*(B+3) := by
  obtain ⟨s,hs,cop,period⟩ := sieve_start hb hp
  let d := b*p^s+1
  let h := d.totient
  let u := p^h
  let base := b*p^s
  let M (i : ℕ) := base*u^(i+2)
  have bpos : 0<base := by exact Nat.mul_pos hb (pow_pos hp.pos _)
  have d2 : 2≤d := by change 2≤base+1; omega
  have hpos : 0<h := Nat.totient_pos.mpr (by omega)
  have hlim : h≤b*(b+1)+1 := (Nat.totient_le d).trans period
  have hu : 2≤u := hp.two_le.trans (Nat.le_self_pow hpos.ne' _)
  have ou : Odd u := op.pow
  have mod1 : u ≡ 1 [MOD d] := Nat.ModEq.pow_totient cop
  have lower (i : ℕ) : 4≤u^(i+2) := by
    calc 4 = (2:ℕ)^2 := by decide
         _ ≤ u^2 := Nat.pow_le_pow_left hu _
         _ ≤ u^(i+2) := Nat.pow_le_pow_right (by omega) (by omega)
  have high (i : ℕ) : 3≤M i := by
    dsimp [M]
    nlinarith only [lower i,bpos,Nat.mul_le_mul_left base (lower i)]
  have blocked (i : ℕ) : ¬(M i+1).Prime := by
    have md : M i+1 ≡ d [MOD d] := by
      simpa [M,base,d] using ((mod1.pow (i+2)).mul_left base).add_right 1
    have dvd : d∣M i+1 := (md.dvd_iff (dvd_refl d)).mpr (dvd_refl d)
    have less : d < M i+1 := by
      change base+1 < base*u^(i+2)+1
      nlinarith only [bpos,Nat.mul_le_mul_left base (lower i)]
    exact Nat.not_prime_of_dvd_of_lt dvd d2 less
  have step (i : ℕ) : ∃ C : ℕ, 2^(M i*u)+1=(2^(M i)+1)*C := by
    exact (show 2^(M i)+1 ∣ 2^(M i*u)+1 by
      simpa only [pow_mul,one_pow] using ou.nat_add_dvd_pow_add_pow (2^(M i)) 1)
  choose C hC using step
  have move (i : ℕ) : M (i+1)=M i*u := by dsimp [M]; rw [pow_succ u (i+2)]; ring
  have tel (N : ℕ) : (2^(M 0)+1)*(∏i∈range N,C i)=2^(M N)+1 := by
    induction N with
    | zero => simp
    | succ i ih => rw [prod_range_succ,←mul_assoc,ih,←hC i,move]
  let N := B+1
  let J := s+h*(N+2)
  have bound : J≤1+(b*(b+1)+1)*(B+3) := by
    dsimp [J,N]
    exact Nat.add_le_add hs (Nat.mul_le_mul_right (B+3) hlim)
  by_contra! bad
  have divides := (hp.pow_dvd_iff_le_factorization hm.pos.ne').mpr (show J ≤ m.factorization p by omega)
  obtain ⟨k,hk⟩ := divides
  have ok : Odd k := hm.of_dvd_nat ⟨p^J,by simpa [Nat.mul_comm] using hk⟩
  have last : M N = b*p^J := by dsimp [M,base,u,J]; rw [pow_add p s, pow_mul p h]; ring
  have seed : 2^(M N)+1 ∣ 2^(b*m)+1 := by
    have split : b*m=M N*k := by rw [last,hk]; ring
    rw [split,pow_mul 2 (M N) k]
    simpa only [one_pow] using ok.nat_add_dvd_pow_add_pow (2^(M N)) 1
  have src : (∏i∈range N,C i) ∣ 2^(b*m)+1 := by
    apply Dvd.dvd.trans _ seed
    rw [←tel]
    exact dvd_mul_left ..
  have fail := budget N C src (by
    intro i _
    refine ⟨M i,M i*(u-1),high i,?_,blocked i,?_⟩
    · simpa using Nat.mul_le_mul_left (M i) (show 1 ≤ u-1 by omega)
    · have ex : M i + M i*(u-1)=M i*u := by
        have h := congrArg (fun k:ℕ => M i*k) (show (u-1)+1=u by omega)
        simpa [Nat.mul_add,Nat.add_comm] using h
      rw [←pow_add, ex,hC, Nat.mul_comm (C i) _])
  dsimp [N] at fail
  omega


open OMA.LayerBudget

/- The constant 128/87 is the intermediate bound in futurum-dev, PR 65946. -/
private theorem stronger_forest_bound (Q : Finset ℕ) (hp : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (closed : ∀p∈Q,∀q,q.Prime → q≠2 → q∣p+1 → q∈Q)
    (unique : ∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) :
    (∏p∈Q,(1+1/(p:ℚ)))≤128/87 := by
  classical
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  obtain ⟨L,sub,hleaves,path⟩ := forest_leaves Q (fun q h => ⟨(hp q h).1,(hp q h).2.1⟩) closed unique
  have late := leaf_bound (b:=3) (by decide) (by decide) (L.erase 7) (by
    intro q hq
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    obtain ⟨pr,e,eq⟩ := hleaves q mem
    refine ⟨pr,?_,e,eq⟩
    have nq := (hp q (sub mem)).2.2
    by_contra! low
    have four := mersenne_small pr eq (by norm_num at low; omega)
    norm_num at low
    omega)
  have bound : (∏q∈L,β q)≤(4/3:ℚ)*(32/29) := by
    by_cases seven : 7∈L
    · rw [←mul_prod_erase L β seven]
      rw [show β 7=(4/3:ℚ) by norm_num [β]]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      norm_num [β] at late ⊢
      exact late
    · rw [erase_eq_of_notMem seven] at late
      norm_num [β] at late ⊢
      linarith
  exact (path.trans bound).trans (by norm_num)

/-- For fixed `b`, the divisor count of the entire odd part has a bound
uniform in every prime divisor of `m`. Setting `b = 2^v` bounds all
solutions with a prescribed two-adic valuation `v` of their exponent. -/
theorem divisor_bound {b m c : ℕ} (hb : 0<b) (hm : Odd m) (hc : Odd c) {S : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime ∧ ¬p∣2^(b*m)*c)
    (bal : (∏ p ∈ (2^(b*m)*c).primeFactors, (1+p^(2^(b*m)*c).factorization p))*
      (∏ p ∈ S, (1+p)) = 2*(2^(b*m)*c)*(∏ p ∈ S,p)) :
    let B := ArithmeticFunction.cardFactors (3*c)
    m.divisors.card ≤ (if 2 ≤ m.primeFactors.card then (B+2)^(B+2) else 2+(b*(b+1)+1)*(B+3)) := by
  classical
  let B := ArithmeticFunction.cardFactors (3*c)
  let cap := 1+(b*(b+1)+1)*(B+3)
  change m.divisors.card ≤ (if 2 ≤ m.primeFactors.card then (B+2)^(B+2) else 2+(b*(b+1)+1)*(B+3))
  obtain ⟨good,div⟩ := remove_three hc (Nat.mul_pos hb hm.pos) S pr bal
  have core := (by decide : Odd 3).mul hc
  have val (p : ℕ) (h : p∈m.primeFactors) : m.factorization p ≤ cap := by
    apply uniform_power_obstruction hb hm (Nat.prime_of_mem_primeFactors h)
      (hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors h))
    intro N C product hits
    have count := family_budget core (dvd_mul_right 3 c) good div (range N) C product (by
      intro i hi T hT closed unique t eqn
      obtain ⟨M,E,high,sz,blocked,source⟩ := hits i (Finset.mem_range.mp hi)
      obtain ⟨_,q,_,_,_,pM⟩ := forced_mersenne_leaf high sz source T hT closed unique eqn
      exact blocked pM)
    simpa [B] using count
  by_cases two : 2 ≤ m.primeFactors.card
  · rw [if_pos two]
    apply PrimePairLayers.multisupport_bound hb hm two
    intro I sub window
    have product := PrimePairLayers.blocks_subset (X:=2^b) hm sub
    rw [←pow_mul] at product
    exact family_budget core (dvd_mul_right 3 c) good div I ((fun (X d : ℕ) => ((Polynomial.cyclotomic d ℤ).eval (-(X:ℤ))).natAbs) (2^b)) product (by
      intro i hi T hT closed unique t eqn
      obtain ⟨e,lo,up⟩ := window i hi
      let A : ℚ := ∏p∈T,(1+1/(p:ℚ))
      have lower : 1≤A := one_le_prod fun _ _ => le_add_of_nonneg_right (by positivity)
      have upper : A ≤ 128/87 := stronger_forest_bound T hT closed unique
      apply PrimePairLayers.single_window_excludes lower upper lo up (t:=t)
      have prodpos : (0:ℚ)<((∏p∈T,p : ℕ):ℚ) := by exact_mod_cast prod_pos (fun p h => (hT p h).1.pos)
      dsimp only [A]
      rw [abundance (fun p h => (hT p h).1), div_mul_eq_mul_div]
      apply (div_eq_iff prodpos.ne').mpr
      rw [mul_comm]
      exact_mod_cast eqn)
  · rw [if_neg two]
    rw [Nat.card_divisors hm.pos.ne']
    calc (∏ p ∈ m.primeFactors, (m.factorization p+1)) ≤ ∏ _p∈m.primeFactors,(cap+1) :=
           Finset.prod_le_prod' fun p h => by have := val p h; omega
         _ = (cap+1)^m.primeFactors.card := by simp
         _ ≤ (cap+1)^1 := Nat.pow_le_pow_right (by omega) (by omega)
         _ = 2+(b*(b+1)+1)*(B+3) := by simp [cap]; omega

end OMA.FixedValuation

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H1_R2
open Finset
open scoped BigOperators Classical

/- The admissible order partition is from the merged SeedPartition reduction R4. -/


theorem layer_count {a : ℕ} (ha : 0 < a) :
    ((2*a).divisors \ a.divisors).card = (ordCompl[2] a).divisors.card := by
  let t := a.factorization 2
  let m := ordCompl[2] a
  have am : 2^t*m=a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have ac : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_ordCompl Nat.prime_two ha.ne')
  have hU := Nat.divisors_subset_of_dvd (show 2*a≠0 by positivity) (dvd_mul_left a 2)
  rw [Finset.card_sdiff_of_subset hU]
  have powd (k : ℕ) : (2^k).divisors.card = k+1 := by simp [Nat.divisors_prime_pow Nat.prime_two]
  have ed : 2*a=2^(t+1)*m := by rw [←am,pow_succ]; ring
  conv_lhs => rw [ed,(ac.pow_left _).card_divisors_mul,powd,←am,(ac.pow_left _).card_divisors_mul,powd]
  change (t+1+1)*m.divisors.card - (t+1)*m.divisors.card = m.divisors.card
  rw [Nat.add_mul]; omega

theorem order_in_layers {a p : ℕ} (ha : 0 < a) (pp : p.Prime) (p2 : p ≠ 2) (hd : p ∣ 2^a+1) :
    orderOf (2 : ZMod p) ∈ (2*a).divisors \ a.divisors := by
  have hn : (2 : ZMod p)^a = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr hd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hz2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast hz)))
  refine Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one ?_,by positivity⟩,?_⟩
  · rw [Nat.mul_comm,pow_mul,hn]; norm_num
  · intro bad
    have hw := orderOf_dvd_iff_pow_eq_one.mp (Nat.mem_divisors.mp bad).1
    rw [hn] at hw
    apply hz2
    linear_combination -hw


/-- In a single admissible order, only primes above a fixed multiplicative
index need to be counted. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ m K : ℕ, 0 < m ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ o ∈ (2*a).divisors \ a.divisors,
        (S.filter (fun p => (p ∣ 2^a+1 ∧ p % 12 = 1 ∧ m * 2^(Nat.clog 2 p) < (m+1)*p ∧ ((1+p).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 p ∧ ((1+p)/2).Prime) ∧ orderOf (2 : ZMod p) = o ∧ c < (p-1)/o)).card ≤ K

/-- The total count in the exceptional case where the odd part is one prime
power, both its exponent and the power of two dividing a are large. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ m K L : ℕ, 0 < m ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let n := ordCompl[2] a
      n.primeFactors.card = 1 → L < n.divisors.card → L < 2^(a.factorization 2) →
      (S.filter (fun p => p ∣ 2^a+1 ∧ p % 12 = 1 ∧ m * 2^(Nat.clog 2 p) < (m+1)*p ∧ ((1+p).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 p ∧ ((1+p)/2).Prime)).card ≤ K

section Counting

private theorem regular_order_bound {a c L : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 0 < a)
    (pr : ∀ p ∈ S, p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*
      (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p))
    (regular : ¬ ((ordCompl[2] a).primeFactors.card=1 ∧ L < (ordCompl[2] a).divisors.card ∧ L < 2^(a.factorization 2))) :
    let B := ArithmeticFunction.cardFactors (3*c)
    (ordCompl[2] a).divisors.card ≤ max ((B+2)^(B+2)) (L+2+(L*(L+1)+1)*(B+3)) := by
  let n := ordCompl[2] a
  let b := 2^(a.factorization 2)
  let B := ArithmeticFunction.cardFactors (3*c)
  have eqn : b*n = a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have hn : Odd n := Nat.not_even_iff_odd.mp (fun h => Nat.not_dvd_ordCompl Nat.prime_two ha.ne'
    (even_iff_two_dvd.mp h))
  have cap := OMA.FixedValuation.divisor_bound (m:=n) (b:=b) (by positivity : 0<b) hn hc
    (S:=S) (by simpa only [eqn] using pr) (by simpa only [eqn] using bal)
  change n.divisors.card ≤ (if 2 ≤ n.primeFactors.card then (B+2)^(B+2) else 2+(b*(b+1)+1)*(B+3)) at cap
  change ¬ (n.primeFactors.card=1 ∧ L < n.divisors.card ∧ L < b) at regular
  change n.divisors.card ≤ max ((B+2)^(B+2)) (L+2+(L*(L+1)+1)*(B+3))
  by_cases many : 2 ≤ n.primeFactors.card
  · rw [if_pos many] at cap
    exact le_trans cap (le_max_left ..)
  rw [if_neg many] at cap
  apply le_trans _ (le_max_right ..)
  by_cases one : n.primeFactors.card=1
  · by_cases small : n.divisors.card ≤ L
    · omega
    have bL : b ≤ L := by by_contra! h; exact regular ⟨one,by omega,h⟩
    have norm := Nat.mul_le_mul_right (B+3) (Nat.add_le_add_right
      (Nat.mul_le_mul bL (Nat.add_le_add_right bL 1)) 1)
    omega
  · have empty := Finset.card_eq_zero.mp (show n.primeFactors.card=0 by omega)
    rw [Nat.card_divisors hn.pos.ne',empty,Finset.prod_empty]
    omega

private theorem small_indices (o c : ℕ) (T : Finset ℕ)
    (hs : ∀ p ∈ T, p.Prime ∧ 2<p ∧ orderOf (2 : ZMod p)=o ∧ (p-1)/o ≤ c) :
    T.card ≤ c := by
  let idx := fun p : ℕ => (p-1)/o
  have data (p : ℕ) (h : p∈T) : 0 < idx p ∧ o*idx p=p-1 := by
    obtain ⟨prime,large,ord,_⟩ := hs p h
    let : Fact p.Prime := ⟨prime⟩
    have ne : (2:ZMod p)≠0 := by
      intro h
      exact (not_le.mpr large) (Nat.le_of_dvd (by decide : 0<2)
        ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)))
    have od := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ne)
    rw [ord] at od
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) od) (Nat.pos_of_dvd_of_pos od (by omega)),Nat.mul_div_cancel' od⟩
  have count := Finset.card_le_card_of_injOn (s:=T) (t:=Finset.Icc 1 c) idx
    (fun p h => Finset.mem_Icc.mpr ⟨(data p h).1,(hs p h).2.2.2⟩)
    (fun p hp q hq e => by
      have h := (data p hp).2
      rw [e, (data q hq).2] at h
      have := (hs p hp).2.1
      have := (hs q hq).2.1
      omega)
  simpa using count

end Counting

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2.H1 := by
  classical
  intro fiber exceptional c hc hpowers
  obtain ⟨m₁,F,m₁pos,fiber⟩ := fiber c hc hpowers
  obtain ⟨m₂,J,L,m₂pos,exceptional⟩ := exceptional c hc hpowers
  let B := ArithmeticFunction.cardFactors (3*c)
  let D := max ((B+2)^(B+2)) (L+2+(L*(L+1)+1)*(B+3))
  let m := max m₁ m₂
  refine ⟨m,max J (D*(c+F)),lt_of_lt_of_le m₁pos (le_max_left ..),?_⟩
  intro a S b u ha he hcard hsub pr bal
  let P := fun (m p : ℕ) => p ∣ 2^a+1 ∧ p % 12 = 1 ∧ m * 2^(Nat.clog 2 p) < (m+1)*p ∧ ((1+p).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 p ∧ ((1+p)/2).Prime
  let T := S.filter (P m)
  change T.card ≤ _
  have mono {j p : ℕ} (hj : j ≤ m) (h : P m p) : P j p := by
    obtain ⟨div,res,hg,w,prime⟩ := h
    refine ⟨div,res,?_,w,prime⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hj
    rw [hk] at hg
    have pp : p ≤ 2 ^ Nat.clog 2 p := Nat.le_pow_clog (by decide) p
    have ek := Nat.mul_le_mul_left k pp
    change (j+k)*2^Nat.clog 2 p < (j+k+1)*p at hg
    rw [Nat.add_mul,show j+k+1=j+1+k by omega,Nat.add_mul] at hg
    omega
  by_cases exc : (ordCompl[2] a).primeFactors.card=1 ∧ L < (ordCompl[2] a).divisors.card ∧ L < 2^(a.factorization 2)
  · apply le_trans _ (le_max_left ..)
    apply le_trans _ (exceptional a S ha he hcard hsub pr bal exc.1 exc.2.1 exc.2.2)
    exact Finset.card_le_card fun p h => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp h).1,mono (le_max_right ..) (Finset.mem_filter.mp h).2⟩
  apply le_trans _ (le_max_right ..)
  have bound : (ordCompl[2] a).divisors.card ≤ D := regular_order_bound hc (by omega) pr bal exc
  let O := (2*a).divisors \ a.divisors
  let ord := fun p : ℕ => orderOf (2 : ZMod p)
  have hT (p : ℕ) (h : p∈T) := Finset.mem_filter.mp h
  have maps : (T : Set ℕ).MapsTo ord O := fun p h =>
    order_in_layers (by omega) (pr p (hT p h).1).1 (by have := (Finset.mem_Icc.mp (hsub (hT p h).1)).1; omega) (hT p h).2.1
  have each (o : ℕ) (ho : o∈O) : (T.filter (fun p => ord p=o)).card ≤ c+F := by
    let V := T.filter (fun p => ord p=o)
    let W := V.filter fun p => (p-1)/o ≤ c
    have low : W.card ≤ c := small_indices o c W (by
      intro p h
      obtain ⟨hv,hi⟩ := Finset.mem_filter.mp h
      obtain ⟨ht,ord⟩ := Finset.mem_filter.mp hv
      exact ⟨(pr p (hT p ht).1).1,(Finset.mem_Icc.mp (hsub (hT p ht).1)).1,ord,hi⟩)
    have high : (V.filter (fun p => ¬ (p-1)/o ≤ c)).card ≤ F := by
      apply le_trans _ (fiber a S ha he hcard hsub pr bal o ho)
      apply Finset.card_le_card
      intro p h
      obtain ⟨hv,hi⟩ := Finset.mem_filter.mp h
      obtain ⟨ht,ord⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨(hT p ht).1,mono (le_max_left ..) (hT p ht).2,ord,by omega⟩
    have split := Finset.card_filter_add_card_filter_not (s:=V) (p:=fun p => (p-1)/o ≤ c)
    change V.card ≤ _
    change (V.filter _).card ≤ c at low
    omega
  calc T.card = ∑ o∈O,(T.filter (fun p => ord p=o)).card := Finset.card_eq_sum_card_fiberwise maps
       _ ≤ ∑ _o∈O,(c+F) := Finset.sum_le_sum each
       _ = (ordCompl[2] a).divisors.card*(c+F) := by simp [O,layer_count (by omega : 0<a)]
       _ ≤ D*(c+F) := Nat.mul_le_mul_right _ bound

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H1_R2
