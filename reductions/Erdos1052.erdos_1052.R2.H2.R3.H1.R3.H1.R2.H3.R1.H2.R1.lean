import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R1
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


private theorem abundance {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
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

private theorem pure_bound (Q : Finset ℕ) (hp : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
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
private theorem family_budget {a k c extra : ℕ} (co : Odd c) (has3 : 3∣c) {Q : Finset ℕ} (hQ : ∀ q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣c)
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

private theorem remove_three {a c : ℕ} (hc : Odd c) (ha : 0<a) (S : Finset ℕ)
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
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.sigma_power_two_times ha hc] at bal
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
    convert mul_dvd_mul_left (2*(2^a*c)) den using 1
    rw [pow_succ]
    ring

/-- A source strictly between a power of two and four thirds of that
power must use a prime factor of the odd core. -/
private theorem gap_component {C j t : ℕ} (hlo : 2^j < C) (hhi : 3*C < 4*2^j)
    (T : Finset ℕ) (pr : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (closed : ∀ p ∈ T, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ T)
    (unique : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ p+1 → q ∣ r+1 → p=r)
    (eqn : C * (∏ p ∈ T, (p+1)) = 2 ^ t * (∏ p ∈ T, p)) : False := by
  let A : ℚ := ∏ p ∈ T, (1+1/(p:ℚ))
  have hA : 1 ≤ A := one_le_prod fun _ _ => le_add_of_nonneg_right (by positivity)
  have hB : A ≤ 3/2 := pure_bound T pr closed unique
  have hab : A * (C:ℚ) = 2^t := by
    have prodpos : (0:ℚ)<((∏p∈T,p : ℕ):ℚ) := by exact_mod_cast prod_pos (fun p h => (pr p h).1.pos)
    dsimp only [A]
    rw [abundance (fun p hp => (pr p hp).1),div_mul_eq_mul_div]
    apply (div_eq_iff prodpos.ne').mpr
    rw [mul_comm _ (C:ℚ)]
    exact_mod_cast eqn
  have hC : (2:ℚ)^j < C := by exact_mod_cast hlo
  have hD : 3*(C:ℚ) < 4*2^j := by exact_mod_cast hhi
  have hc0 : (0:ℚ) ≤ C := by positivity
  have low : (2:ℚ)^j < 2^t := by
    rw [←hab]
    exact hC.trans_le (by simpa using mul_le_mul_of_nonneg_right hA hc0)
  have high : (2:ℚ)^t < 2^(j+1) := by
    rw [←hab, pow_succ]
    nlinarith only [hD, mul_le_mul_of_nonneg_right hB hc0]
  have left : j < t := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp low
  have right : t < j+1 := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp high
  omega

/-- The sum of the powers of the prime factors in 3c bounds the number
of dyadic-interval factors, counted with multiplicity. -/
theorem list_budget {a c : ℕ} (hc : Odd c) (ha : 0<a) {S : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*
      (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p))
    (L : List ℕ) (hL : L.prod ∣ 2^a+1)
    (hg : ∀ C ∈ L, ∃ j : ℕ, 2^j<C ∧ 3*C<4*2^j) :
    L.length ≤ ArithmeticFunction.cardFactors (3*c) := by
  classical
  obtain ⟨hs,hd⟩ := remove_three hc ha S pr bal
  have hprod : (∏ i : Fin L.length, L.get i) = L.prod := by
    rw [← List.prod_ofFn]
    simp
  have budget := family_budget ((by decide : Odd 3).mul hc) (dvd_mul_right 3 c) hs hd
    (Finset.univ : Finset (Fin L.length)) L.get (hprod ▸ hL) (by
      intro i _ T hp hclosed huniq t eqn
      obtain ⟨j,hlo,hhi⟩ := hg _ (List.get_mem _ _)
      exact gap_component hlo hhi T hp hclosed huniq eqn)
  simpa using budget

end OMA.LayerBudget

/- Multiplicity in the odd index of the non-five Aurifeuillean factor. -/

namespace Erdos1052.AurifeuilleTower

/-- The smaller of the two Aurifeuillean denominators gives a quotient
strictly inside a dyadic interval. Its product with the old seed divides
the new seed. -/
theorem factor_step (m k : ℕ) (hm : Odd m) (hm7 : 7 ≤ m) (hk : Odd k) (hk3 : 3 ≤ k) :
    ∃ C t : ℕ, 2^t<C ∧ 3*C<4*2^t ∧ (4^m+1)*C ∣ 4^(m*k)+1 := by
  let z : GaussianInt := ⟨1, 1⟩

  let F (n : ℕ) : ℕ := (z ^ n - 1).norm.natAbs

  let G (n : ℕ) : ℕ := (z ^ n + 1).norm.natAbs

  have cast_F (n : ℕ) : (F n : ℤ) = (z ^ n - 1).norm :=
    Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)

  have cast_G (n : ℕ) : (G n : ℤ) = (z ^ n + 1).norm :=
    Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)


  have norm_dvd {u v : GaussianInt} (h : u ∣ v) : u.norm.natAbs ∣ v.norm.natAbs := by
    obtain ⟨k, rfl⟩ := h
    exact ⟨k.norm.natAbs, by rw [Zsqrtd.norm_mul, Int.natAbs_mul]⟩

  have factor_dvd {n m : ℕ} (h : n ∣ m) : F n ∣ F m :=
    norm_dvd (dvd_pow_sub_one_of_dvd h)

  have other_factor_dvd (n k : ℕ) (hk : Odd k) : G n ∣ G (n * k) := by
    apply norm_dvd
    simpa [pow_mul] using hk.add_dvd_pow_add_pow (z ^ n) (1 : GaussianInt)

  have factor_pair {n : ℕ} (hn : Odd n) : F n * G n = 4 ^ n + 1 := by
    obtain ⟨k, hk⟩ := hn
    have hshape : n = 2 * k + 1 := by omega
    have h4 : z ^ 4 = ((-4 : ℤ) : GaussianInt) := by decide
    have h2 : z ^ 2 = (⟨0, 2⟩ : GaussianInt) := by decide
    have hprod : (z ^ n - 1) * (z ^ n + 1) = z ^ (4 * k) * z ^ 2 - 1 := by
      rw [← pow_add, show 4*k+2 = n*2 by omega, pow_mul]
      ring
    apply Int.ofNat_injective
    change ((F n * G n : ℕ) : ℤ) = ((4 ^ n + 1 : ℕ) : ℤ)
    push_cast
    rw [cast_F, cast_G, ← Zsqrtd.norm_mul, hprod, pow_mul, h4, ← Int.cast_pow, h2]
    rw [hshape, pow_add, pow_mul]
    simp [Zsqrtd.norm, Zsqrtd.re_mul, Zsqrtd.im_mul, sq]
    ring_nf
    rw [show (16 : ℤ) ^ k = (-4 : ℤ)^k * (-4 : ℤ)^k by rw [← mul_pow]; norm_num]
    have hreal : ((-4 : GaussianInt) ^ k).re = (-4 : ℤ)^k := by
      change (((-4 : ℤ) : GaussianInt)^k).re = _
      rw [← Int.cast_pow, Zsqrtd.re_intCast]
    have himag : ((-4 : GaussianInt) ^ k).im = 0 := by
      change (((-4 : ℤ) : GaussianInt)^k).im = _
      rw [← Int.cast_pow, Zsqrtd.im_intCast]
    rw [hreal, himag]
    ring

  have coordinates_of_odd_power (j : ℕ) :
      (((z ^ (2*j+1)).re = (2 : ℤ)^j) ∨ (z ^ (2*j+1)).re = -(2 : ℤ)^j) ∧
      (((z ^ (2*j+1)).im = (2 : ℤ)^j) ∨ (z ^ (2*j+1)).im = -(2 : ℤ)^j) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 2*(j+1)+1=(2*j+1)+2 by omega, pow_add,
        show z^2=(⟨0,2⟩ : GaussianInt) by decide, Zsqrtd.re_mul, Zsqrtd.im_mul, pow_succ (2:ℤ)]
      simp only [mul_zero, neg_one_mul, zero_add, add_zero]
      rcases ih with ⟨hr | hr, hi | hi⟩ <;> rw [hr, hi] <;> simp


  have opposite_deviations {m j : ℕ} (e : m=2*j+1) :
      (F m + 2^(j+1) = 2^m+1 ∧ G m = 2^m+1+2^(j+1)) ∨
      (G m + 2^(j+1) = 2^m+1 ∧ F m = 2^m+1+2^(j+1)) := by
    let x := z^m
    have hn : x.norm = (2:ℤ)^m := by
      change (Zsqrtd.normMonoidHom (z^m)) = _
      rw [map_pow, show Zsqrtd.normMonoidHom z = 2 by decide]
    have hf : (F m : ℤ) = x.norm + 1 - 2*x.re := by
      rw [cast_F]; change (x-1).norm = _
      simp [Zsqrtd.norm]
      ring
    have hg : (G m : ℤ) = x.norm + 1 + 2*x.re := by
      rw [cast_G]; change (x+1).norm = _
      simp [Zsqrtd.norm]
      ring
    have signs : x.re = (2 : ℤ)^j ∨ x.re = -(2 : ℤ)^j := by
      dsimp [x]; rw [e]; exact (coordinates_of_odd_power j).1
    rw [hn] at hf hg
    rcases signs with h | h
    · left; rw [h] at hf hg
      constructor <;> zify <;> rw [pow_succ] <;> linarith
    · right; rw [h] at hf hg
      constructor <;> zify <;> rw [pow_succ] <;> linarith

  have interval_by_deviation {A T u d y : ℕ}
      (hT : 2 ≤ T) (hu : 2 ≤ u) (hA : 8*T ≤ A)
      (hd : d+T = A+1) (hlo : A*u^2+1 ≤ y+T*u)
      (hhi : y ≤ A*u^2+1+T*u) : d*u^2 < y ∧ 3*y < 4*d*u^2 := by
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hu
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hT
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hA
    have hs := congrArg (fun a : ℕ => a*u^2) hd
    have low : u^2+T*u < T*u^2+1 := by rw [hv, ht]; ring_nf; omega
    have high : 3*(A*u^2+1+T*u)+4*T*u^2 < 4*((A+1)*u^2) := by
      rw [hb, hv, ht]; ring_nf; omega
    constructor <;> nlinarith only [hs, hlo, hhi, low, high]


  have layer_gap {m k : ℕ} (hm : Odd m) (hk : Odd k) (hm7 : 7 ≤ m) (hk3 : 3 ≤ k) :
      ∃ D : ℕ, (D = F (m*k) / F m ∨ D = G (m*k) / G m) ∧
        D ∣ (4^(m*k)+1)/(4^m+1) ∧ 2^(m*k-m) < D ∧ 3*D < 4*2^(m*k-m) := by
    obtain ⟨j, hj⟩ := hm
    have hmj : m = 2*j+1 := by omega
    have hmOdd : Odd m := ⟨j, hj⟩
    obtain ⟨b, hb⟩ := hk
    have hkb : k = 2*b+1 := by omega
    have hkOdd : Odd k := ⟨b, hb⟩
    let l := m*b
    let u := 2^l
    have hidx : m*k = m+l*2 := by rw [hkb]; dsimp [l]; ring
    have hl : 1 ≤ l := Nat.mul_pos (by omega) (by omega)
    have hu : 2 ≤ u := Nat.pow_le_pow_right (by decide : 0 < 2) hl
    have hbase : 2 ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ j+1)
    have h8 : 8*2^(j+1) ≤ 2^m := by
      rw [show 8*2^(j+1) = 2^(3+(j+1)) by rw [pow_add 2 3 (j+1)]; norm_num]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hscale : 2^(m*k-m) = u^2 := by
      rw [show m*k-m=l*2 by omega, pow_mul]
    have hcenter : 2^(m*k) = 2^m*u^2 := by rw [hidx, pow_add, pow_mul]
    have hdelta : 2^(j+l+1) = 2^(j+1)*u := by rw [show j+l+1=j+1+l by omega, pow_add]
    have hn := opposite_deviations (m:=m*k) (j:=j+l) (by omega)
    rw [hcenter, hdelta] at hn
    have hF : 2^m*u^2+1 ≤ F (m*k)+2^(j+1)*u ∧ F (m*k) ≤ 2^m*u^2+1+2^(j+1)*u := by omega
    have hG : 2^m*u^2+1 ≤ G (m*k)+2^(j+1)*u ∧ G (m*k) ≤ 2^m*u^2+1+2^(j+1)*u := by omega
    obtain ⟨f, hf⟩ := factor_dvd (dvd_mul_right m k)
    obtain ⟨g, hg⟩ := other_factor_dvd m k hkOdd
    have hprod : 4^(m*k)+1 = (4^m+1)*(f*g) := by
      rw [← factor_pair (hmOdd.mul hkOdd), ← factor_pair hmOdd, hf, hg]; ring
    have hquot : (4^(m*k)+1)/(4^m+1) = f*g := by
      rw [hprod, Nat.mul_div_cancel_left _ (by positivity)]
    have fpos : 0 < F m := by
      have h := factor_pair hmOdd
      by_contra! h0; rw [Nat.eq_zero_of_le_zero h0, zero_mul] at h; exact Nat.noConfusion h
    have gpos : 0 < G m := by
      have h := factor_pair hmOdd
      by_contra! h0; rw [Nat.eq_zero_of_le_zero h0, mul_zero] at h; exact Nat.noConfusion h
    have finish (d y x : ℕ) (he : y = d*x) (hd : d+2^(j+1)=2^m+1)
        (hy : 2^m*u^2+1 ≤ y+2^(j+1)*u ∧ y ≤ 2^m*u^2+1+2^(j+1)*u) :
        2^(m*k-m) < x ∧ 3*x < 4*2^(m*k-m) := by
      obtain ⟨low, high⟩ := interval_by_deviation hbase hu h8 hd hy.1 hy.2
      rw [he] at low high
      rw [hscale]
      exact ⟨Nat.lt_of_mul_lt_mul_left low, Nat.lt_of_mul_lt_mul_left
        (show d*(3*x)<d*(4*u^2) by simpa only [mul_assoc, mul_left_comm, mul_comm] using high)⟩
    rw [hquot]
    rcases opposite_deviations hmj with ⟨hsmall,_⟩ | ⟨hsmall,_⟩
    · exact ⟨f, Or.inl (by rw [hf, Nat.mul_div_cancel_left _ fpos]), dvd_mul_right f g,
        finish _ _ _ hf hsmall hF⟩
    · exact ⟨g, Or.inr (by rw [hg, Nat.mul_div_cancel_left _ gpos]), dvd_mul_left g f,
        finish _ _ _ hg hsmall hG⟩
  obtain ⟨D, _, hd, hlo, hhi⟩ := layer_gap hm hk hm7 hk3
  have hmdiv : 4^m+1 ∣ 4^(m*k)+1 := by
    simpa only [pow_mul, one_pow] using hk.nat_add_dvd_pow_add_pow (4^m) 1
  refine ⟨D,m*k-m,hlo,hhi,?_⟩
  obtain ⟨y,hy⟩ := hd
  refine ⟨y,?_⟩
  calc 4^(m*k)+1 = (4^m+1)*((4^(m*k)+1)/(4^m+1)) := (Nat.mul_div_cancel' hmdiv).symm
       _ = _ := by rw [hy, Nat.mul_assoc]

end Erdos1052.AurifeuilleTower

namespace OMA.LayerChain

/-- Every odd prime factor in the list can extend a partial factorization after
the exponent has reached seven. Products of overlapping factors are allowed
only when the full product divides the power sum. -/
private theorem chain_of_list
    (step : ∀ m k : ℕ, Odd m → 7 ≤ m → Odd k → 3 ≤ k →
      ∃ C t : ℕ, 2 ^ t < C ∧ 3 * C < 4 * 2 ^ t ∧
        (4 ^ m + 1) * C ∣ 4 ^ (m * k) + 1)
    (L : List ℕ) (hL : ∀ k ∈ L, Odd k ∧ 3 ≤ k) :
    Odd L.prod ∧ 3 ^ L.length ≤ L.prod ∧
      ∃ F : List ℕ, L.length ≤ F.length + 2 ∧ F.prod ∣ 4 ^ L.prod + 1 ∧
        ∀ C ∈ F, ∃ t : ℕ, 2 ^ t < C ∧ 3 * C < 4 * 2 ^ t := by
  induction L with
  | nil =>
    exact ⟨by decide, by decide, [], by simp, by simp, by simp⟩
  | cons k L ih =>
    obtain ⟨hk, h3⟩ := hL k List.mem_cons_self
    obtain ⟨hm, hsize, F, hlen, hd, hF⟩ := ih (fun j hj => hL j (List.mem_cons_of_mem _ hj))
    refine ⟨by simpa using hk.mul hm, ?_, ?_⟩
    · simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul h3 hsize
    · by_cases h7 : 7 ≤ L.prod
      · obtain ⟨C, t, hlow, hhigh, hdiv⟩ := step _ _ hm h7 hk h3
        refine ⟨C :: F, by simp only [List.length_cons]; omega, ?_, ?_⟩
        · simpa only [List.prod_cons, Nat.mul_comm k L.prod, Nat.mul_comm C F.prod] using
            (Nat.mul_dvd_mul_right hd C).trans hdiv
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | h
          · exact ⟨t, hlow, hhigh⟩
          · exact hF u h
      · have small : L.length ≤ 1 := by
          by_contra! hl
          have := (Nat.pow_le_pow_right (by decide : 0 < 3) hl).trans hsize
          norm_num at this
          omega
        exact ⟨[], by simp only [List.length_cons, List.length_nil]; omega, by simp, by simp⟩

/-- An odd exponent with Ω(n) prime factors supplies at least Ω(n) − 2
simultaneous divisors in the prescribed dyadic intervals. -/
theorem exists_factor_list
    (step : ∀ m k : ℕ, Odd m → 7 ≤ m → Odd k → 3 ≤ k →
      ∃ C t : ℕ, 2 ^ t < C ∧ 3 * C < 4 * 2 ^ t ∧
        (4 ^ m + 1) * C ∣ 4 ^ (m * k) + 1)
    {n : ℕ} (hn : Odd n) :
    ∃ F : List ℕ, n.primeFactorsList.length - 2 ≤ F.length ∧
      F.prod ∣ 4 ^ n + 1 ∧ ∀ C ∈ F, ∃ t : ℕ, 2 ^ t < C ∧ 3 * C < 4 * 2 ^ t := by
  have good : ∀ k ∈ n.primeFactorsList, Odd k ∧ 3 ≤ k := by
    intro k hk
    have hkodd := hn.of_dvd_nat (Nat.dvd_of_mem_primeFactorsList hk)
    have htwo := (Nat.prime_of_mem_primeFactorsList hk).two_le
    exact ⟨hkodd, by have := Nat.odd_iff.mp hkodd; omega⟩
  obtain ⟨_, _, F, hlen, hd, hF⟩ := chain_of_list step _ good
  rw [Nat.prod_primeFactorsList hn.pos.ne'] at hd
  exact ⟨F, by omega, hd, hF⟩

end OMA.LayerChain

namespace OMA.OrderFibers

open scoped BigOperators

theorem divisors_card_le_two_pow (n : ℕ) :
    n.divisors.card ≤ 2 ^ n.primeFactorsList.length := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [Nat.card_divisors hn, ← ArithmeticFunction.cardFactors_apply,
    ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, n.support_factorization, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' (fun p _ => (n.factorization p).lt_two_pow_self)

/-- The order of 2 at an odd prime in the binary seed is four times a divisor
of the odd exponent. -/
theorem order_four_times_divisor {n t : ℕ} (ht : t.Prime) (hlarge : 2 < t)
    (hd : t ∣ 4 ^ n + 1) :
    ∃ d : ℕ, d ∣ n ∧ orderOf (2 : ZMod t) = 4 * d := by
  have : Fact t.Prime := ⟨ht⟩
  let o := orderOf (2 : ZMod t)
  have htwo : (2 : ZMod t) ≠ 0 := by
    intro z
    have dv := (ZMod.natCast_eq_zero_iff 2 t).mp (by simpa using z)
    exact (not_le.mpr hlarge) (Nat.le_of_dvd (by decide) dv)
  have hneg : (2 : ZMod t) ^ (2 * n) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have hz := (ZMod.natCast_eq_zero_iff _ t).mpr hd
    push_cast at hz
    simpa [pow_mul, Nat.cast_ofNat, show (2 : ZMod t)^2 = 4 by ring] using hz
  have hfour : o ∣ 4 * n := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 4*n = 2*n*2 by omega, pow_mul, hneg]; simp
  obtain ⟨k, hk⟩ := hfour
  have hodd : Odd k := by
    by_contra hk'
    obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp hk'
    have he : 2*n = o*j := by nlinarith [hk]
    have hz : (2 : ZMod t) ^ (2*n) = 1 := orderOf_dvd_iff_pow_eq_one.mp ⟨j, he⟩
    rw [hneg] at hz
    apply htwo
    linear_combination -hz
  have h4o : 4 ∣ o := by
    have cp : Nat.Coprime 4 k := (Nat.coprime_two_left.mpr hodd).pow_left 2
    exact cp.dvd_of_dvd_mul_right (hk ▸ dvd_mul_right 4 n)
  obtain ⟨d, hd⟩ := h4o
  exact ⟨d, ⟨k, by nlinarith [hd, hk]⟩, hd⟩

theorem bounded_index_count {n H : ℕ} (hn : Odd n) (T : Finset ℕ)
    (hT : ∀ t ∈ T, t.Prime ∧ 2 < t ∧ t ∣ 4 ^ n + 1 ∧
      (t-1) / orderOf (2 : ZMod t) ≤ H) :
    T.card ≤ 2 ^ n.primeFactorsList.length * H := by
  classical
  let d := fun t : ℕ => orderOf (2 : ZMod t) / 4
  let h := fun t : ℕ => (t-1) / orderOf (2 : ZMod t)
  have data (t : ℕ) (hmem : t ∈ T) :
      d t ∈ n.divisors ∧ h t ∈ Finset.Icc 1 H ∧ t = 4 * d t * h t + 1 := by
    obtain ⟨ht, hlarge, hseed, hH⟩ := hT t hmem
    have : Fact t.Prime := ⟨ht⟩
    obtain ⟨e, he, ho⟩ := order_four_times_divisor ht hlarge hseed
    have htwo : (2 : ZMod t) ≠ 0 := by
      intro z
      have dv := (ZMod.natCast_eq_zero_iff 2 t).mp (by simpa using z)
      exact (not_le.mpr hlarge) (Nat.le_of_dvd (by decide) dv)
    have hdiv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one htwo)
    have eqn := Nat.mul_div_cancel' hdiv
    have hde : d t = e := by simp [d, ho]
    refine ⟨Nat.mem_divisors.mpr ⟨hde ▸ he, hn.pos.ne'⟩, Finset.mem_Icc.mpr ⟨?_, hH⟩, ?_⟩
    · dsimp [h]
      exact Nat.div_pos (Nat.le_of_dvd (by omega) hdiv)
        (Nat.pos_of_dvd_of_pos hdiv (by omega))
    · dsimp [h]; rw [hde, ← ho, eqn]; omega
  have bound := Finset.card_le_card_of_injOn (s := T) (t := n.divisors ×ˢ Finset.Icc 1 H)
    (fun t => (d t, h t))
    (fun t ht => Finset.mem_product.mpr ⟨(data t ht).1, (data t ht).2.1⟩)
    (fun s hs t ht eq => by
      have hd := congrArg Prod.fst eq
      have hh := congrArg Prod.snd eq
      change d s = d t at hd
      change h s = h t at hh
      rw [(data s hs).2.2, hd, hh, ← (data t ht).2.2])
  simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] at bound
  exact bound.trans (Nat.mul_le_mul_right H (divisors_card_le_two_pow n))

/-- Roots with the same order divide the smaller power sum at that order. -/
theorem root_dvd_order_block {d t : ℕ} (hd : 0 < d) (ht : t.Prime)
    (ho : orderOf (2 : ZMod t) = 4*d) : t ∣ 4^d+1 := by
  have : Fact t.Prime := ⟨ht⟩
  have hp : ((2 : ZMod t) ^ (2*d)) ^ 2 = 1 := by
    rw [← pow_mul, show 2*d*2 = 4*d by omega, ← ho, pow_orderOf_eq_one]
  rcases sq_eq_one_iff.mp hp with he | he
  · have dv := orderOf_dvd_iff_pow_eq_one.mpr he
    rw [ho] at dv
    have := Nat.le_of_dvd (by omega) dv
    omega
  · apply (ZMod.natCast_eq_zero_iff _ t).mp
    push_cast
    rw [pow_mul, show (2 : ZMod t)^2 = 4 by ring] at he
    rw [he, neg_add_cancel]

theorem common_order_product {d : ℕ} (hd : 0 < d) (T : Finset ℕ)
    (hT : ∀ t ∈ T, t.Prime ∧ orderOf (2 : ZMod t) = 4*d) :
    ∏ t ∈ T, t ∣ 4^d+1 := by
  apply Dvd.dvd.trans _ (Nat.prod_primeFactors_dvd (4^d+1))
  apply Finset.prod_dvd_prod_of_subset
  intro t ht
  obtain ⟨hp, ho⟩ := hT t ht
  exact Nat.mem_primeFactors.mpr ⟨hp, root_dvd_order_block hd hp ho, Nat.succ_ne_zero _⟩

theorem common_order_card_bound {d : ℕ} (hd : 0 < d) (T : Finset ℕ)
    (hT : ∀ t ∈ T, t.Prime ∧ 2 < t ∧ orderOf (2 : ZMod t) = 4*d) :
    (4*d+1)^T.card ≤ 4^d+1 := by
  have hprod := common_order_product hd T (fun t ht => ⟨(hT t ht).1, (hT t ht).2.2⟩)
  apply le_trans _ (Nat.le_of_dvd (Nat.succ_pos _) hprod)
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod'
  intro t hmem
  obtain ⟨ht, hlarge, ho⟩ := hT t hmem
  have : Fact t.Prime := ⟨ht⟩
  have htwo : (2 : ZMod t) ≠ 0 := by
    intro z
    have dv := (ZMod.natCast_eq_zero_iff 2 t).mp (by simpa using z)
    exact (not_le.mpr hlarge) (Nat.le_of_dvd (by decide) dv)
  have hdiv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one htwo)
  rw [ho] at hdiv
  have := Nat.le_of_dvd (by omega) hdiv
  omega

theorem large_roots_in_block {d B : ℕ} (hd : 0 < d) (T : Finset ℕ)
    (hT : ∀ t ∈ T, t.Prime ∧ orderOf (2 : ZMod t) = 4*d ∧ 4^d+1 < t^B) :
    T.card ≤ B := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  let m := T.min' hne
  have hm := hT m (T.min'_mem hne)
  have hprod := common_order_product hd T (fun t ht => ⟨(hT t ht).1, (hT t ht).2.1⟩)
  have hlow : m^T.card ≤ ∏ t ∈ T, t := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun t ht => T.min'_le t ht)
  have hlt := (hlow.trans (Nat.le_of_dvd (Nat.succ_pos _) hprod)).trans_lt hm.2.2
  by_contra! hB
  exact (not_le.mpr hlt) (Nat.pow_le_pow_right hm.1.pos hB.le)

/-- If each root is a large factor of its own order block, the bound on the
number of exponent factors controls their total count uniformly. -/
theorem large_block_factors_count {n B : ℕ} (hn : Odd n) (T : Finset ℕ)
    (hT : ∀ t ∈ T, t.Prime ∧ 2 < t ∧ t ∣ 4^n+1 ∧
      4^(orderOf (2 : ZMod t)/4)+1 < t^B) :
    T.card ≤ 2^n.primeFactorsList.length * B := by
  classical
  let D := fun t : ℕ => orderOf (2 : ZMod t)/4
  have hm (t : ℕ) (ht : t ∈ T) : D t ∈ n.divisors ∧ orderOf (2 : ZMod t) = 4*D t := by
    obtain ⟨hp, h2, hseed, _⟩ := hT t ht
    obtain ⟨d, hd, ho⟩ := order_four_times_divisor hp h2 hseed
    have hdt : D t = d := by simp [D, ho]
    exact ⟨Nat.mem_divisors.mpr ⟨hdt ▸ hd, hn.pos.ne'⟩, hdt ▸ ho⟩
  have count := Finset.card_eq_sum_card_fiberwise (s := T) (t := n.divisors) (f := D)
    (fun t ht => (hm t ht).1)
  rw [count]
  calc
    _ ≤ ∑ _d ∈ n.divisors, B := by
      apply Finset.sum_le_sum
      intro d hd
      apply large_roots_in_block (Nat.pos_of_mem_divisors hd)
      intro t ht
      obtain ⟨ht, he⟩ := Finset.mem_filter.mp ht
      obtain ⟨hp, _, _, hbig⟩ := hT t ht
      exact ⟨hp, by rw [← he]; exact (hm t ht).2, by rwa [← he]⟩
    _ ≤ _ := by simpa using Nat.mul_le_mul_right B (divisors_card_le_two_pow n)

end OMA.OrderFibers

namespace OMA.UniformLayers
open scoped BigOperators

/-- Count every prime factor of the exponent with its multiplicity. -/
theorem omega_bound {a c : ℕ} {S : Finset ℕ} (ha : a%4=2) (hc : Odd c)
    (pr : ∀ p ∈ S, p.Prime ∧ ¬p∣2^a*c) (bal : ((∏ t ∈ (2^a*c).primeFactors, (1+t^(2^a*c).factorization t)) *
      (∏ t ∈ S, (1+t)) = 2*(2^a*c)*(∏ t ∈ S,t))) :
    (a/2).primeFactorsList.length ≤ ArithmeticFunction.cardFactors (3*c) + 2 := by
  have hn : Odd (a/2) := Nat.odd_iff.mpr (by omega)
  have seed : 4^(a/2)+1 = 2^a+1 := by
    conv_rhs => rw [show a = 2*(a/2) by omega, pow_mul]
    rfl
  obtain ⟨L, hlen, hprod, hgap⟩ := OMA.LayerChain.exists_factor_list Erdos1052.AurifeuilleTower.factor_step hn
  rw [seed] at hprod
  have h := OMA.LayerBudget.list_budget hc (by omega) pr bal L hprod hgap
  omega

/-- The number of possible order indices is bounded in the fixed core. -/
theorem divisor_count {a c : ℕ} {S : Finset ℕ} (ha : a%4=2) (hc : Odd c)
    (pr : ∀ p ∈ S, p.Prime ∧ ¬p∣2^a*c) (bal : ((∏ t ∈ (2^a*c).primeFactors, (1+t^(2^a*c).factorization t)) *
      (∏ t ∈ S, (1+t)) = 2*(2^a*c)*(∏ t ∈ S,t))) :
    (a/2).divisors.card ≤ 2^(ArithmeticFunction.cardFactors (3*c) + 2) :=
  (OMA.OrderFibers.divisors_card_le_two_pow _).trans
    (Nat.pow_le_pow_right (by decide) (omega_bound ha hc pr bal))

/-- A fixed upper limit H on the relative order index, or a fixed lower
threshold on the size of a root within its order block, gives a uniform
count even when the odd order index is composite. -/
theorem direct_two_ranges {a c H B : ℕ} {S Q : Finset ℕ} (ha : a%4=2) (hc : Odd c)
    (pr : ∀ p ∈ S, p.Prime ∧ ¬p∣2^a*c) (bal : ((∏ t ∈ (2^a*c).primeFactors, (1+t^(2^a*c).factorization t)) *
      (∏ t ∈ S, (1+t)) = 2*(2^a*c)*(∏ t ∈ S,t)))
    (hQ : ∀ q ∈ Q, let p := 2*q-1
      p.Prime ∧ 2<p ∧ p∣2^a+1 ∧
      ((p-1)/orderOf (2 : ZMod p) ≤ H ∨ 4^(orderOf (2 : ZMod p)/4)+1 < p^B)) :
    Q.card ≤ 2^(ArithmeticFunction.cardFactors (3*c)+2)*(H+B) := by
  classical
  let f := fun q : ℕ => 2*q-1
  let T := Q.image f
  let L := T.filter (fun p => (p-1)/orderOf (2 : ZMod p) ≤ H)
  let G := T.filter (fun p => 4^(orderOf (2 : ZMod p)/4)+1 < p^B)
  have seed : 2^a+1 = 4^(a/2)+1 := by
    conv_lhs => rw [show a=2*(a/2) by omega, pow_mul]
    rfl
  have hn : Odd (a/2) := Nat.odd_iff.mpr (by omega)
  have specs (p : ℕ) (h : p∈T) : p.Prime ∧ 2<p ∧ p∣4^(a/2)+1 ∧
      ((p-1)/orderOf (2 : ZMod p) ≤ H ∨ 4^(orderOf (2 : ZMod p)/4)+1 < p^B) := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
    simpa [f,←seed] using hQ q hq
  have low := OMA.OrderFibers.bounded_index_count hn L (H := H) (by
    intro p hp
    obtain ⟨hm, hi⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1,h2,h3,_⟩ := specs p hm
    exact ⟨h1,h2,h3,hi⟩)
  have high := OMA.OrderFibers.large_block_factors_count hn G (B := B) (by
    intro p hp
    obtain ⟨hm, hi⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1,h2,h3,_⟩ := specs p hm
    exact ⟨h1,h2,h3,hi⟩)
  have sub : T ⊆ L ∪ G := by
    intro p hp
    rcases (specs p hp).2.2.2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,h⟩)
  have inj : Function.Injective f := by intro p q h; dsimp [f] at h; omega
  have cap := Nat.pow_le_pow_right (n := 2) (by decide) (omega_bound ha hc pr bal)
  calc
    Q.card = T.card := (Finset.card_image_of_injective _ inj).symm
    _ ≤ L.card+G.card := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
    _ ≤ _ := (Nat.add_le_add low high).trans (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_right _ cap)

end OMA.UniformLayers


namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R1_H2_R1

open scoped Classical BigOperators
open OMA.UniformLayers (omega_bound divisor_count)
open OMA.OrderFibers (bounded_index_count large_block_factors_count order_four_times_divisor)

private theorem weighted_seed {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime) (hbal : ((∏ t ∈ (2^a*c).primeFactors, (1+t^(2^a*c).factorization t)) *
      (∏ t ∈ S, (1+t)) = 2*(2^a*c)*(∏ t ∈ S,t))) :
    (2^a+1).primeFactorsList.countP (fun p => decide (p%24=13)) ≤
      c.primeFactorsList.length + (S.filter (fun p => p%24=13 ∧ p∣2^a+1)).card := by
  classical
  let B := 2^a+1
  let P := fun p : ℕ => p%24=13 ∧ p∣B
  let V := ∏ t ∈ S, t
  have hV : V ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun t ht => (hp t ht).ne_zero)
  have hodd : Odd B := by
    apply Nat.odd_iff.mpr
    have heven : 2 ∣ 2^a := dvd_pow_self 2 ha.ne'
    dsimp [B]; omega
  have hB : B ∣ c * V := by
    have hs := hbal
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.sigma_power_two_times ha hc] at hs
    have h : B ∣ 2 ^ (a+1) * (c*V) := by
      rw [show 2 ^ (a+1) * (c*V) = 2*(2^a*c)*V by rw [pow_succ]; ring, ← hs]
      exact dvd_mul_of_dvd_left (dvd_mul_right B _) _
    exact ((Nat.coprime_two_right.mpr hodd).pow_right _).dvd_of_dvd_mul_left h
  have sub := (Nat.primeFactorsList_sublist_of_dvd hB (mul_ne_zero hc.pos.ne' hV)).filter
    (p := fun w => decide (P w))
  have perm := (Nat.perm_primeFactorsList_mul hc.pos.ne' hV).filter (p := fun w => decide (P w))
  have permV := Nat.primeFactorsList_unique (S.prod_toList) (fun q h => hp q (Finset.mem_toList.mp h))
  have hlenV : (V.primeFactorsList.filter P).length = (S.filter P).card := by
    rw [← (permV.filter (p := fun w => decide (P w))).length_eq]
    rw [← List.toFinset_card_of_nodup (S.nodup_toList.filter _), ← List.filter_toFinset]
    simp
  have len : (B.primeFactorsList.filter P).length ≤
      (c.primeFactorsList.filter P).length + (S.filter P).card := by
    simpa only [List.filter_append, List.length_append, hlenV] using sub.length_le.trans_eq perm.length_eq
  have eqf : B.primeFactorsList.filter (fun p => decide (p%24=13)) = B.primeFactorsList.filter P := by
    apply List.filter_congr
    intro x hx
    have hd := (Nat.mem_primeFactorsList hodd.pos.ne').mp hx
    simp [P,hd.2]
  rw [List.countP_eq_length_filter]
  change (B.primeFactorsList.filter _).length ≤ _
  rw [eqf]
  exact len.trans (Nat.add_le_add_right (List.length_filter_le ..) _)

private theorem combine {a c K J : ℕ} {S : Finset ℕ} (hc : Odd c) (adm : (5 ≤ a ∧ 4 ≤ S.card ∧
  S ⊆ Finset.Icc 3 (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) ∧
  (∀ p ∈ S, p.Prime ∧ ¬p∣2^a*c) ∧ ((∏ t ∈ (2^a*c).primeFactors, (1+t^(2^a*c).factorization t)) *
      (∏ t ∈ S, (1+t)) = 2*(2^a*c)*(∏ t ∈ S,t)) ∧ a%4=2 ∧
  a.factorization 3 ≤ c.primeFactorsList.length+4 ∧
  (3∣c ∨ ¬3∣(∏p∈c.primeFactors,(1+p^c.factorization p)) ∨
    (Even a ∧ ∃p∈c.primeFactors,p%12=5 ∧ p∣2^a+1 ∧ a.factorization 2 < (p-1).factorization 2))))
    (hm : ∀ d ∈ (a/2).divisors, ((S.filter (fun p => (p%24=13 ∧ p∣2^a+1 ∧ orderOf (2 : ZMod p) = 4*d ∧
  c+1 < (p-1) / orderOf (2 : ZMod p) ∧ p^(c+1) ≤ 4^d+1) ∧ ((p+1)/2).Prime))).card ≤ K)
    (hn : ∀ d ∈ (a/2).divisors, ((S.filter (fun p => (p%24=13 ∧ p∣2^a+1 ∧ orderOf (2 : ZMod p) = 4*d ∧
  c+1 < (p-1) / orderOf (2 : ZMod p) ∧ p^(c+1) ≤ 4^d+1) ∧ ¬((p+1)/2).Prime))).card ≤ J) :
    (S.filter (fun p => p%24=13 ∧ p∣2^a+1)).card ≤
      2^(ArithmeticFunction.cardFactors (3*c)+2) * (2*(c+1) + K + J) := by
  classical
  obtain ⟨ha, _, _, hp, hbal, h4, _, _⟩ := adm
  let m := a/2
  let R := S.filter (fun p => p%24=13 ∧ p∣2^a+1)
  let idx := fun p : ℕ => (p-1)/orderOf (2 : ZMod p)
  let dOf := fun p : ℕ => orderOf (2 : ZMod p)/4
  let L := R.filter (fun p => idx p ≤ c+1)
  let G := R.filter (fun p => 4^(dOf p)+1 < p^(c+1))
  let M := fun d => (S.filter (fun p => (p%24=13 ∧ p∣2^a+1 ∧ orderOf (2 : ZMod p) = 4*d ∧
  c+1 < (p-1) / orderOf (2 : ZMod p) ∧ p^(c+1) ≤ 4^d+1) ∧ ((p+1)/2).Prime)) ∪
    (S.filter (fun p => (p%24=13 ∧ p∣2^a+1 ∧ orderOf (2 : ZMod p) = 4*d ∧
  c+1 < (p-1) / orderOf (2 : ZMod p) ∧ p^(c+1) ≤ 4^d+1) ∧ ¬((p+1)/2).Prime))
  let C := 2^(ArithmeticFunction.cardFactors (3*c)+2)
  have modm : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have seed : 2^a+1 = 4^m+1 := by
    conv_lhs => rw [show a=2*m by dsimp [m]; omega, pow_mul]
    rfl
  have specs (p : ℕ) (h : p∈R) : p.Prime ∧ 2<p ∧ p∣4^m+1 := by
    obtain ⟨hs, hmod, hd⟩ := Finset.mem_filter.mp h
    exact ⟨(hp p hs).1, by omega, seed ▸ hd⟩
  have cap : 2^m.primeFactorsList.length ≤ C :=
    Nat.pow_le_pow_right (by decide) (omega_bound h4 hc hp hbal)
  have low : L.card ≤ C*(c+1) := by
    apply (bounded_index_count modm L _).trans (Nat.mul_le_mul_right _ cap)
    intro p h
    obtain ⟨hr, hi⟩ := Finset.mem_filter.mp h
    obtain ⟨pp, p2, pd⟩ := specs p hr
    exact ⟨pp, p2, pd, hi⟩
  have big : G.card ≤ C*(c+1) := by
    apply (large_block_factors_count modm G _).trans (Nat.mul_le_mul_right _ cap)
    intro p h
    obtain ⟨hr, hi⟩ := Finset.mem_filter.mp h
    obtain ⟨pp, p2, pd⟩ := specs p hr
    exact ⟨pp, p2, pd, hi⟩
  have cover : R ⊆ (L∪G) ∪ m.divisors.biUnion M := by
    intro p h
    by_cases hi : idx p ≤ c+1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,hi⟩))
    by_cases hb : 4^(dOf p)+1 < p^(c+1)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,hb⟩))
    obtain ⟨pp,p2,pd⟩ := specs p h
    obtain ⟨d,hd,ho⟩ := order_four_times_divisor pp p2 pd
    have de : dOf p=d := by dsimp [dOf]; omega
    rw [de] at hb
    obtain ⟨hS,hp24,hdv⟩ := Finset.mem_filter.mp h
    have hmemb : (p%24=13 ∧ p∣2^a+1 ∧ orderOf (2 : ZMod p) = 4*d ∧
  c+1 < (p-1) / orderOf (2 : ZMod p) ∧ p^(c+1) ≤ 4^d+1) := ⟨hp24,hdv,ho,by dsimp [idx] at hi; omega,by omega⟩
    apply Finset.mem_union_right _
    apply Finset.mem_biUnion.mpr
    refine ⟨d,Nat.mem_divisors.mpr ⟨hd, modm.pos.ne'⟩,?_⟩
    by_cases hs : ((p+1)/2).Prime
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS,hmemb,hs⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS,hmemb,hs⟩)
  have mid : (m.divisors.biUnion M).card ≤ C*(K+J) := by
    calc
      _ ≤ ∑ d ∈ m.divisors, (M d).card := Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ m.divisors, (K+J) := Finset.sum_le_sum fun d hd =>
        (Finset.card_union_le ..).trans (Nat.add_le_add (hm d hd) (hn d hd))
      _ ≤ C*(K+J) := by
        simpa using Nat.mul_le_mul_right (K+J) (divisor_count h4 hc hp hbal)
  calc
    R.card ≤ _ := Finset.card_le_card cover
    _ ≤ (L∪G).card + (m.divisors.biUnion M).card := Finset.card_union_le ..
    _ ≤ (L.card + G.card) + (m.divisors.biUnion M).card :=
      Nat.add_le_add_right (Finset.card_union_le ..) _
    _ ≤ (C*(c+1)+C*(c+1))+C*(K+J) := Nat.add_le_add (Nat.add_le_add low big) mid
    _ = _ := by ring

/-- The direct case p=2q−1, with q prime, in a single order. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      (5 ≤ a ∧ 4 ≤ S.card ∧
  S ⊆ Finset.Icc 3 (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) ∧
  (∀ p ∈ S, p.Prime ∧ ¬p∣2^a*c) ∧ ((∏ t ∈ (2^a*c).primeFactors, (1+t^(2^a*c).factorization t)) *
      (∏ t ∈ S, (1+t)) = 2*(2^a*c)*(∏ t ∈ S,t)) ∧ a%4=2 ∧
  a.factorization 3 ≤ c.primeFactorsList.length+4 ∧
  (3∣c ∨ ¬3∣(∏p∈c.primeFactors,(1+p^c.factorization p)) ∨
    (Even a ∧ ∃p∈c.primeFactors,p%12=5 ∧ p∣2^a+1 ∧ a.factorization 2 < (p-1).factorization 2))) →
      ∀ d ∈ (a/2).divisors,
        (S.filter (fun p => (p%24=13 ∧ p∣2^a+1 ∧ orderOf (2 : ZMod p) = 4*d ∧
  c+1 < (p-1) / orderOf (2 : ZMod p) ∧ p^(c+1) ≤ 4^d+1) ∧ ((p+1)/2).Prime)).card ≤ K

/-- The composite half-shift case in a single order. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      (5 ≤ a ∧ 4 ≤ S.card ∧
  S ⊆ Finset.Icc 3 (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) ∧
  (∀ p ∈ S, p.Prime ∧ ¬p∣2^a*c) ∧ ((∏ t ∈ (2^a*c).primeFactors, (1+t^(2^a*c).factorization t)) *
      (∏ t ∈ S, (1+t)) = 2*(2^a*c)*(∏ t ∈ S,t)) ∧ a%4=2 ∧
  a.factorization 3 ≤ c.primeFactorsList.length+4 ∧
  (3∣c ∨ ¬3∣(∏p∈c.primeFactors,(1+p^c.factorization p)) ∨
    (Even a ∧ ∃p∈c.primeFactors,p%12=5 ∧ p∣2^a+1 ∧ a.factorization 2 < (p-1).factorization 2))) →
      ∀ d ∈ (a/2).divisors,
        (S.filter (fun p => (p%24=13 ∧ p∣2^a+1 ∧ orderOf (2 : ZMod p) = 4*d ∧
  c+1 < (p-1) / orderOf (2 : ZMod p) ∧ p^(c+1) ≤ 4^d+1) ∧ ¬((p+1)/2).Prime)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R1.H2 := by
  intro h₁ h₂ c hc powerful _T
  obtain ⟨K,hK⟩ := h₁ c hc powerful
  obtain ⟨J,hJ⟩ := h₂ c hc powerful
  refine ⟨c.primeFactorsList.length + 2^(ArithmeticFunction.cardFactors (3*c)+2) *
    (2*(c+1)+K+J), ?_⟩
  intro a S b u ha hsize hI hp hb h4 h3 halt _
  have adm : (5 ≤ a ∧ 4 ≤ S.card ∧
  S ⊆ Finset.Icc 3 (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) ∧
  (∀ p ∈ S, p.Prime ∧ ¬p∣2^a*c) ∧ ((∏ t ∈ (2^a*c).primeFactors, (1+t^(2^a*c).factorization t)) *
      (∏ t ∈ S, (1+t)) = 2*(2^a*c)*(∏ t ∈ S,t)) ∧ a%4=2 ∧
  a.factorization 3 ≤ c.primeFactorsList.length+4 ∧
  (3∣c ∨ ¬3∣(∏p∈c.primeFactors,(1+p^c.factorization p)) ∨
    (Even a ∧ ∃p∈c.primeFactors,p%12=5 ∧ p∣2^a+1 ∧ a.factorization 2 < (p-1).factorization 2))) := ⟨ha,hsize,hI,hp,hb,h4,h3,halt⟩
  exact (SquarefreeBlocks.excess_bounds h4).1.trans ((weighted_seed (by omega) hc
    (fun p h => (hp p h).1) hb).trans (Nat.add_le_add_left (combine hc adm (hK a S adm) (hJ a S adm)) _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R1_H2_R1
