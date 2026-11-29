import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1

-- Reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R1.H1.R1 of step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R1.H1
-- Credit: @usjpin

/-!
# Large-prime Kummer test: one-digit and multi-digit cofactors

Write `t = p * v` with `p` the greatest prime factor of `t`. Kummer's test `p ∣ C(2v, v)`
splits into two regimes.

* One base-`p` digit (`t < p^2`, so `v < p`): the test holds exactly when `p ≤ 2v`, that is
  `p^2 ≤ 2t` (`one_digit_site`, and conversely `carry_needs_room`). So the step needs windows
  of eighteen consecutive integers whose greatest prime factors above 17 obey `p^2 ≤ 2t`.
  `H1` asks for their positive upper density. It has no cutoff in `k`, and it follows from
  the target (`H1_of_target`: take `k = 4` and discard `m < √N + 9`).
* At least two digits (`p^2 ≤ t`): the test depends on the lower base-`p` digits of `v`.
  `H2` asks that a fixed fraction of the `H1` windows pass it at every such site above the
  moving cutoff `N < p^k`.

The cutoff only removes tests, so one constant `C * D` serves every `k`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1

open Finset

/-- Eighteen-term windows whose greatest prime factors p > 17 all satisfy p^2 ≤ 2t
have positive upper density. -/
def H1 : Prop := by
  classical
  exact ∃ C : ℕ, ∀ L : ℕ, ∃ N ≥ L,
    N < C * ((range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ 2*t)).card

/-- A fixed fraction of those windows passes Kummer's test at every site whose greatest
prime factor p > 17 satisfies p^2 ≤ t and lies above the cutoff N < p^k. -/
def H2 : Prop := by
  classical
  exact ∃ D : ℕ, ∀ k : ℕ, 1 ≤ k → ∃ J : ℕ, ∀ N ≥ J,
    let S := (range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ 2*t)
    S.card ≤ D * (S.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ t → p ∣ (t/p).centralBinom)).card

/-- A one-digit cofactor v < p with p ≤ 2v carries when doubled. -/
theorem one_digit {p v : ℕ} (hp : p.Prime) (hv : v < p) (h : p ≤ 2*v) :
    p ∣ v.centralBinom := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  exact hp.dvd_choose_add hv hv (by omega)

/-- Kummer's test at a site with a single-digit cofactor holds when p^2 ≤ 2t. -/
theorem one_digit_site {t p : ℕ} (hp : p.Prime) (hd : p ∣ t)
    (h2 : p^2 ≤ 2*t) (h1 : t < p^2) : p ∣ (t/p).centralBinom := by
  obtain ⟨v, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left v hp.pos]
  have hp0 := hp.pos
  rw [pow_two] at h1 h2
  apply one_digit hp
  · exact (Nat.mul_lt_mul_left hp0).mp h1
  · have : p*p ≤ p*(2*v) := by linarith
    exact (Nat.mul_le_mul_left_iff hp0).mp this

/-- Conversely, p ∣ C(2v, v) forces p ≤ 2v, since C(2v, v) divides (2v)!. -/
theorem carry_needs_room {p v : ℕ} (hp : p.Prime) (h : p ∣ v.centralBinom) :
    p ≤ 2*v := by
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have hf := Nat.choose_mul_factorial_mul_factorial (show v ≤ 2*v by omega)
  have hd : (2*v).choose v ∣ (2*v).factorial :=
    ⟨v.factorial * (2*v - v).factorial, by rw [← hf, Nat.mul_assoc]⟩
  exact hp.dvd_factorial.mp (dvd_trans h hd)

/-- H1 is a consequence of the target: at k = 4 a site with p^2 > 2t fails Kummer's
test above the cutoff, and below it 2t < p^2 ≤ √N, so only m < √N + 9 are lost. -/
theorem H1_of_target : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1.H1 → H1 := by
  classical
  rintro ⟨C, hC⟩
  refine ⟨2*C, fun L => ?_⟩
  obtain ⟨N, hN, hg⟩ := hC 4 (by norm_num) (max L ((4*C+20)^2))
  refine ⟨N, le_trans (le_max_left _ _) hN, ?_⟩
  let G := (range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p → N < p^4 →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p ∣ (t/p).centralBinom)
  let S := (range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ 2*t)
  change N < C * G.card at hg
  change N < (2*C) * S.card
  have sub : G ⊆ S ∪ range (Nat.sqrt N + 9) := by
    intro m hm
    obtain ⟨hmr, hm9, hK⟩ := mem_filter.mp hm
    by_cases hsmall : m < Nat.sqrt N + 9
    · exact mem_union_right _ (mem_range.mpr hsmall)
    apply mem_union_left
    refine mem_filter.mpr ⟨hmr, hm9, ?_⟩
    intro t ht p hp hpt h17 hmax
    by_contra! hbig
    have hit := mem_Icc.mp ht
    by_cases hcut : N < p^4
    · have hroom := carry_needs_room hp (hK t ht p hp hpt h17 hcut hmax)
      obtain ⟨v, rfl⟩ := hpt
      rw [Nat.mul_div_cancel_left v hp.pos] at hroom
      have : p*p ≤ p*(2*v) := Nat.mul_le_mul_left p hroom
      rw [pow_two] at hbig
      linarith
    · rw [not_lt] at hcut
      have h1 : (2*t)^2 < (p^2)^2 := Nat.pow_lt_pow_left hbig (by norm_num)
      have h2 : (p^2)^2 = p^4 := by ring
      have h3 : t*t ≤ N := by nlinarith
      have h4 : t ≤ Nat.sqrt N := Nat.le_sqrt.mpr h3
      omega
  have hcard := (card_le_card sub).trans (card_union_le S _)
  rw [card_range] at hcard
  have hsq : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
  have hNbig : (4*C+20)^2 ≤ N := le_trans (le_max_right _ _) hN
  have hs : 4*C+20 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by nlinarith)
  have key : 2*(C*(Nat.sqrt N + 9)) ≤ N := by nlinarith
  have hmul := Nat.mul_le_mul_left C hcard
  rw [Nat.mul_add] at hmul
  have : N < C * S.card + C * (Nat.sqrt N + 9) := lt_of_lt_of_le hg hmul
  have e : 2 * C * S.card = 2 * (C * S.card) := by ring
  rw [e]
  omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1.H1 := by
  classical
  rintro ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨C*D, ?_⟩
  intro k hk L
  obtain ⟨J, hJ⟩ := hD k hk
  obtain ⟨N, hN, hg⟩ := hC (max L J)
  have hNL : L ≤ N := le_trans (le_max_left L J) hN
  have hNJ : J ≤ N := le_trans (le_max_right L J) hN
  refine ⟨N, hNL, ?_⟩
  let S := (range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ 2*t)
  let K := S.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ t → p ∣ (t/p).centralBinom)
  let G := (range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p ∣ (t/p).centralBinom)
  change N < C * S.card at hg
  have hw := hJ N hNJ
  change S.card ≤ D * K.card at hw
  change N < (C*D) * G.card
  have sub : K ⊆ G := by
    intro m hm
    obtain ⟨hmS, hK⟩ := mem_filter.mp hm
    obtain ⟨hmr, hm9, hsm⟩ := mem_filter.mp hmS
    refine mem_filter.mpr ⟨hmr, hm9, ?_⟩
    intro t ht p hp hpt h17 hcut hmax
    by_cases hsq : p^2 ≤ t
    · exact hK t ht p hp hpt h17 hcut hmax hsq
    · exact one_digit_site hp hpt (hsm t ht p hp hpt h17 hmax) (by omega)
  have hKG := card_le_card sub
  calc N < C * S.card := hg
    _ ≤ C * (D * K.card) := Nat.mul_le_mul_left C hw
    _ ≤ C * (D * G.card) := Nat.mul_le_mul_left C (Nat.mul_le_mul_left D hKG)
    _ = (C*D) * G.card := by ring

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1
