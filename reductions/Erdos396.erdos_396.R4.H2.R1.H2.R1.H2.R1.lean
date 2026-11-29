import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1

/-! A finite-union estimate for bounded parameters and a disjoint-block argument
reduce the gap problem to a lower density estimate in the two remaining parameters. -/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1

open Finset

/-- At a fixed prime, valuation failures occupy uniformly vanishing proportions
of long intervals. Kummer's formula turns this into a base-p digit estimate. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ k : ℕ, ∃ N : ℕ, ∀ a n : ℕ, N ≤ n →
    ∃ E : Finset ℕ, k * E.card ≤ n ∧ ∀ m ∈ Set.Ioc a (a + n),
      m.centralBinom.factorization p < m.factorization p → m ∈ E

/-- The primes have upper Banach density zero. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ a n : ℕ, N ≤ n →
    ∃ E : Finset ℕ, k * E.card ≤ n ∧ ∀ p ∈ Set.Ioc a (a + n), Nat.Prime p → p ∈ E

/-- After truncating both parameters, the remaining forbidden values occupy
an arbitrarily small fraction of some arbitrarily long intervals. -/
def H3 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ T : ℕ, ∀ M : ℕ, ∃ a t : ℕ, M ≤ t ∧
    ∃ E : Finset ℕ, E.card ≤ t ∧ ∀ p q : ℕ, p.Prime → T < p → T < q →
      ∀ m ∈ Set.Ioc a (a + k * t), m = p ^ (q.centralBinom.factorization p + 1) * q →
        m ∈ E

theorem factorial_balance (p n : ℕ) :
    n.centralBinom.factorization p + n.factorial.factorization p +
      n.factorial.factorization p = (2 * n).factorial.factorization p := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at h
  change n.centralBinom * n.factorial * n.factorial = (2 * n).factorial at h
  have hn := (Nat.centralBinom_pos n).ne'
  rw [← h, Nat.factorization_mul (mul_ne_zero hn n.factorial_ne_zero) n.factorial_ne_zero,
    Nat.factorization_mul hn n.factorial_ne_zero]
  rfl

theorem scale_prime :
    OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1.H1 := by
  intro p q hp
  have h := factorial_balance p (p * q)
  rw [show 2 * (p * q) = p * (2 * q) by ring,
    Nat.factorization_factorial_mul hp, Nat.factorization_factorial_mul hp] at h
  have := factorial_balance p q
  omega

/-- A finite union of sets of uniform upper density zero has the same property. -/
private theorem finite_union_cover (A : ℕ → ℕ → Prop)
    (h : ∀ i k : ℕ, ∃ N : ℕ, ∀ a n : ℕ, N ≤ n →
      ∃ E : Finset ℕ, k * E.card ≤ n ∧ ∀ m ∈ Set.Ioc a (a + n), A i m → m ∈ E)
    (s k : ℕ) : ∃ N : ℕ, ∀ a n : ℕ, N ≤ n →
      ∃ E : Finset ℕ, k * E.card ≤ n ∧ ∀ m ∈ Set.Ioc a (a + n),
        ∀ i < s, A i m → m ∈ E := by
  induction s generalizing k with
  | zero => exact ⟨0, fun a n _ => ⟨∅, by simp, by simp⟩⟩
  | succ s ih =>
    obtain ⟨N, hN⟩ := ih (2 * k)
    obtain ⟨D, hD⟩ := h s (2 * k)
    refine ⟨max N D, fun a n hn => ?_⟩
    obtain ⟨E, hE, he⟩ := hN a n ((le_max_left _ _).trans hn)
    obtain ⟨F, hF, hf⟩ := hD a n ((le_max_right _ _).trans hn)
    refine ⟨E ∪ F, ?_, fun m hm i hi ha => ?_⟩
    · have hc := Nat.mul_le_mul_left k (card_union_le E F)
      rw [Nat.mul_add] at hc
      rw [Nat.mul_assoc] at hE hF
      omega
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact mem_union_left _ (he m hm i hi ha)
      · exact mem_union_right _ (hf m hm ha)

private theorem prime_multiple_cover (h : H2) (q k : ℕ) :
    ∃ N : ℕ, ∀ a n : ℕ, N ≤ n → ∃ E : Finset ℕ, k * E.card ≤ n ∧
      ∀ m ∈ Set.Ioc a (a + n), (∃ p : ℕ, p.Prime ∧ m = p * q) → m ∈ E := by
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun a n hn => ?_⟩
  obtain ⟨F, hF, hf⟩ := hN (a / q) n hn
  refine ⟨F.image (fun p => p * q), (Nat.mul_le_mul_left _ card_image_le).trans hF, ?_⟩
  rintro m ⟨hlo, hhi⟩ ⟨p, hp, rfl⟩
  have hq : 0 < q := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hlo
  have hlow := (Nat.div_lt_iff_lt_mul hq).mpr hlo
  have hhigh : p ≤ a / q + n := by
    by_contra! hh
    have hb := Nat.mul_le_mul_right q (show a / q + 1 + n ≤ p by omega)
    have ha : a < (a / q + 1) * q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self (a / q))
    have hnq : n ≤ n * q := Nat.le_mul_of_pos_right _ hq
    rw [Nat.add_mul] at hb
    omega
  exact mem_image.mpr ⟨p, hf p ⟨hlow, hhigh⟩ hp, rfl⟩

/-- If each of b disjoint blocks meets E, their chosen representatives are distinct. -/
private theorem empty_block (E : Finset ℕ) (a w b : ℕ) (hc : E.card < b) :
    ∃ j < b, ∀ m ∈ Set.Ioc (a + j * w) (a + (j + 1) * w), m ∉ E := by
  by_contra! h
  choose f hf using fun j : Fin b => h j j.isLt
  have inj : Function.Injective f := by
    intro i j hij
    have order (u v : Fin b) (huv : u < v) : f u < f v := by
      have hb := Nat.mul_le_mul_right w (show u.val + 1 ≤ v.val from huv)
      exact lt_of_le_of_lt ((hf u).1.2.trans (Nat.add_le_add_left hb a)) (hf v).1.1
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact False.elim ((order _ _ hlt).ne hij)
    · exact heq
    · exact False.elim ((order _ _ hgt).ne hij.symm)
  have hcard := Fintype.card_le_of_injective
    (fun j : Fin b => (⟨f j, (hf j).2⟩ : E)) (fun i j he => inj (congrArg Subtype.val he))
  simpa using (not_le.mpr hc) (by simpa using hcard)

/-- A full gap gives the large-parameter estimate with no exceptional points. -/
theorem tail_of_gaps (h : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1.H2) : H3 := by
  obtain ⟨B, hB⟩ := h
  intro k _
  refine ⟨B, fun M => ?_⟩
  obtain ⟨a, ha⟩ := hB (k * M)
  exact ⟨a, M, le_rfl, ∅, by simp, fun p q hp hBp _ m hm he =>
    False.elim (ha p q hp hBp (he ▸ hm))⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1.H2 := by
  intro hdigit hprime htail
  refine ⟨0, fun L => ?_⟩
  let w := L + 1
  let k := 4 * w
  have hk : 0 < k := by dsimp [k, w]; omega
  obtain ⟨T, hT⟩ := htail k hk
  let A := fun (p m : ℕ) => p.Prime ∧ m.centralBinom.factorization p < m.factorization p
  have single (p r : ℕ) : ∃ N : ℕ, ∀ a n : ℕ, N ≤ n →
      ∃ E : Finset ℕ, r * E.card ≤ n ∧ ∀ m ∈ Set.Ioc a (a + n), A p m → m ∈ E := by
    by_cases hp : p.Prime
    · obtain ⟨N, hN⟩ := hdigit p hp r
      refine ⟨N, fun a n hn => ?_⟩
      obtain ⟨E, hc, hE⟩ := hN a n hn
      exact ⟨E, hc, fun m hm h => hE m hm h.2⟩
    · exact ⟨0, fun _ _ _ => ⟨∅, by simp, fun _ _ h => False.elim (hp h.1)⟩⟩
  obtain ⟨N, hN⟩ := finite_union_cover A single (2 * T + 1) k
  obtain ⟨D, hD⟩ := finite_union_cover
    (fun q m => ∃ p : ℕ, p.Prime ∧ m = p * q) (prime_multiple_cover hprime) (T + 1) k
  obtain ⟨a, t, ht, G, hcG, hG⟩ := hT (max N D + 1)
  have hlen : t ≤ k * t := Nat.le_mul_of_pos_left _ hk
  have htN := le_max_left N D
  have htD := le_max_right N D
  obtain ⟨E, hcE, hE⟩ := hN a (k * t) (by omega)
  obtain ⟨F, hcF, hF⟩ := hD a (k * t) (by omega)
  have he := Nat.le_of_mul_le_mul_left hcE hk
  have hf := Nat.le_of_mul_le_mul_left hcF hk
  have hEF := card_union_le E F
  have hEFG := card_union_le (E ∪ F) G
  obtain ⟨j, hj, hempty⟩ := empty_block ((E ∪ F) ∪ G) a w (4 * t) (by omega)
  refine ⟨a + j * w, ?_⟩
  intro p q hp _ hm
  let m := p ^ (q.centralBinom.factorization p + 1) * q
  change m ∈ Set.Ioc (a + j * w) (a + j * w + L) at hm
  have hblock : m ∈ Set.Ioc (a + j * w) (a + (j + 1) * w) := by
    refine ⟨hm.1, hm.2.trans ?_⟩
    rw [Nat.add_mul, one_mul]
    dsimp [w]
    omega
  have htop := Nat.mul_le_mul_right w (show j + 1 ≤ 4 * t by omega)
  have hlen' : 4 * t * w = k * t := by dsimp [k]; ring
  have hwin : m ∈ Set.Ioc a (a + k * t) := by
    obtain ⟨hlo, hhi⟩ := hblock
    constructor <;> omega
  apply hempty m hblock
  by_cases hsmall : p ≤ 2 * T
  · apply mem_union_left
    apply mem_union_left
    apply hE m hwin p (by omega)
    refine ⟨hp, ?_⟩
    exact (OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1.obstruction_iff scale_prime
      (Nat.ne_of_gt (Nat.zero_lt_of_lt hwin.1)) hp).mpr ⟨q, rfl⟩
  by_cases hq : q ≤ T
  · apply mem_union_left
    apply mem_union_right
    apply hF m hwin q (by omega)
    exact ⟨p, hp, by simp [m, Nat.factorization_centralBinom_eq_zero_of_two_mul_lt
      (show 2 * q < p by omega)]⟩
  · exact mem_union_right _ (hG p q hp (by omega) (by omega) m hwin rfl)

end OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1
