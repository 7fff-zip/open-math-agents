import OMAStatements.S_mo_301039

namespace OMA.R_mo_301039_R1

-- Local nonresiduosity: a separate witness is allowed for each prime divisor q.
-- This does not require one sum to pass all the prime-divisor tests.
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q : ℕ, q.Prime → q ∣ p - 1 →
    ∃ k m : ℕ, Nat.centralBinom k + Nat.centralBinom m < p ∧
      ((Nat.centralBinom k + Nat.centralBinom m : ℕ) : ZMod p) ^ ((p - 1) / q) ≠ 1

-- Order amalgamation: the orders of admissible sums are directed under divisibility.
-- This alone permits a common maximal order that is a proper divisor of p - 1.
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ a b c d : ℕ,
    Nat.centralBinom a + Nat.centralBinom b < p →
    Nat.centralBinom c + Nat.centralBinom d < p →
    ∃ k m : ℕ, Nat.centralBinom k + Nat.centralBinom m < p ∧
      orderOf ((Nat.centralBinom a + Nat.centralBinom b : ℕ) : ZMod p) ∣
        orderOf ((Nat.centralBinom k + Nat.centralBinom m : ℕ) : ZMod p) ∧
      orderOf ((Nat.centralBinom c + Nat.centralBinom d : ℕ) : ZMod p) ∣
        orderOf ((Nat.centralBinom k + Nat.centralBinom m : ℕ) : ZMod p)

lemma admissible_ne_zero {p k m : ℕ}
    (h : Nat.centralBinom k + Nat.centralBinom m < p) :
    ((Nat.centralBinom k + Nat.centralBinom m : ℕ) : ZMod p) ≠ 0 := by
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hpos : 0 < Nat.centralBinom k + Nat.centralBinom m := by
    exact Nat.add_pos_left (Nat.centralBinom_pos k) _
  exact (not_le_of_gt h) (Nat.le_of_dvd hpos hd)

theorem main : H1 → H2 → type_of% @OMA.S_mo_301039.main := by
  classical
  intro h1 h2 p hp hp2
  have : Fact p.Prime := ⟨hp⟩
  have hpgt : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  let s : Finset ℕ := (Finset.range p).filter
    (fun g => ∃ k m : ℕ, g = Nat.centralBinom k + Nat.centralBinom m)
  have hs : s.Nonempty := by
    refine ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpgt, ?_⟩⟩
    exact ⟨0, 0, by simp⟩
  obtain ⟨g, hg, hmax⟩ := s.exists_max_image (fun g => orderOf (g : ZMod p)) hs
  obtain ⟨hgp, a, b, hab⟩ := Finset.mem_filter.mp hg
  have habp : Nat.centralBinom a + Nat.centralBinom b < p := by
    rw [← hab]
    exact Finset.mem_range.mp hgp
  have all_dvd : ∀ c d : ℕ, Nat.centralBinom c + Nat.centralBinom d < p →
      orderOf ((Nat.centralBinom c + Nat.centralBinom d : ℕ) : ZMod p) ∣
        orderOf (g : ZMod p) := by
    intro c d hcdp
    obtain ⟨k, m, hkmp, hga, hcd⟩ := h2 p hp hp2 a b c d habp hcdp
    have hmem : Nat.centralBinom k + Nat.centralBinom m ∈ s :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkmp, k, m, rfl⟩
    have htmax := hmax _ hmem
    rw [← hab] at hga
    have htpos : 0 < orderOf
        ((Nat.centralBinom k + Nat.centralBinom m : ℕ) : ZMod p) := by
      exact orderOf_pos_iff.mpr (isOfFinOrder_iff_isUnit.mpr
        (isUnit_iff_ne_zero.mpr (admissible_ne_zero hkmp)))
    have heq := Nat.le_antisymm htmax (Nat.le_of_dvd htpos hga)
    rw [heq] at hcd
    exact hcd
  refine ⟨a, b, habp, ?_⟩
  rw [← hab]
  -- The final algebraic step is Mathlib, GroupTheory/OrderOfElement.lean:
  -- orderOf_eq_of_pow_and_pow_div_prime, together with Fermat's little theorem.
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
  · exact ZMod.pow_card_sub_one_eq_one (by
      rw [hab]
      exact admissible_ne_zero habp)
  · intro q hq hqp hgpow
    obtain ⟨k, m, hkm, hnot⟩ := h1 p hp hp2 q hq hqp
    apply hnot
    apply orderOf_dvd_iff_pow_eq_one.mp
    exact (all_dvd k m hkm).trans (orderOf_dvd_of_pow_eq_one hgpow)

end OMA.R_mo_301039_R1
