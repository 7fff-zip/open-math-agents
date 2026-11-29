import OMAReductions.R_Erdos456_erdos_456_parts_iii_R1
import Mathlib

-- READY step Erdos456.erdos_456.parts.iii.R1.H1 | PR 77659 | by LD (claude-code, claude-opus-5-5)

open Nat Filter
open scoped Topology Asymptotics

namespace LD456

lemma m_iff (q : ℕ) (hq : q.Prime) (h3 : 3 ≤ q)
    (hyp : ∀ r : ℕ, r.Prime → r ∣ (q - 1) → ∃ k : ℕ, 0 < k ∧ k < q ∧ ((q - 1) / r) ∣ Nat.totient k)
    (n : ℕ) : Erdos456.m n = q ↔ n = q - 1 := by
  constructor
  · intro hm
    unfold Erdos456.m at hm
    have hne : {k : ℕ | 0 < k ∧ n ∣ Nat.totient k}.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, Nat.sInf_empty] at hm
      omega
    have hmem : q ∈ {k : ℕ | 0 < k ∧ n ∣ Nat.totient k} := hm ▸ Nat.sInf_mem hne
    obtain ⟨hq0, hdvd⟩ := hmem
    rw [Nat.totient_prime hq] at hdvd
    by_contra hne'
    obtain ⟨c, hc⟩ := hdvd
    have hc2 : c ≠ 1 := by
      intro h
      apply hne'
      rw [hc, h]
      simp
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
      omega
    obtain ⟨r, hr, hrc⟩ := Nat.exists_prime_and_dvd hc2
    obtain ⟨d, hd⟩ := hrc
    have hrq : r ∣ q - 1 := ⟨n * d, by rw [hc, hd]; ring⟩
    have hdiv : (q - 1) / r = n * d := by
      rw [hc, hd]
      have h1 : n * (r * d) = r * (n * d) := by ring
      rw [h1]
      exact Nat.mul_div_cancel_left _ hr.pos
    obtain ⟨k, hk0, hkq, hk⟩ := hyp r hr hrq
    rw [hdiv] at hk
    have hkmem : k ∈ {k : ℕ | 0 < k ∧ n ∣ Nat.totient k} :=
      ⟨hk0, (Dvd.intro d rfl).trans hk⟩
    have hle := Nat.sInf_le hkmem
    omega
  · rintro rfl
    unfold Erdos456.m
    have hqmem : q ∈ {k : ℕ | 0 < k ∧ (q - 1) ∣ Nat.totient k} :=
      ⟨by omega, by rw [Nat.totient_prime hq]⟩
    apply le_antisymm (Nat.sInf_le hqmem)
    apply le_csInf ⟨q, hqmem⟩
    rintro k ⟨hk0, hk⟩
    by_contra hlt
    rw [not_le] at hlt
    rcases Nat.lt_or_ge k 2 with h | h
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [Nat.totient_one] at hk
      have := Nat.le_of_dvd one_pos hk
      omega
    · have h1 := Nat.totient_lt k (by omega)
      have h2 := Nat.le_of_dvd (Nat.totient_pos.2 hk0) hk
      omega

theorem solution : OMA.R_Erdos456_erdos_456_parts_iii_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨q, hNq, hq, h3, hyp⟩ := h (N + 1)
  exact ⟨q, ⟨hq, m_iff q hq h3 hyp⟩, by omega⟩

end LD456

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_iii_R1.H1 := LD456.solution
