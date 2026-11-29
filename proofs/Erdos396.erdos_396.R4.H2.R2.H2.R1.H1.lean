import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R1

/-!
# Shorter proof of `Erdos396.erdos_396.R4.H2.R2.H2.R1.H1`
-/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1.H1 := by
  intro k B Y T hB M
  classical
  have hM : k + 2 ≤ M := by
    calc k + 2 ≤ B := hB
      _ ≤ B.factorial := Nat.self_le_factorial B
      _ ≤ B.factorial ^ (k + 1) := Nat.le_self_pow (by omega) _
  set P := (Ioc B Y).filter Nat.Prime
  let F (p i : ℕ) := (range T).filter fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i
  have hsub : ((range T).filter fun t =>
      ∃ p ∈ P, ∃ i ≤ k, p ^ 2 ∣ (M * (t + 1) - 1) - i) ⊆
      P.biUnion fun p => (range (k + 1)).biUnion (F p) := by
    intro t ht
    obtain ⟨htT, p, hp, i, hi, hd⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨p, hp, mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_filter.mpr ⟨htT, hd⟩⟩⟩
  have hinner : ∀ p ∈ P, ((range (k + 1)).biUnion (F p)).card ≤ (k + 1) * (T / p ^ 2 + 1) := by
    intro p hp
    obtain ⟨hpI, hpp⟩ := mem_filter.mp hp
    have hpB : B < p := (mem_Ioc.mp hpI).1
    have hcop : Nat.Coprime (p ^ 2) M := Nat.Coprime.pow_left 2 <| hpp.coprime_iff_not_dvd.mpr fun h => by
      have := hpp.dvd_factorial.mp (hpp.dvd_of_dvd_pow h); omega
    calc ((range (k + 1)).biUnion (F p)).card
        ≤ ∑ i ∈ range (k + 1), (F p i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range (k + 1), (T / p ^ 2 + 1) := sum_le_sum fun i hi => by
          have hik : i ≤ k := by have := mem_range.mp hi; omega
          have hq : 0 < p ^ 2 := pow_pos hpp.pos 2
          rw [← card_range (T / p ^ 2 + 1)]
          refine card_le_card_of_injOn (· / p ^ 2) (fun t ht =>
            mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp ht).1).le))) ?_
          have aux : ∀ t ∈ F p i, ∀ t' ∈ F p i, t / p ^ 2 = t' / p ^ 2 → t' ≤ t → t = t' := by
            intro t ht t' ht' heq hle
            have hd := Nat.dvd_sub (mem_filter.mp ht).2 (mem_filter.mp ht').2
            have he : ((M * (t + 1) - 1) - i) - ((M * (t' + 1) - 1) - i) = M * (t - t') := by
              have e1 : M * (t + 1) = M * (t' + 1) + M * (t - t') := by rw [← Nat.mul_add]; congr 1; omega
              have e2 : M ≤ M * (t' + 1) := Nat.le_mul_of_pos_right M (by omega)
              omega
            rw [he] at hd
            have hq_dvd := hcop.dvd_of_dvd_mul_left hd
            have e1 := Nat.div_add_mod t (p ^ 2); have e2 := Nat.div_add_mod t' (p ^ 2)
            have m1 := Nat.mod_lt t hq
            have hlt : t - t' < p ^ 2 := by rw [heq] at e1; have := Nat.zero_le (t' % p ^ 2); omega
            have h4 := Nat.eq_zero_of_dvd_of_lt hq_dvd hlt
            omega
          intro t ht t' ht' heq
          rcases Nat.le_total t' t with h | h
          · exact aux t ht t' ht' heq h
          · exact (aux t' ht' t ht heq.symm h).symm
      _ = (k + 1) * (T / p ^ 2 + 1) := by rw [sum_const, card_range, smul_eq_mul]
  calc _ ≤ (P.biUnion fun p => (range (k + 1)).biUnion (F p)).card := card_le_card hsub
    _ ≤ ∑ p ∈ P, ((range (k + 1)).biUnion (F p)).card := card_biUnion_le
    _ ≤ ∑ p ∈ P, (k + 1) * (T / p ^ 2 + 1) := sum_le_sum hinner
    _ = (k + 1) * ∑ p ∈ P, (T / p ^ 2 + 1) := by rw [mul_sum]
