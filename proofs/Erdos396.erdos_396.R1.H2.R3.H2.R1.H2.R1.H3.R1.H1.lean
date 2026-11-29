import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R1

/-!
# Shorter proof of `Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H3.R1.H1`
-/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R1.H1 := by
  intro p v m i hp hv hi hm
  dsimp only
  have hp1 : 1 < p := hp.one_lt
  have hp0 : 0 < p := hp.pos
  have hpv : 0 < p ^ v := pow_pos hp0 v
  have hipv : i < p ^ v := lt_of_lt_of_le hi (by simpa using Nat.pow_le_pow_right hp0 hv)
  let n := p ^ v * m + i
  have hn_pos : 0 < n := by have := Nat.mul_pos hpv hm; omega
  have hn_div : n / p ^ v = m := by
    rw [show n = i + p ^ v * m by dsimp [n]; ring, Nat.add_mul_div_left _ _ hpv, Nat.div_eq_of_lt hipv, zero_add]
  let L := Nat.log p m
  have hlog : Nat.log p n = v + L := by
    have hlo : p ^ (v + L) ≤ n := by
      rw [pow_add]; exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self p hm.ne')).trans (Nat.le_add_right _ _)
    have hhi : n < p ^ (v + L + 1) := by
      have hm1 : m + 1 ≤ p ^ (L + 1) := Nat.lt_pow_succ_log_self hp1 m
      calc n < p ^ v * m + p ^ v := Nat.add_lt_add_left hipv _
        _ = p ^ v * (m + 1) := by ring
        _ ≤ p ^ v * p ^ (L + 1) := Nat.mul_le_mul_left _ hm1
        _ = p ^ (v + L + 1) := by rw [← pow_add]; ring_nf
    have := Nat.le_log_of_pow_le hp1 hlo
    have := Nat.log_lt_of_lt_pow hn_pos.ne' hhi
    omega
  change ((Ico 1 (L + 2)).filter fun j => p ≤ 2 * (m / p ^ (j - 1) % p)).card +
      (if p ≤ 2 * i then 1 else 0) =
    ((Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * (n / p ^ (j - 1) % p)).card
  rw [hlog]
  let P : ℕ → Prop := fun j => p ≤ 2 * (n / p ^ (j - 1) % p)
  let Q : ℕ → Prop := fun j => p ≤ 2 * (m / p ^ (j - 1) % p)
  have hsplit : Ico 1 (v + L + 2) = Ico 1 (v + 1) ∪ Ico (v + 1) (v + L + 2) := by
    ext j; simp only [mem_union, mem_Ico]; omega
  have hdisj : Disjoint (Ico 1 (v + 1)) (Ico (v + 1) (v + L + 2)) :=
    disjoint_left.mpr fun j hj1 hj2 => by simp only [mem_Ico] at hj1 hj2; omega
  have hlow : ((Ico 1 (v + 1)).filter P).card = if p ≤ 2 * i then 1 else 0 := by
    have hs : (Ico 1 (v + 1)).filter P = if p ≤ 2 * i then {1} else ∅ := by
      ext j; simp only [mem_filter, mem_Ico]
      by_cases hj1 : j = 1
      · subst hj1
        have hmod1 : n % p = i := by
          have : n = i + p * (p ^ (v - 1) * m) := by
            dsimp [n]
            conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_add, pow_one]
            ring
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
        by_cases hpi : p ≤ 2 * i <;> simp [P, hmod1, hpi, hv]
      · have hnot (h1 : 1 ≤ j) (h2 : j ≤ v) : ¬ P j := by
          intro hPj
          let k := j - 1
          have hipk : i < p ^ k := lt_of_lt_of_le hi (by simpa using Nat.pow_le_pow_right hp0 (show 1 ≤ k by omega))
          have hn_k : n = i + p ^ k * (p ^ (v - k) * m) := by
            dsimp [n]
            conv_lhs => rw [show v = k + (v - k) by omega, pow_add]
            ring
          have hdivk : n / p ^ k = p ^ (v - k) * m := by
            rw [hn_k, Nat.add_mul_div_left _ _ (pow_pos hp0 k), Nat.div_eq_of_lt hipk, zero_add]
          have hmodk : n / p ^ k % p = 0 := by
            rw [hdivk, show v - k = (v - k - 1) + 1 by omega, pow_add, pow_one,
              show p ^ (v - k - 1) * p * m = p * (p ^ (v - k - 1) * m) by ring, Nat.mul_mod_right]
          dsimp [P] at hPj; change p ≤ 2 * (n / p ^ k % p) at hPj; rw [hmodk] at hPj; omega
        by_cases hpi : p ≤ 2 * i <;> simp [hpi, hj1] <;> exact hnot
    rw [hs]; split_ifs <;> simp
  have hhigh : ((Ico (v + 1) (v + L + 2)).filter P).card = ((Ico 1 (L + 2)).filter Q).card := by
    let sh : ℕ ↪ ℕ := ⟨(v + ·), fun _ _ h => Nat.add_left_cancel h⟩
    rw [← card_map sh (s := (Ico 1 (L + 2)).filter Q)]; congr 1; ext j
    simp only [mem_filter, mem_Ico, mem_map, sh]
    constructor
    · rintro ⟨⟨hj1, hj2⟩, hPj⟩
      refine ⟨j - v, ⟨⟨by omega, by omega⟩, ?_⟩, by change v + (j - v) = j; omega⟩
      dsimp [P, Q] at hPj ⊢
      rwa [show j - 1 = v + (j - v - 1) by omega, pow_add, ← Nat.div_div_eq_div_mul, hn_div] at hPj
    · rintro ⟨k, ⟨⟨hk1, hk2⟩, hQk⟩, hkj⟩
      change v + k = j at hkj; subst hkj
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      dsimp [P, Q] at hQk ⊢
      rwa [show v + k - 1 = v + (k - 1) by omega, pow_add, ← Nat.div_div_eq_div_mul, hn_div]
  change ((Ico 1 (L + 2)).filter Q).card + (if p ≤ 2 * i then 1 else 0) = ((Ico 1 (v + L + 2)).filter P).card
  rw [hsplit, filter_union, card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _)),
    hlow, hhigh, Nat.add_comm]
