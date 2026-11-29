import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1

-- Reduction Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R1.H2.R1.H2.R2 of step Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R1.H2.R1.H2
-- Credit: @kaleidoKurt

/-!
# Extracting an aligned endpoint from a finite progression of descending witnesses

The finite statement H1 locates an entire self-dividing interval inside one
of the supplied windows. The common difference has no coprimality condition.
Its length bound uses one simultaneous block of digits per small prime.
H2 asks for the arithmetic progression that supplies those ordinary descending
witnesses. The existence of such a supply is open.

The endpoint formulation and Kummer sibling are due to weed1231 (#64257,
#64264). The group-of-digits argument refines kaleidoKurt's progression
criterion for Erdős 396 and 727 (db44d071fa4f36899f5d02c21cd34c8d58c11556).
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2

def H1 : Prop :=
  ∀ L M a d : ℕ,
    let Q := ∏ p ∈ Nat.primesLE (M - 1), p ^ (2 * Nat.log p (M - 1) + 1)
    (2 * M).primeCounting < M / L → 0 < d →
    (∀ i < Q, M ≤ a + d * i ∧ (a + d * i).descFactorial M ∣ (a + d * i).centralBinom) →
    ∃ i < Q, ∃ v : ℕ, a + d * i - M ≤ v ∧ v + L ≤ a + d * i ∧
      ∀ j < L, v + j + 1 ∣ (v + j + 1).centralBinom

def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k → (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    let L := k + 2
    let D := L.factorial * ∏ p ∈ (Finset.Ioc (L / 2) L).filter Nat.Prime, p
    ∃ M a d : ℕ, (2 * M).primeCounting < M / (D + L) ∧ 0 < d ∧
      ∀ i < (∏ p ∈ Nat.primesLE (M - 1), p ^ (2 * Nat.log p (M - 1) + 1)),
        M ≤ a + d * i ∧ (a + d * i).descFactorial M ∣ (a + d * i).centralBinom

/-- Choose the prescribed residue in a self-dividing run. Every carried
level at a multiple of a large prime persists up to the chosen endpoint. -/
theorem carry_endpoint_of_self_run (L B v : ℕ) (_hL : 0 < L) (hB : 0 < B)
    (hrun : ∀ j < B + L, v + j + 1 ∣ (v + j + 1).centralBinom) :
    ∃ n : ℕ, L ≤ n ∧ B ∣ n + 1 ∧
      ∀ i < L, ∀ p : ℕ, p.Prime → L < p → p ∣ n - i →
        (n - i).factorization p ≤
          ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
            fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  let a := v + L
  let n := B * (a / B) + B - 1
  have ha := Nat.mod_add_div a B
  have hr := Nat.mod_lt a hB
  have hn₁ : a ≤ n := by dsimp only [n]; omega
  have hn₂ : n < a + B := by dsimp only [n]; omega
  have hnB : B ∣ n + 1 := by
    refine ⟨a / B + 1, ?_⟩
    dsimp only [n]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hnL : L ≤ n := (Nat.le_add_left L v).trans hn₁
  refine ⟨n, hnL, hnB, ?_⟩
  intro i hi p hp hLp hpx
  let x := n - i
  have hxn : x ≤ n := Nat.sub_le _ _
  have he : x + i = n := Nat.sub_add_cancel (by omega)
  have hlow : v < x := by dsimp only [a] at hn₁; omega
  have hhigh : x < v + (B + L) + 1 := by dsimp only [a] at hn₂; omega
  have hx : x ∣ x.centralBinom := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show v + 1 ≤ x by omega)
    have hxj : x = v + j + 1 := by omega
    rw [hxj]
    exact hrun j (by omega)
  have hbase := (Nat.factorization_le_iff_dvd (by omega : x ≠ 0)
    (Nat.centralBinom_ne_zero x)).mpr hx p
  have hlog : Nat.log p (x + x) < Nat.log p (2 * n) + 1 := by
    exact (Nat.log_mono_right (by omega : x + x ≤ 2 * n)).trans_lt (Nat.lt_succ_self _)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog] at hbase
  refine hbase.trans (Finset.card_le_card ?_)
  intro j hj
  obtain ⟨hj, hjcarry⟩ := Finset.mem_filter.mp hj
  refine Finset.mem_filter.mpr ⟨hj, ?_⟩
  have hjpos := (Finset.mem_Ico.mp hj).1
  have hpq : p ∣ p ^ j := dvd_pow_self p (by omega : j ≠ 0)
  have hrem : x % p ^ j < p ^ j := Nat.mod_lt _ (pow_pos hp.pos _)
  have hpr : p ∣ x % p ^ j := (Nat.dvd_mod_iff hpq).mpr hpx
  have hgap : p ≤ p ^ j - x % p ^ j :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hrem) (Nat.dvd_sub hpq hpr)
  have hiq : i < p ^ j := by omega
  have hnowrap : x % p ^ j + i % p ^ j < p ^ j := by
    rw [Nat.mod_eq_of_lt hiq]
    omega
  have hshift : n % p ^ j = x % p ^ j + i := by
    rw [← he, Nat.add_mod_of_add_mod_lt hnowrap, Nat.mod_eq_of_lt hiq]
  rw [hshift]
  omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1.H2 := by
  intro extract supply k hk seed
  let L := k + 2
  let D := L.factorial * ∏ p ∈ (Finset.Ioc (L / 2) L).filter Nat.Prime, p
  obtain ⟨M, a, d, hπ, hd, hw⟩ := supply k hk seed
  obtain ⟨i, hi, v, hlo, hhi, run⟩ := extract (D + L) M a d hπ hd hw
  have hD : 0 < D := Nat.mul_pos (Nat.factorial_pos _) (Finset.prod_pos fun p hp =>
    (Finset.mem_filter.mp hp).2.pos)
  exact carry_endpoint_of_self_run L D v (by dsimp [L]; omega) hD run

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2
