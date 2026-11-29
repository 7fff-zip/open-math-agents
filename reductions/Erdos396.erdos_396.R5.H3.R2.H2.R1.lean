import OMAReductions.R_Erdos396_erdos_396_R5_H3_R2

/-! Transfer the small-prime exceptional set to each shift of the window,
leaving only the primes above a fixed power of its scale. -/

-- Credit: @bennybuoy

namespace OMA.R_Erdos396_erdos_396_R5_H3_R2_H2_R1

open Finset

/-- Small prime divisors causing a failure have arbitrarily small upper density
as the exponent cutoff tends to zero. This is the qualitative, first-power
consequence of Proposition 1 of Ford and Konyagin, Divisibility of the central
binomial coefficient, with their parameters ℓ = 1 and δ = 1/r. -/
def H1 : Prop :=
  ∀ A : ℕ, ∃ r ≥ 1, ∃ X₀ : ℕ, ∀ X ≥ X₀,
    A * ((Icc 1 X).filter fun m =>
      ∃ p ∈ m.primeFactors, p ^ r ≤ X ∧ ¬ p ∣ m.centralBinom).card ≤ X

/-- Count windows testing only prime factors above the moving cutoff X^(1/r).
For each fixed r there are fewer than r such factors per term when X > 1.
The density surplus must be uniform in r. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B D : ℕ, 2 ≤ B ∧ k < B ∧ 0 < D ∧
    ∀ r ≥ 1, ∀ N : ℕ, ∃ T ≥ N, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B) + T / D < G.card ∧
      ∀ t ∈ G, ∀ i ∈ range (k + 1),
        let M := B.factorial ^ ((k + 1) ^ 2)
        let m := M * (t + 1) - 1 - i
        ∀ p ∈ m.primeFactors, M * T < p ^ r → p ∣ m.centralBinom

/-- Removing a trailing zero base-p digit from m removes no carry in m + m. -/
private lemma cofactor_carry {m p : ℕ} (hp : p.Prime) (hd : p ∣ m)
    (hc : p ∣ m.centralBinom) :
    let q := m / p
    ∃ j ∈ Icc 1 (Nat.log p (2 * q)), p ^ j ≤ 2 * (q % p ^ j) := by
  let q := m / p
  have hm : p * q = m := Nat.mul_div_cancel' hd
  have h := hp.factorization_pos_of_dvd (Nat.centralBinom_pos m).ne' hc
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp
    (Nat.lt_succ_self (Nat.log p (m + m)))] at h
  obtain ⟨j, hj⟩ := card_pos.mp h
  obtain ⟨hj, hcarry⟩ := mem_filter.mp hj
  have hjpos := (mem_Ico.mp hj).1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [← hm, pow_succ', Nat.mul_mod_mul_left, ← Nat.mul_add] at hcarry
  have hq : p ^ j ≤ 2 * (q % p ^ j) := by
    rw [two_mul]
    exact Nat.le_of_mul_le_mul_left hcarry hp.pos
  have hj' : 1 ≤ j := by
    by_contra! hn
    have : j = 0 := by omega
    simp [this, Nat.mod_one] at hq
  have hlog := Nat.le_log_of_pow_le hp.one_lt
    (hq.trans (Nat.mul_le_mul_left 2 (Nat.mod_le q (p ^ j))))
  exact ⟨j, mem_Icc.mpr ⟨hj', hlog⟩, hq⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R5_H3_R2.H2 := by
  classical
  intro hsmall hlarge k
  obtain ⟨B, D, hB, hk, hD, windows⟩ := hlarge k
  let M := B.factorial ^ ((k + 1) ^ 2)
  have hM : k + 1 < M := (OMA.R_Erdos396_erdos_396_R5.small_primes k B hB).1
  have hMpos : 0 < M := by omega
  obtain ⟨r, hr, X₀, bound⟩ := hsmall (M * ((2 * D) * (k + 1)))
  refine ⟨B, B, 2 * D, hB, hk, le_rfl, by omega, ?_⟩
  intro N
  obtain ⟨T, hT, G, hGT, hsize, hgood⟩ := windows r hr (max N X₀)
  have hXT : X₀ ≤ M * T :=
    (le_max_right N X₀).trans (hT.trans (Nat.le_mul_of_pos_left T hMpos))
  let E := (Icc 1 (M * T)).filter fun m =>
    ∃ p ∈ m.primeFactors, p ^ r ≤ M * T ∧ ¬ p ∣ m.centralBinom
  have hE := bound (M * T) hXT
  change M * ((2 * D) * (k + 1)) * E.card ≤ M * T at hE
  rw [Nat.mul_assoc] at hE
  have hbudget := Nat.le_of_mul_le_mul_left hE hMpos
  let term := fun t i => M * (t + 1) - 1 - i
  let hit := fun i => G.filter fun t => term t i ∈ E
  let bad := (range (k + 1)).biUnion hit
  have hit_card (i : ℕ) (hi : i ∈ range (k + 1)) : (hit i).card ≤ E.card := by
    apply card_le_card_of_injOn (fun t => term t i)
    · exact fun _ ht => (mem_filter.mp ht).2
    · intro t ht u hu heq
      have hi' := mem_range.mp hi
      have ht' : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
      have hu' : M ≤ M * (u + 1) := Nat.le_mul_of_pos_right M (by omega)
      change M * (t + 1) - 1 - i = M * (u + 1) - 1 - i at heq
      have he : M * (t + 1) = M * (u + 1) := by omega
      have := Nat.eq_of_mul_eq_mul_left hMpos he
      omega
  have hbad : bad.card ≤ (k + 1) * E.card :=
    card_biUnion_le.trans ((sum_le_sum hit_card).trans_eq (by simp))
  have hcost : bad.card ≤ T / (2 * D) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2 * D)).mpr
    calc
      _ = (2 * D) * bad.card := Nat.mul_comm _ _
      _ ≤ (2 * D) * ((k + 1) * E.card) := Nat.mul_le_mul_left _ hbad
      _ ≤ T := by simpa only [Nat.mul_assoc] using hbudget
  refine ⟨T, (le_max_left N X₀).trans hT, ?_⟩
  refine lt_of_lt_of_le ?_ (card_le_card (s := G \ bad) ?_)
  · have hdiff := le_card_sdiff bad G
    have hhalf : 2 * (T / (2 * D)) ≤ T / D := by
      apply (Nat.le_div_iff_mul_le hD).mpr
      calc
        _ = T / (2 * D) * (2 * D) := by ring
        _ ≤ T := Nat.div_mul_le_self _ _
    omega
  · intro t ht
    obtain ⟨htG, htbad⟩ := mem_sdiff.mp ht
    refine mem_filter.mpr ⟨hGT htG, ?_⟩
    dsimp only
    intro i hi p hp _
    let m := term t i
    change p ∈ m.primeFactors at hp
    obtain ⟨hp', hd, hm⟩ := Nat.mem_primeFactors.mp hp
    apply cofactor_carry hp' hd
    by_cases hcut : M * T < p ^ r
    · exact hgood t htG i hi p hp hcut
    · by_contra hfail
      apply htbad
      refine mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨htG, ?_⟩⟩
      apply mem_filter.mpr
      have htT := mem_range.mp (hGT htG)
      have hup := Nat.mul_le_mul_left M (show t + 1 ≤ T by omega)
      exact ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm,
        (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hup)⟩,
        p, hp, Nat.le_of_not_gt hcut, hfail⟩

end OMA.R_Erdos396_erdos_396_R5_H3_R2_H2_R1
