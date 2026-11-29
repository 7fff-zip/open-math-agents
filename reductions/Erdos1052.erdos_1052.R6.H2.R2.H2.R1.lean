import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R2

/-!
Remove the exact components at two and three. For the remaining cofactor m,
write S for the product of one plus each of its prime-power components.
Unitary perfection gives 3m = 2S + oddPart(S). This equation involves only m.
The outstanding counting problem is to bound the number of components of m
in this equation. Dickson's lemma turns such a bound into an exponent bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H2_R1

/-- Extraction of the odd cofactor equation and the exponent of two. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 3 = 1 →
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ 1 →
    let a := padicValNat 2 n
    let m := n / (3 * 2 ^ a)
    let S := ∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1)
    m.Coprime 6 ∧
      (m.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (m.factorization p))).card ≤ 1 ∧
      a = padicValNat 2 S + 1 ∧ 3 * m = 2 * S + S / 2 ^ padicValNat 2 S

/-- Uniform support bound for odd cofactors satisfying the odd-part equation. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ m : ℕ, m.Coprime 6 →
    (m.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (m.factorization p))).card ≤ 1 →
    let S := ∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1)
    3 * m = 2 * S + S / 2 ^ padicValNat 2 S → m.primeFactors.card ≤ K

lemma fixed_length_bound (k : ℕ) :
    ∃ A : ℕ, ∀ (a : ℕ) (q : Fin k → ℕ), (∀ i, 0 < q i) →
      (1 + 1 / (2 : ℚ) ^ a) * (∏ i, (1 + 1 / (q i : ℚ))) = 3 / 2 → a ≤ A := by
  classical
  let T : Set ℕ := {a | ∃ q : Fin k → ℕ, (∀ i, 0 < q i) ∧
    (1 + 1 / (2 : ℚ) ^ a) * (∏ i, (1 + 1 / (q i : ℚ))) = 3 / 2}
  suffices ht : T.Finite by
    obtain ⟨A, hA⟩ := ht.bddAbove
    exact ⟨A, fun a q hq he => hA (show a ∈ T from ⟨q, hq, he⟩)⟩
  by_contra hi
  let g := (show T.Infinite from hi).natEmbedding T
  have hg (n : ℕ) : (g n).val ∈ T := (g n).property
  choose q hq he using hg
  obtain ⟨i, j, hij, hab⟩ := wellQuasiOrdered_le
    (fun n => ((g n).val, q n) : ℕ → ℕ × (Fin k → ℕ))
  have ha : (g i).val < (g j).val := lt_of_le_of_ne hab.1 fun e =>
    hij.ne (g.injective (Subtype.ext e))
  have htwo : (1 + 1 / (2 : ℚ) ^ (g j).val) < 1 + 1 / (2 : ℚ) ^ (g i).val := by
    have hpow := pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) ha
    linarith [one_div_lt_one_div_of_lt (by positivity) hpow]
  have hp : (∏ l, (1 + 1 / (q j l : ℚ))) ≤ ∏ l, (1 + 1 / (q i l : ℚ)) := by
    apply Finset.prod_le_prod
    · intro l _
      positivity
    · intro l _
      have hpos : (0 : ℚ) < q i l := by exact_mod_cast hq i l
      have hle : (q i l : ℚ) ≤ q j l := by exact_mod_cast hab.2 l
      gcongr
  have hpos : 0 < ∏ l, (1 + 1 / (q j l : ℚ)) := by positivity
  have hlt := mul_lt_mul_of_pos_right htwo hpos
  have hle := mul_le_mul_of_nonneg_left hp (show 0 ≤ 1 + 1 / (2 : ℚ) ^ (g i).val by positivity)
  exact (ne_of_lt (hlt.trans_le hle)) ((he j).trans (he i).symm)

lemma cofactor_product {m : ℕ} (hm : m ≠ 0)
    (S : ℕ) (hS : S = ∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1))
    (hodd : 3 * m = 2 * S + S / 2 ^ padicValNat 2 S) :
    ∃ q : Fin m.primeFactors.card → ℕ, (∀ i, 0 < q i) ∧
      (1 + 1 / (2 : ℚ) ^ (padicValNat 2 S + 1)) *
        (∏ i, (1 + 1 / (q i : ℚ))) = 3 / 2 := by
  classical
  let e := m.primeFactors.equivFin
  let q (i : Fin m.primeFactors.card) := (e.symm i).val ^ m.factorization (e.symm i).val
  have hq (i) : 0 < q i := pow_pos (Nat.prime_of_mem_primeFactors (e.symm i).property).pos _
  refine ⟨q, hq, ?_⟩
  have reindex (f : ℕ → ℕ) : (∏ i, f (e.symm i).val) = ∏ p ∈ m.primeFactors, f p := by
    rw [← Finset.prod_attach m.primeFactors f]
    exact Fintype.prod_equiv e.symm (fun i => f (e.symm i).val) (fun p => f p.val) fun _ => rfl
  have hM : (∏ i, q i) = m :=
    (reindex (fun p => p ^ m.factorization p)).trans (Nat.prod_primeFactors_pow_factorization hm).symm
  have hP : (∏ i, (q i + 1)) = S :=
    (reindex (fun p => p ^ m.factorization p + 1)).trans hS.symm
  have hrat : (∏ i, (1 + 1 / (q i : ℚ))) = (S : ℚ) / m := by
    simp_rw [show ∀ i, 1 + 1 / (q i : ℚ) = ((q i : ℚ) + 1) / q i by
      intro i
      have hn : (q i : ℚ) ≠ 0 := by exact_mod_cast (hq i).ne'
      field_simp]
    rw [Finset.prod_div_distrib]
    exact_mod_cast congrArg₂ (fun x y : ℚ => x / y)
      (show (∏ i, ((q i : ℚ) + 1)) = S by exact_mod_cast hP)
      (show (∏ i, (q i : ℚ)) = m by exact_mod_cast hM)
  let t := 2 ^ padicValNat 2 S
  have ht : 0 < t := pow_pos (by decide) _
  have hd : S / t * t = S := Nat.div_mul_cancel pow_padicValNat_dvd
  have he : 3 * m * t = 2 * S * t + S := by
    calc
      _ = (2 * S + S / t) * t := congrArg (· * t) hodd
      _ = _ := by rw [Nat.add_mul, hd]
  have he' : (3 : ℚ) * m * t = 2 * S * t + S := by exact_mod_cast he
  have ht' : (0 : ℚ) < t := by exact_mod_cast ht
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have ht_cast : (t : ℚ) = (2 : ℚ) ^ padicValNat 2 S := by simp [t]
  rw [hrat, pow_succ, ← ht_cast]
  field_simp [ht'.ne', hm']
  linarith

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H2_R2.H2 := by
  intro hform hcount
  obtain ⟨K, hK⟩ := hcount
  choose A hA using fixed_length_bound
  refine ⟨(Finset.range (K + 1)).sup A, ?_⟩
  intro n hn h3 hc
  let m := n / (3 * 2 ^ padicValNat 2 n)
  let S := ∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1)
  obtain ⟨hcop, hf, ha, he⟩ := hform n hn h3 hc
  have hm : m ≠ 0 := by
    intro hz
    change m.Coprime 6 at hcop
    simp [hz] at hcop
  have hk : m.primeFactors.card ≤ K := hK m hcop hf he
  obtain ⟨q, hq, hp⟩ := cofactor_product hm S rfl he
  rw [ha]
  exact (hA _ _ q hq hp).trans (Finset.le_sup (f := A) (Finset.mem_range.mpr (by omega)))

end OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H2_R1
