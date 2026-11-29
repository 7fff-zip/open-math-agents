import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H2.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H2.R2.H1
-- Credit: @Nutcasey

/-!
# Separate presence and absence of five

When five divides `n`, the odd-exponent supplier condition forces its
exponent to be even. Some other odd component must supply five because
it cannot come from the binary shift or its own shift. When five is
absent, the residue classes of all prime-power shifts force exponent
constraints, including `4 | v₁₇(n)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H1_R1

set_option maxRecDepth 10000 in
private theorem five_shift_iff {p e : ℕ} (hp : p%5 ≠ 0) :
    5 ∣ 1+p^e ↔ (p%5=4 ∧ e%2=1) ∨ ((p%5=2 ∨ p%5=3) ∧ e%4=2) := by
  have periods : ∀ x : Fin 5, x.val ≠ 0 → x.val^4%5=1 := by decide +kernel
  have residues : ∀ x : Fin 5, ∀ j : Fin 4,
      (1+x.val^j.val)%5=0 ↔
      (x.val=4 ∧ j.val%2=1) ∨ ((x.val=2 ∨ x.val=3) ∧ j.val=2) := by decide +kernel
  have base : p ≡ p%5 [MOD 5] := (Nat.mod_modEq p 5).symm
  have period : p^4 ≡ 1 [MOD 5] := by
    apply (base.pow 4).trans
    exact periods ⟨p%5, Nat.mod_lt p (by decide)⟩ hp
  have exponent : p^e ≡ p^(e%4) [MOD 5] := by
    conv_lhs => rw [← Nat.mod_add_div e 4, pow_add, pow_mul]
    simpa only [one_pow,mul_one] using
      (Nat.ModEq.refl (p^(e%4))).mul (period.pow (e/4))
  have shift := (exponent.trans (base.pow (e%4))).add_left 1
  change (1+p^e)%5 = (1+(p%5)^(e%4))%5 at shift
  have table := residues ⟨p%5,Nat.mod_lt p (by decide)⟩ ⟨e%4,Nat.mod_lt e (by decide)⟩
  change (1+(p%5)^(e%4))%5=0 ↔
    (p%5=4 ∧ (e%4)%2=1) ∨ ((p%5=2 ∨ p%5=3) ∧ e%4=2) at table
  rw [show (e%4)%2=e%2 by omega] at table
  exact (Nat.dvd_iff_mod_eq_zero.trans (by rw [shift])).trans table

private theorem five_not_own_shift (e : ℕ) : ¬ 5 ∣ 1+5^e := by
  intro hd
  by_cases he : e=0
  · simp [he] at hd
  · exact (by decide : ¬ 5 ∣ 1)
      ((Nat.dvd_add_iff_left (dvd_pow_self 5 he)).mpr hd)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 8 = 4 → 17 ∈ S →
    Even (n.factorization 17) →
    ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    n.primeFactors.card % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 9 = 2 ∧ q ≠ 5 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n)) →
    (∀ c, c.Prime → (c % 9 = 5 ∨ c % 9 = 8) → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) →
    (25 ∣ padicValNat 2 n → 401 ∈ S) →
    (41 ∣ padicValNat 2 n → 13121 ∈ S) →
    (59 ∣ padicValNat 2 n → 1889 ∈ S) →
    (61 ∣ padicValNat 2 n → 977 ∈ S) →
    (71 ∣ padicValNat 2 n → 2273 ∈ S) →
    5 ∈ S → Even (n.factorization 5) →
    (∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 5 ∧ 5 ∣ 1 + p^n.factorization p) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 8 = 4 → 17 ∈ S →
    Even (n.factorization 17) →
    ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    n.primeFactors.card % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 9 = 2 ∧ q ≠ 5 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n)) →
    (∀ c, c.Prime → (c % 9 = 5 ∨ c % 9 = 8) → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) →
    (25 ∣ padicValNat 2 n → 401 ∈ S) →
    (41 ∣ padicValNat 2 n → 13121 ∈ S) →
    (59 ∣ padicValNat 2 n → 1889 ∈ S) →
    (61 ∣ padicValNat 2 n → 977 ∈ S) →
    (71 ∣ padicValNat 2 n → 2273 ∈ S) →
    ¬ 5 ∣ n → 4 ∣ n.factorization 17 →
    (∀ p ∈ n.primeFactors,
      (p % 5 = 4 → Even (n.factorization p)) ∧
      ((p % 5 = 2 ∨ p % 5 = 3) → n.factorization p % 4 ≠ 2)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2.H1 := by
  intro ⟨A, bound_present⟩ ⟨B,bound_absent⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hS hcard hlarge h3 ha h17 h17even binary5 even_count unique seed h25 h41 h59 h61 h71
  have balance := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
  have prime5 : Nat.Prime 5 := by decide
  by_cases present : 5 ∣ n
  · have p5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime5,present,hn.2.ne'⟩
    have even5 : Even (n.factorization 5) := by
      obtain ⟨q,_,_,qne,_,only,_⟩ := unique
      rcases Nat.even_or_odd (n.factorization 5) with h | h
      · exact h
      · exact False.elim (qne (only 5 p5 (by decide) (Nat.odd_iff.mp h)).symm)
    have pos := prime5.factorization_pos_of_dvd hn.2.ne' present
    have repeated5 : 5 ∈ S := (hS 5).mpr ⟨prime5,by decide,
      (prime5.pow_dvd_iff_le_factorization hn.2.ne').mpr (by
        obtain ⟨u,hu⟩ := even5
        omega)⟩
    have hd : 5 ∣ ∏ p ∈ n.primeFactors, (1 + p^n.factorization p) := by
      rw [balance]
      exact dvd_mul_of_dvd_right present 2
    obtain ⟨p,hp,sup⟩ := (Prime.dvd_finsetProd_iff prime5.prime (fun p : ℕ => 1+p^n.factorization p)).mp hd
    have p2 : p ≠ 2 := by
      rintro rfl
      apply binary5
      simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm] using sup
    have p5ne : p ≠ 5 := by
      rintro rfl
      exact five_not_own_shift _ sup
    exact (bound_present n hn S hS hcard hlarge h3 ha h17 h17even binary5 even_count unique seed
      h25 h41 h59 h61 h71 repeated5 even5 ⟨p,hp,p2,p5ne,sup⟩).trans (le_max_left A B)
  · have restrictions : ∀ p ∈ n.primeFactors,
        (p%5=4 → Even (n.factorization p)) ∧
        ((p%5=2 ∨ p%5=3) → n.factorization p%4≠2) := by
      intro p hp
      have pn : p%5≠0 := by
        intro rem
        exact present ((Nat.dvd_of_mod_eq_zero rem).trans (Nat.dvd_of_mem_primeFactors hp))
      have noShift : ¬ 5 ∣ 1+p^n.factorization p := by
        intro h
        have d := h.trans (Finset.dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q) hp)
        rw [balance] at d
        exact present ((prime5.dvd_mul.mp d).resolve_left (by decide))
      constructor
      · intro rem
        apply Nat.even_iff.mpr
        by_contra! h
        exact noShift ((five_shift_iff pn).mpr (Or.inl ⟨rem,by omega⟩))
      · intro rem h
        exact noShift ((five_shift_iff pn).mpr (Or.inr ⟨rem,h⟩))
    have mem17 := Nat.mem_primeFactors.mpr ⟨by decide,
      (dvd_pow_self 17 (by decide : 2≠0)).trans (((hS 17).mp h17).2.2),hn.2.ne'⟩
    have mod17 := (restrictions 17 mem17).2 (by decide)
    have h4 : 4 ∣ n.factorization 17 := by
      obtain ⟨u,hu⟩ := h17even
      omega
    exact (bound_absent n hn S hS hcard hlarge h3 ha h17 h17even binary5 even_count unique seed
      h25 h41 h59 h61 h71 present h4 restrictions).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H1_R1
