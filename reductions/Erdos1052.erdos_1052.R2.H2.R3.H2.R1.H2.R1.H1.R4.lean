import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H1.R4 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H1
-- Credit: @Pixelstorm44

/-!
For a marked prime q follow its edge to the odd part r of q+1.
If r lies in the base set then q witnesses that r is marked.
The balance identity makes this map injective. Along a run where the residue
strictly increases, at most 126 nonzero residues modulo 127 are available.
Every internal jump of exponent divisible by seven increases the residue,
since 2^7 is 1 modulo 127. This leaves two uniform counts.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R4

open scoped Classical BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1 (child_residues)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3 (demand_inj)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1 (odd_demands_divide)

private def predOdd (q : ℕ) := ordCompl[2] (1 + q)

private def base (S : Finset ℕ) := S.filter (fun q =>
  let r := predOdd q
  r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
  r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))

private noncomputable def marked (S : Finset ℕ) := (base S).filter (fun q =>
  ∃ s ∈ S, ∃ j : ℕ, 1 + s = 2 ^ j * q ∧
    ((q % 5 = 2 ∧ j % 4 = 1) ∨ (q % 5 = 3 ∧ j % 4 = 3)))

private theorem high {q : ℕ} (h : 32 ∣ 1+q) (hk : (1+q).factorization 2 % 4 = 3) :
    7 ≤ (1+q).factorization 2 := by
  have h5 : 5 ≤ (1+q).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h
  omega

private theorem residue_pos {q : ℕ} {S : Finset ℕ} (hq : q ∈ base S)
    (hp : ∀ r ∈ S, r.Prime) (hS : ∀ r ∈ S, 3 ≤ r) : 0 < q%127 := by
  obtain ⟨hqS, hr, h32, hk, _⟩ := Finset.mem_filter.mp hq
  have hr3 := hS _ hr
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (high h32 hk)
  have he : 2^(1+q).factorization 2 * predOdd q = 1+q :=
    Nat.ordProj_mul_ordCompl_eq_self _ _
  have hl : 127 < q := by
    have := Nat.mul_le_mul hpow hr3
    norm_num at this
    omega
  by_contra! hz
  have hd : 127 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
  have := ((hp _ hqS).dvd_iff_eq (by decide : 127 ≠ 1)).mp hd
  omega

/-- The middle prime itself witnesses the successor clause one level lower. -/
private theorem extends_mark {S : Finset ℕ} {q : ℕ} (hq : q ∈ base S)
    (hr : predOdd q ∈ base S) : predOdd q ∈ marked S := by
  obtain ⟨hqS, _, _, hk, _, _, hr5⟩ := Finset.mem_filter.mp hq
  obtain ⟨_, _, _, hv, _, _, ht5⟩ := Finset.mem_filter.mp hr
  have hr23 := child_residues hv ht5
  change predOdd q % 5 = 2 ∨ predOdd q % 5 = 3 at hr23
  exact Finset.mem_filter.mpr ⟨hr, q, hqS, (1+q).factorization 2,
    (Nat.ordProj_mul_ordCompl_eq_self _ _).symm, Or.inr ⟨by omega, hk⟩⟩

private theorem rank_step {q : ℕ} (h : 7 ∣ (1+q).factorization 2)
    (hr : 0 < predOdd q % 127) : q%127 < predOdd q%127 := by
  have he : 2^(1+q).factorization 2 * predOdd q = 1+q :=
    Nat.ordProj_mul_ordCompl_eq_self _ _
  obtain ⟨t, ht⟩ := h
  have hm := congrArg (fun x : ℕ => x%127) he
  change (2^(1+q).factorization 2 * predOdd q)%127 = (1+q)%127 at hm
  rw [ht, pow_mul, Nat.mul_mod, Nat.pow_mod] at hm
  norm_num at hm
  omega

/-- Count an injective system of edges by removing exits and edges that fail
to raise the residue. Base vertices occupy the 126 nonzero residues. -/
private theorem layers (P : Finset ℕ) (f : ℕ → ℕ) (inj : (P : Set ℕ).InjOn f)
    (pos : ∀ q ∈ P, 0 < q%127) :
    P.card ≤ 126 * (P.filter (fun q => ¬(f q ∈ P ∧ q%127 < f q%127))).card := by
  classical
  let Good := fun q => f q ∈ P ∧ q%127 < f q%127
  let E := P.filter (fun q => ¬Good q)
  let V := fun i : ℕ => P.filter (fun q => 127-i ≤ q%127)
  have bound (i : ℕ) (hi : i ≤ 126) : (V i).card ≤ i * E.card := by
    induction i with
    | zero =>
      have hz : V 0 = ∅ := by ext q; simp [V]; omega
      simp [hz]
    | succ i ih =>
      let T := V (i+1)
      have ha : (T.filter Good).card ≤ (V i).card := by
        apply Finset.card_le_card_of_injOn f
        · intro q hq
          obtain ⟨ht, hf, hlt⟩ := Finset.mem_filter.mp hq
          obtain ⟨_, hr⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_filter.mpr ⟨hf, by omega⟩
        · exact inj.mono (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      have hb : (T.filter (fun q => ¬Good q)).card ≤ E.card := by
        apply Finset.card_le_card
        intro q hq
        obtain ⟨ht, hn⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, hn⟩
      have hh := Finset.card_filter_add_card_filter_not (s := T) Good
      have hh' := ih (by omega)
      change T.card ≤ (i+1)*E.card
      rw [Nat.add_mul, one_mul]
      omega
  have hall : V 126 = P := Finset.filter_true_of_mem (fun q hq => pos q hq)
  simpa only [hall] using bound 126 (by decide)

/-- Bound marked rows whose odd predecessor leaves the base set. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
      let P := T.filter (fun q => ∃ s ∈ S, ∃ j : ℕ,
        1 + s = 2 ^ j * q ∧
        ((q % 5 = 2 ∧ j % 4 = 1) ∨ (q % 5 = 3 ∧ j % 4 = 3)))
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (P.filter (fun q => ordCompl[2] (1+q) ∉ T)).card ≤ K

/-- Bound internal rows that fail to raise the residue and whose jump is at least eleven and indivisible by seven. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
      let P := T.filter (fun q => ∃ s ∈ S, ∃ j : ℕ,
        1 + s = 2 ^ j * q ∧
        ((q % 5 = 2 ∧ j % 4 = 1) ∨ (q % 5 = 3 ∧ j % 4 = 3)))
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (P.filter (fun q => ordCompl[2] (1+q) ∈ T ∧
        11 ≤ (1+q).factorization 2 ∧ ¬7 ∣ (1+q).factorization 2 ∧
        ordCompl[2] (1+q) % 127 ≤ q%127)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1.H1 := by
  classical
  intro h₁ h₂ c hc hpow
  obtain ⟨A, hA⟩ := h₁ c hc hpow
  obtain ⟨B, hB⟩ := h₂ c hc hpow
  refine ⟨126*(A+B), ?_⟩
  intro a S b u T ha hfour hsub hpr hbal
  let P := marked S
  let X := P.filter (fun q => predOdd q ∉ base S)
  let Y := P.filter (fun q => predOdd q ∈ base S ∧
    11 ≤ (1+q).factorization 2 ∧ ¬7 ∣ (1+q).factorization 2 ∧ predOdd q%127 ≤ q%127)
  have hx : X.card ≤ A := hA a S ha hfour hsub hpr hbal
  have hy : Y.card ≤ B := hB a S ha hfour hsub hpr hbal
  have hb (q) (hq : q ∈ P) : q ∈ base S := (Finset.mem_filter.mp hq).1
  have hs (q) (hq : q ∈ P) : q ∈ S := (Finset.mem_filter.mp (hb q hq)).1
  have hp : ∀ q ∈ S, q.Prime := fun q hq => (hpr q hq).1
  have hpos (q) (hq : q ∈ base S) : 0 < q%127 :=
    residue_pos hq hp (fun r hr => (Finset.mem_Icc.mp (hsub hr)).1)
  have inj : (P : Set ℕ).InjOn predOdd := by
    intro q hq z hz he
    apply demand_inj hc.pos.ne' hp (fun r hr hd => (hpr r hr).2 (dvd_mul_of_dvd_right hd _))
      (fun r (_ : r ∈ S) => (Nat.ordCompl_pos 2 (by omega : 1+r ≠ 0)).ne')
      (odd_demands_divide hbal) (hs _ hq) (hs _ hz) _ he
    exact (Finset.mem_filter.mp (hb _ hq)).2.1
  have cov : P.filter (fun q => ¬(predOdd q ∈ P ∧ q%127 < predOdd q%127)) ⊆ X ∪ Y := by
    intro q hq
    obtain ⟨hqP, hn⟩ := Finset.mem_filter.mp hq
    by_cases hr : predOdd q ∈ base S
    · have hmark := extends_mark (hb q hqP) hr
      have hle : predOdd q%127 ≤ q%127 := by
        exact le_of_not_gt (fun hlt => hn ⟨hmark,hlt⟩)
      have hnd : ¬7 ∣ (1+q).factorization 2 :=
        fun hd => (not_lt_of_ge hle) (rank_step hd (hpos _ hr))
      obtain ⟨_, _, h32, hk, _⟩ := Finset.mem_filter.mp (hb q hqP)
      have hlo := high h32 hk
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqP,hr,by omega,hnd,hle⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqP,hr⟩)
  have hsize := layers P predOdd inj (fun q hq => hpos q (hb q hq))
  change P.card ≤ _
  exact hsize.trans (Nat.mul_le_mul_left _ ((Finset.card_le_card cov).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hx hy))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R4
