import OMAStatements.S_oeis_a333482
-- Credit: @LordMike. Shortened from the proof by @colorcatalyst.
import Mathlib

namespace OeisA333482Proof

open PowerSeries
open scoped BigOperators

/-! ### Part 1: Elementary `p`-adic divisibility on `ℚ` -/

/-- `pDiv p k q` means `q = p^k * a / b` for some `a : ℤ`, `b : ℕ` with `b ≠ 0` and `¬ (p ∣ b)`. -/
private def o (p k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), b ≠ 0 ∧ ¬ (p ∣ b) ∧ q = (p : ℚ) ^ k * (a : ℚ) / (b : ℚ)

private lemma ξ (p k : ℕ) (hp : p.Prime) : o p k 0 := by
  refine ⟨0, 1, one_ne_zero, ?_, by simp⟩
  exact mt Nat.dvd_one.mp hp.ne_one

private lemma α (p : ℕ) (hp : p.Prime) (z : ℤ) : o p 0 (z : ℚ) := by
  refine ⟨z, 1, one_ne_zero, ?_, by simp⟩
  exact mt Nat.dvd_one.mp hp.ne_one

private lemma aa (p k : ℕ) (hp : p.Prime) (z : ℤ) (h : (p : ℤ) ^ k ∣ z) :
    o p k (z : ℚ) := by
  rcases h with ⟨a, rfl⟩
  refine ⟨a, 1, one_ne_zero, mt Nat.dvd_one.mp hp.ne_one, ?_⟩
  push_cast
  simp

private lemma G {p k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {q : ℚ} (hq : o p k₂ q) :
    o p k₁ q := by
  rcases hq with ⟨a, b, hb0, hpb, rfl⟩
  refine ⟨a * (p : ℤ) ^ (k₂ - k₁), b, hb0, hpb, ?_⟩
  push_cast
  have R : (p : ℚ) ^ k₂ = (p : ℚ) ^ k₁ * (p : ℚ) ^ (k₂ - k₁) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [R]
  ring

private lemma ç {p k : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h₁ : o p k q₁) (h₂ : o p k q₂) : o p k (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, bh, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, br, rfl⟩
  refine ⟨a₁ * (b₂ : ℤ) + a₂ * (b₁ : ℤ), b₁ * b₂, mul_ne_zero hb₁ hb₂,
    fun h => (hp.dvd_mul.mp h).elim bh br, ?_⟩
  have h1 : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁
  have h2 : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂
  push_cast
  field_simp

private lemma aW {p k : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h₁ : o p k q₁) (h₂ : o p k q₂) : o p k (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  refine ç hp h₁ ?_
  rcases h₂ with ⟨a, b, hb, hpb, rfl⟩
  refine ⟨-a, b, hb, hpb, ?_⟩
  push_cast
  ring

private lemma Y {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (g : ι → ℚ)
    (hg : ∀ i ∈ s, o p k (g i)) : o p k (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using ξ p k hp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact ç hp (hg x (Finset.mem_insert_self x s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma γ {p k₁ k₂ : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h₁ : o p k₁ q₁) (h₂ : o p k₂ q₂) : o p (k₁ + k₂) (q₁ * q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, bh, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, br, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂,
    fun h => (hp.dvd_mul.mp h).elim bh br, ?_⟩
  push_cast
  rw [pow_add]
  ring

private lemma aü {p k : ℕ} (hp : p.Prime) {q : ℚ} (hq : o p k q) :
    ∀ j : ℕ, o p (j * k) (q ^ j) := by
  intro j
  induction j with
  | zero =>
    simpa using α p hp 1
  | succ j ih =>
    rw [pow_succ, Nat.succ_mul]
    exact γ hp ih hq

private lemma aq {p k : ℕ} (hp : p.Prime) (z : ℤ) (hz : o p k (z : ℚ)) :
    (p : ℤ) ^ k ∣ z := by
  rcases hz with ⟨a, b, hb0, hpb, heq⟩
  have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hq : (z : ℚ) * (b : ℚ) = (p : ℚ) ^ k * (a : ℚ) := by
    rw [heq]; field_simp
  have bZ : z * (b : ℤ) = (p : ℤ) ^ k * a := by exact_mod_cast hq
  have bε : IsCoprime ((p : ℤ) ^ k) (b : ℤ) := by
    have hc : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hpb
    have hc' : Nat.Coprime (p ^ k) b := hc.pow_left k
    exact_mod_cast hc'.isCoprime
  have χ : (p : ℤ) ^ k ∣ z * (b : ℤ) := ⟨a, bZ⟩
  exact bε.dvd_of_dvd_mul_right χ

private lemma ö {p k n : ℕ} (hp : p.Prime) (hn : n ≠ 0) {q : ℚ}
    (hq : o p k q) (hv : padicValNat p n ≤ k) :
    o p (k - padicValNat p n) (q / (n : ℚ)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  set s := padicValNat p n
  have bK : p ^ s ∣ n := pow_padicValNat_dvd
  rcases bK with ⟨u, hu⟩
  have hu0 : u ≠ 0 := by
    intro h; rw [h, mul_zero] at hu; exact hn hu
  have hpu : ¬ (p ∣ u) := by
    intro ν
    rcases ν with ⟨w, rfl⟩
    have aR : p ^ (s + 1) ∣ n := ⟨w, by rw [hu, pow_succ]; ring⟩
    have hle : s + 1 ≤ padicValNat p n :=
      (padicValNat_dvd_iff_le hn).mp aR
    omega
  rcases hq with ⟨a, b, hb0, hpb, rfl⟩
  refine ⟨a, b * u, mul_ne_zero hb0 hu0,
    fun h => (hp.dvd_mul.mp h).elim hpb hpu, ?_⟩
  have R : (p : ℚ) ^ k = (p : ℚ) ^ (k - s) * (p : ℚ) ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hv]
  have hnq : (n : ℚ) = (p : ℚ) ^ s * (u : ℚ) := by exact_mod_cast hu
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hb0q : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hu0q : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu0
  rw [R, hnq]
  push_cast
  field_simp

private lemma ρ {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (j : ℕ) :
    4 * padicValNat p j.factorial ≤ j := by
  haveI : Fact p.Prime := ⟨hp⟩
  let b := Nat.log p j + 1
  rw [padicValNat_factorial (Nat.lt_succ_self (Nat.log p j))]
  have cb : (p - 1) * ∑ i ∈ Finset.Ico 1 b, j / p ^ i ≤ j := by
    have cα : ∀ k : ℕ, (p - 1) * ∑ i ∈ Finset.Ico 1 (k + 1), j / p ^ i + j / p ^ k ≤ j := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have cγ : Finset.Ico 1 (k + 2) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [cγ, Finset.sum_insert (by simp)]
        have bk : p * (j / p ^ (k + 1)) ≤ j / p ^ k := by
          rw [pow_succ, ← Nat.div_div_eq_div_mul]
          exact Nat.mul_div_le (j / p ^ k) p
        have ε : (p - 1) * (j / p ^ (k + 1)) + j / p ^ (k + 1) = p * (j / p ^ (k + 1)) := by
          cases p with
          | zero => omega
          | succ p' => simp [Nat.succ_mul]
        have hdist : (p - 1) * (j / p ^ (k + 1) + ∑ i ∈ Finset.Ico 1 (k + 1), j / p ^ i) +
            j / p ^ (k + 1) =
            (p - 1) * ∑ i ∈ Finset.Ico 1 (k + 1), j / p ^ i + p * (j / p ^ (k + 1)) := by
          rw [mul_add]; linarith
        omega
    have h1 := cα (Nat.log p j)
    exact le_trans (Nat.le_add_right _ _) h1
  have h4 : 4 ≤ p - 1 := by omega
  exact le_trans (Nat.mul_le_mul_right _ h4) cb

private lemma φ {p r j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (hj : 3 ≤ j) (m : ℕ) :
    o p (3 * r) (((m : ℚ) * (p : ℚ) ^ r) ^ j / (j.factorial : ℚ)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have au : padicValNat p j.factorial ≤ j * r - 3 * r := by
    by_cases hj3 : j = 3
    · subst hj3
      have ae : ¬ (p ∣ (3 : ℕ).factorial) := by
        have : (3 : ℕ).factorial = 6 := by decide
        rw [this]
        intro h
        have hle := Nat.le_of_dvd (by norm_num) h
        have : p = 5 ∨ p = 6 := by omega
        rcases this with rfl | rfl
        · norm_num at h
        · exact absurd hp (by decide)
      rw [padicValNat.eq_zero_of_not_dvd ae]
      omega
    · by_cases hj4 : j = 4
      · subst hj4
        have ae : ¬ (p ∣ (4 : ℕ).factorial) := by
          have h24 : (4 : ℕ).factorial = 2 * 2 * 2 * 3 := by decide
          rw [h24]
          intro h
          have h1 := hp.dvd_mul.mp h
          rcases h1 with h2 | h3
          · have h2' := hp.dvd_mul.mp h2
            rcases h2' with h2'' | h2'''
            · have bM := hp.dvd_mul.mp h2''
              rcases bM with ha | ha <;> exact absurd (Nat.le_of_dvd (by norm_num) ha) (by omega)
            · exact absurd (Nat.le_of_dvd (by norm_num) h2''') (by omega)
          · exact absurd (Nat.le_of_dvd (by norm_num) h3) (by omega)
        rw [padicValNat.eq_zero_of_not_dvd ae]
        omega
      · have hj5 : 5 ≤ j := by omega
        have hb := ρ hp hp5 j
        have ü : (j - 3) * r = j * r - 3 * r := Nat.sub_mul j 3 r
        have hjr : j - 3 ≤ j * r - 3 * r := by
          have : (j - 3) * 1 ≤ (j - 3) * r := Nat.mul_le_mul_left _ hr
          omega
        omega
  have cε : o p (j * r) (((m : ℚ) * (p : ℚ) ^ r) ^ j) := by
    have aη : o p r ((m : ℚ) * (p : ℚ) ^ r) := by
      refine ⟨m, 1, one_ne_zero, mt Nat.dvd_one.mp hp.ne_one, ?_⟩
      simp [mul_comm]
    exact aü hp aη j
  have h3j : 3 * r ≤ j * r := Nat.mul_le_mul_right r hj
  have ν := ö hp (Nat.factorial_ne_zero j) cε (by omega)
  exact G (by omega) ν

/-! ### Part 2: Wolstenholme-type sum `∑_{a=1, p∤a}^{pt-1} 1/(a(pt-a)) ≡ 0 (mod p^(s+1))` -/

private lemma H {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e) :
    let P := p ^ e
    ∑ r ∈ (Finset.range P).filter (fun r => ¬ p ∣ r), (((r : ZMod P)⁻¹) ^ 2) = 0 := by
  intro P
  have ψ : 0 < P := pow_pos hp.pos e
  have bö : Nat.Coprime 2 P := by
    have h2 : Nat.Coprime 2 p := hp.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.le_of_dvd (by norm_num) h; omega) |>.symm
    exact h2.pow_right e
  have ce : Nat.Coprime 3 P := by
    have h3 : Nat.Coprime 3 p := hp.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.le_of_dvd (by norm_num) h; omega) |>.symm
    exact h3.pow_right e
  let S := (Finset.range P).filter (fun r => ¬ p ∣ r)
  let T : ZMod P := ∑ r ∈ S, (((r : ZMod P)⁻¹) ^ 2)
  have J : IsUnit (2 : ZMod P) := (ZMod.isUnit_iff_coprime 2 P).mpr bö
  have bn : IsUnit (3 : ZMod P) := (ZMod.isUnit_iff_coprime 3 P).mpr ce
  have cx : T = ∑ r ∈ S, ((((2 * r) % P : ℕ) : ZMod P)⁻¹) ^ 2 := by
    symm
    refine Finset.sum_bij (fun r _ => (2 * r) % P) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro r hr
      simp only [S, Finset.mem_filter, Finset.mem_range] at hr ⊢
      refine ⟨Nat.mod_lt _ ψ, ?_⟩
      intro ν
      have hpP : p ∣ P := dvd_pow_self p (by omega)
      have h2r : p ∣ 2 * r := (Nat.dvd_mod_iff hpP).mp ν
      rcases hp.dvd_mul.mp h2r with h2 | hr'
      · have := Nat.le_of_dvd (by norm_num) h2; omega
      · exact hr.2 hr'
    · intro a ha b hb heq
      simp only [S, Finset.mem_filter, Finset.mem_range] at ha hb
      have aζ : ((2 * a : ℕ) : ZMod P) = ((2 * b : ℕ) : ZMod P) := by
        have h1 : (((2 * a) % P : ℕ) : ZMod P) = ((2 * a : ℕ) : ZMod P) := by
          rw [ZMod.natCast_mod]
        have h2 : (((2 * b) % P : ℕ) : ZMod P) = ((2 * b : ℕ) : ZMod P) := by
          rw [ZMod.natCast_mod]
        rw [← h1, ← h2, heq]
      push_cast at aζ
      have hab : (a : ZMod P) = (b : ZMod P) := J.mul_left_cancel aζ
      have au := congrArg ZMod.val hab
      haveI : NeZero P := ⟨Nat.ne_of_gt ψ⟩
      rw [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at au
      exact au
    · intro y hy
      simp only [S, Finset.mem_filter, Finset.mem_range] at hy
      haveI : NeZero P := ⟨Nat.ne_of_gt ψ⟩
      let x : ℕ := ((2 : ZMod P)⁻¹ * (y : ZMod P)).val
      have cd : x < P := ZMod.val_lt _
      have aB : (2 * x) % P = y := by
        have cp : ((2 * x : ℕ) : ZMod P) = (y : ZMod P) := by
          push_cast
          simp only [x, ZMod.natCast_zmod_val, ← mul_assoc]
          have cg : (2 : ZMod P) * (2 : ZMod P)⁻¹ = 1 :=
            ZMod.mul_inv_of_unit (2 : ZMod P) J
          rw [cg, one_mul]
        have au := congrArg ZMod.val cp
        rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hy.1] at au
        exact au
      refine ⟨x, ?_, aB⟩
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨cd, ?_⟩
      intro hpx
      have hpP : p ∣ P := dvd_pow_self p (by omega)
      have h2x : p ∣ 2 * x := dvd_mul_of_dvd_right hpx 2
      have hpy : p ∣ y := by rw [← aB]; exact (Nat.dvd_mod_iff hpP).mpr h2x
      exact hy.2 hpy
  have h4T : (4 : ZMod P) * T = T := by
    calc (4 : ZMod P) * T
        = (4 : ZMod P) * ∑ r ∈ S, ((((2 * r) % P : ℕ) : ZMod P)⁻¹) ^ 2 := by rw [← cx]
      _ = ∑ r ∈ S, (4 : ZMod P) * ((((2 * r) % P : ℕ) : ZMod P)⁻¹) ^ 2 := Finset.mul_sum _ _ _
      _ = ∑ r ∈ S, (((r : ZMod P)⁻¹) ^ 2) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hpr : ¬ p ∣ r := (Finset.mem_filter.mp hr).2
        have bQ : Nat.Coprime r P := (hp.coprime_iff_not_dvd.mpr hpr).symm.pow_right e
        have aψ : IsUnit (r : ZMod P) := (ZMod.isUnit_iff_coprime r P).mpr bQ
        have ax : IsUnit ((2 : ZMod P) * (r : ZMod P)) := J.mul aψ
        have bα : (((2 * r) % P : ℕ) : ZMod P) = (2 : ZMod P) * (r : ZMod P) := by
          rw [ZMod.natCast_mod]; push_cast; rfl
        rw [bα]
        have cδ : ((2 : ZMod P) * (r : ZMod P))⁻¹ = (2 : ZMod P)⁻¹ * (r : ZMod P)⁻¹ := by
          have ε : ((2 : ZMod P) * (r : ZMod P)) * ((2 : ZMod P)⁻¹ * (r : ZMod P)⁻¹) = 1 := by
            calc ((2 : ZMod P) * (r : ZMod P)) * ((2 : ZMod P)⁻¹ * (r : ZMod P)⁻¹)
                = ((2 : ZMod P) * (2 : ZMod P)⁻¹) * ((r : ZMod P) * (r : ZMod P)⁻¹) := by ring
              _ = 1 * 1 := by
                rw [ZMod.mul_inv_of_unit (2 : ZMod P) J, ZMod.mul_inv_of_unit (r : ZMod P) aψ]
              _ = 1 := one_mul 1
          have bä : ((2 : ZMod P) * (r : ZMod P)) * ((2 : ZMod P) * (r : ZMod P))⁻¹ = 1 :=
            ZMod.mul_inv_of_unit ((2 : ZMod P) * (r : ZMod P)) ax
          exact ax.mul_left_cancel (bä.trans ε.symm)
        rw [cδ, mul_pow]
        have bé : (4 : ZMod P) * ((2 : ZMod P)⁻¹) ^ 2 = 1 := by
          have h2i : (2 : ZMod P) * (2 : ZMod P)⁻¹ = 1 := ZMod.mul_inv_of_unit 2 J
          calc (4 : ZMod P) * ((2 : ZMod P)⁻¹) ^ 2
              = ((2 : ZMod P) * (2 : ZMod P)⁻¹) * ((2 : ZMod P) * (2 : ZMod P)⁻¹) := by ring
            _ = 1 := by rw [h2i, one_mul]
        calc (4 : ZMod P) * (((2 : ZMod P)⁻¹) ^ 2 * ((r : ZMod P)⁻¹) ^ 2)
            = ((4 : ZMod P) * ((2 : ZMod P)⁻¹) ^ 2) * ((r : ZMod P)⁻¹) ^ 2 := by ring
          _ = ((r : ZMod P)⁻¹) ^ 2 := by rw [bé, one_mul]
  have h3T : (3 : ZMod P) * T = 0 := by
    have ü : (4 : ZMod P) * T - T = 0 := sub_eq_zero.mpr h4T
    have h3 : (4 : ZMod P) * T - T = (3 : ZMod P) * T := by ring
    rw [← h3]; exact ü
  have h30 : (3 : ZMod P) * T = (3 : ZMod P) * 0 := by rw [h3T, mul_zero]
  exact bn.mul_left_cancel h30

private lemma μ {p t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ht : 1 ≤ t) :
    o p (padicValNat p t + 1)
      (∑ a ∈ (Finset.Ico 1 (p * t)).filter (fun a => ¬ p ∣ a),
        (1 : ℚ) / ((a : ℚ) * ((p * t - a : ℕ) : ℚ))) := by
  haveI : Fact p.Prime := ⟨hp⟩
  set s := padicValNat p t
  let P : ℕ := p ^ (s + 1)
  let M : ℕ := p * t
  have hPM : P ∣ M := by
    have hs : p ^ s ∣ t := pow_padicValNat_dvd
    rcases hs with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    simp only [P, M, pow_succ']
    rw [hu]; ring
  rcases hPM with ⟨u, huM⟩
  let S := (Finset.Ico 1 M).filter (fun a => ¬ p ∣ a)
  let D : ℕ := ∏ a ∈ S, a
  have aβ : D ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro a ha
    have := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).1
    omega
  have hpD : ¬ p ∣ D := by
    intro χ
    rcases hp.prime.dvd_finset_prod_iff _ |>.mp χ with ⟨a, ha, hpa⟩
    exact (Finset.mem_filter.mp ha).2 hpa
  have ô : ∀ a ∈ S, M - a ∈ S := by
    intro a ha
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at ha ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro ü
    have hMp : p ∣ M := dvd_mul_right p t
    have ch : a + (M - a) = M := Nat.add_sub_of_le (le_of_lt ha.1.2)
    have : p ∣ a := (Nat.dvd_add_left ü).mp (by rw [ch]; exact hMp)
    exact ha.2 this
  let N : ℕ := ∑ a ∈ S, (D / a) * (D / (M - a))
  have cw : ∑ a ∈ S, (1 : ℚ) / ((a : ℚ) * ((M - a : ℕ) : ℚ)) =
      (N : ℚ) / ((D * D : ℕ) : ℚ) := by
    simp only [N, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    have bH : a ∣ D := Finset.dvd_prod_of_mem _ ha
    have bq : (M - a) ∣ D := Finset.dvd_prod_of_mem _ (ô a ha)
    have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).1; omega)
    have hma0 : ((M - a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp (ô a ha)).1).1; omega)
    have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr aβ
    have h1 : ((D / a : ℕ) : ℚ) * (a : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel bH
    have h2 : ((D / (M - a) : ℕ) : ℚ) * ((M - a : ℕ) : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel bq
    have cs : (D : ℚ) ^ 2 =
        (((D / a : ℕ) : ℚ) * (a : ℚ)) * (((D / (M - a) : ℕ) : ℚ) * ((M - a : ℕ) : ℚ)) := by
      rw [h1, h2, sq]
    push_cast
    field_simp
    rw [cs]
    ring
  have hPN : P ∣ N := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [N, Nat.cast_sum, Nat.cast_mul]
    have af : ∀ a ∈ S,
        ((D / a : ℕ) : ZMod P) * ((D / (M - a) : ℕ) : ZMod P) =
        -((D : ZMod P) ^ 2 * (((a : ZMod P)⁻¹) ^ 2)) := by
      intro a ha
      have hpa : ¬ p ∣ a := (Finset.mem_filter.mp ha).2
      have bS : Nat.Coprime a P := (hp.coprime_iff_not_dvd.mpr hpa).symm.pow_right (s + 1)
      have ah : IsUnit (a : ZMod P) := (ZMod.isUnit_iff_coprime a P).mpr bS
      have aU := ô a ha
      have bo : Nat.Coprime (M - a) P :=
        (hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp aU).2).symm.pow_right (s + 1)
      have av : IsUnit ((M - a : ℕ) : ZMod P) :=
        (ZMod.isUnit_iff_coprime (M - a) P).mpr bo
      have hda : ((D / a : ℕ) : ZMod P) = (D : ZMod P) * (a : ZMod P)⁻¹ := by
        have ε : ((D / a : ℕ) : ZMod P) * (a : ZMod P) = (D : ZMod P) := by
          rw [← Nat.cast_mul, Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ ha)]
        calc ((D / a : ℕ) : ZMod P)
            = ((D / a : ℕ) : ZMod P) * ((a : ZMod P) * (a : ZMod P)⁻¹) := by
              rw [ZMod.mul_inv_of_unit (a : ZMod P) ah, mul_one]
          _ = (((D / a : ℕ) : ZMod P) * (a : ZMod P)) * (a : ZMod P)⁻¹ := by ring
          _ = (D : ZMod P) * (a : ZMod P)⁻¹ := by rw [ε]
      have cy : ((D / (M - a) : ℕ) : ZMod P) = (D : ZMod P) * ((M - a : ℕ) : ZMod P)⁻¹ := by
        have ε : ((D / (M - a) : ℕ) : ZMod P) * ((M - a : ℕ) : ZMod P) = (D : ZMod P) := by
          rw [← Nat.cast_mul, Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ aU)]
        calc ((D / (M - a) : ℕ) : ZMod P)
            = ((D / (M - a) : ℕ) : ZMod P) * (((M - a : ℕ) : ZMod P) * ((M - a : ℕ) : ZMod P)⁻¹) := by
              rw [ZMod.mul_inv_of_unit ((M - a : ℕ) : ZMod P) av, mul_one]
          _ = (((D / (M - a) : ℕ) : ZMod P) * ((M - a : ℕ) : ZMod P)) * ((M - a : ℕ) : ZMod P)⁻¹ := by ring
          _ = (D : ZMod P) * ((M - a : ℕ) : ZMod P)⁻¹ := by rw [ε]
      have bγ : ((M - a : ℕ) : ZMod P) = -(a : ZMod P) := by
        have bV : (a : ZMod P) + ((M - a : ℕ) : ZMod P) = (M : ZMod P) := by
          rw [← Nat.cast_add, Nat.add_sub_of_le (le_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).2)]
        have hM0 : (M : ZMod P) = 0 := (ZMod.natCast_eq_zero_iff M P).mpr ⟨u, huM⟩
        rw [hM0] at bV
        exact eq_neg_of_add_eq_zero_right bV
      have aè : ((M - a : ℕ) : ZMod P)⁻¹ = -(a : ZMod P)⁻¹ := by
        have h1 : (-(a : ZMod P)) * (-(a : ZMod P)⁻¹) = 1 := by
          rw [neg_mul_neg]; exact ZMod.mul_inv_of_unit (a : ZMod P) ah
        have h2 : (-(a : ZMod P)) * ((M - a : ℕ) : ZMod P)⁻¹ = 1 := by
          rw [← bγ]; exact ZMod.mul_inv_of_unit ((M - a : ℕ) : ZMod P) av
        have hneg_unit : IsUnit (-(a : ZMod P)) := ah.neg
        exact hneg_unit.mul_left_cancel (h2.trans h1.symm)
      rw [hda, cy, aè]
      ring
    rw [Finset.sum_congr rfl af, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have bκ : ∑ a ∈ S, (((a : ZMod P)⁻¹) ^ 2) =
        ∑ _q ∈ Finset.range u,
          ∑ r ∈ (Finset.range P).filter (fun r => ¬ p ∣ r), (((r : ZMod P)⁻¹) ^ 2) := by
      have ψ : 0 < P := pow_pos hp.pos (s + 1)
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun a _ => (a / P, a % P)) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [S, Finset.mem_filter, Finset.mem_Ico] at ha
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter]
        refine ⟨?_, Nat.mod_lt a ψ, ?_⟩
        · rw [Nat.div_lt_iff_lt_mul ψ, mul_comm, ← huM]
          exact ha.1.2
        · intro ν
          have hpP : p ∣ P := dvd_pow_self p (Nat.succ_ne_zero s)
          exact ha.2 ((Nat.dvd_mod_iff hpP).mp ν)
      · intro a₁ _ a₂ _ heq
        simp only [Prod.mk.injEq] at heq
        have h1 := Nat.div_add_mod a₁ P
        have h2 := Nat.div_add_mod a₂ P
        rw [← h1, ← h2, heq.1, heq.2]
      · rintro ⟨q, r⟩ hqr
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hqr
        refine ⟨q * P + r, ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_Ico]
          have hr_pos : 1 ≤ r := by
            by_contra h0
            have hr0 : r = 0 := by omega
            subst hr0; exact hqr.2.2 (dvd_zero p)
          have ct : q * P + r < M := by
            have hq1 : (q + 1) * P ≤ u * P := Nat.mul_le_mul_right P hqr.1
            rw [Nat.add_mul, one_mul] at hq1
            rw [huM, mul_comm P u]; omega
          refine ⟨⟨by omega, ct⟩, ?_⟩
          intro ν
          have hpP : p ∣ P := dvd_pow_self p (Nat.succ_ne_zero s)
          have hqp : p ∣ q * P := dvd_mul_of_dvd_right hpP q
          exact hqr.2.2 ((Nat.dvd_add_right hqp).mp ν)
        · simp only [Prod.mk.injEq]
          rw [mul_comm q P, Nat.mul_add_div ψ, Nat.div_eq_of_lt hqr.2.1, add_zero,
            Nat.mul_add_mod, Nat.mod_eq_of_lt hqr.2.1]
          exact ⟨rfl, rfl⟩
      · intro a _
        have bα : ((a % P : ℕ) : ZMod P) = (a : ZMod P) := ZMod.natCast_mod a P
        rw [bα]
    rw [bκ]
    have hz := H hp hp5 (Nat.succ_pos s)
    simp [P, hz]
  rcases hPN with ⟨w, hw⟩
  rw [cw, hw]
  refine ⟨w, D * D, mul_ne_zero aβ aβ, fun h => (hp.dvd_mul.mp h).elim hpD hpD, ?_⟩
  simp only [P]
  push_cast
  rfl

/-! ### Part 3: Power-series `p`-expansion `f(X^p)` and finite exponential `E_N` -/

private noncomputable def c (p : ℕ) (g : PowerSeries ℚ) : PowerSeries ℚ :=
  mk fun k => if p ∣ k then coeff (k / p) g else 0

private lemma l (p : ℕ) (g : PowerSeries ℚ) (k : ℕ) :
    coeff k (c p g) = if p ∣ k then coeff (k / p) g else 0 := by
  simp [c]

private lemma ê (p : ℕ) (hp : 0 < p) (g h : PowerSeries ℚ) :
    c p (g * h) = c p g * c p h := by
  ext n
  rw [l]
  by_cases hpn : p ∣ n
  · rw [if_pos hpn, coeff_mul, coeff_mul]
    rcases hpn with ⟨q, rfl⟩
    rw [Nat.mul_div_cancel_left q hp]
    have é :
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (p * q),
          coeff x.1 (c p g) * coeff x.2 (c p h) =
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (p * q)).filter (fun x => p ∣ x.1 ∧ p ∣ x.2),
          coeff x.1 (c p g) * coeff x.2 (c p h) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro x hx am
      rw [Finset.mem_filter, not_and] at am
      have ap : ¬ (p ∣ x.1 ∧ p ∣ x.2) := am hx
      rw [l, l]
      by_cases h1 : p ∣ x.1
      · have h2 : ¬ p ∣ x.2 := fun h2 => ap ⟨h1, h2⟩
        simp [h2]
      · simp [h1]
    rw [é]
    symm
    refine Finset.sum_bij (fun x _ => (x.1 / p, x.2 / p)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
      rcases hx.2.1 with ⟨a, ha⟩
      rcases hx.2.2 with ⟨b, hb⟩
      rw [ha, hb, Nat.mul_div_cancel_left a hp, Nat.mul_div_cancel_left b hp]
      have ε : p * (a + b) = p * q := by rw [mul_add, ← ha, ← hb, hx.1]
      exact Nat.eq_of_mul_eq_mul_left hp ε
    · intro x hx y hy heq
      simp only [Finset.mem_filter] at hx hy
      simp only [Prod.mk.injEq] at heq
      have hx1 := Nat.mul_div_cancel' hx.2.1
      have hx2 := Nat.mul_div_cancel' hx.2.2
      have hy1 := Nat.mul_div_cancel' hy.2.1
      have hy2 := Nat.mul_div_cancel' hy.2.2
      exact Prod.ext (by rw [← hx1, ← hy1, heq.1]) (by rw [← hx2, ← hy2, heq.2])
    · intro y hy
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
      refine ⟨(p * y.1, p * y.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨by rw [← mul_add, hy], dvd_mul_right p y.1, dvd_mul_right p y.2⟩
      · simp [Nat.mul_div_cancel_left _ hp]
    · intro x hx
      have h1 := (Finset.mem_filter.mp hx).2.1
      have h2 := (Finset.mem_filter.mp hx).2.2
      simp [l, h1, h2]
  · rw [if_neg hpn, coeff_mul]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [l, l]
    by_cases h1 : p ∣ x.1
    · have h2 : ¬ p ∣ x.2 := fun h2 => hpn (by rw [← hx]; exact dvd_add h1 h2)
      simp [h2]
    · simp [h1]

private lemma aγ (p : ℕ) (hp : 0 < p) : c p 1 = 1 := by
  ext n
  rw [l]
  cases n with
  | zero => simp
  | succ n =>
    have aç : coeff (n + 1) (1 : PowerSeries ℚ) = 0 := by
      rw [coeff_one, if_neg (Nat.succ_ne_zero n)]
    rw [aç]
    split_ifs with h
    · rw [coeff_one, if_neg]
      rcases h with ⟨q, hq⟩
      intro h0
      rw [hq, Nat.mul_div_cancel_left q hp] at h0
      rw [h0, mul_zero] at hq
      omega
    · rfl

private lemma σ (p : ℕ) (hp : 0 < p) (g : PowerSeries ℚ) (k : ℕ) :
    c p (g ^ k) = (c p g) ^ k := by
  induction k with
  | zero => simp [aγ p hp]
  | succ k ih => rw [pow_succ, pow_succ, ê p hp, ih]

private lemma Z (p : ℕ) (hp : 0 < p) (g : PowerSeries ℚ) :
    derivative ℚ (c p g) =
      C (p : ℚ) * X ^ (p - 1) * c p (derivative ℚ g) := by
  ext n
  rw [coeff_derivative, l]
  have aç : coeff n
      (C (p : ℚ) * X ^ (p - 1) * c p (derivative ℚ g)) =
      if p - 1 ≤ n then
        (p : ℚ) * coeff (n - (p - 1)) (c p (derivative ℚ g))
      else 0 := by
    rw [mul_assoc, coeff_C_mul]
    by_cases hle : p - 1 ≤ n
    · rw [if_pos hle]
      congr 1
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hle
      rw [coeff_X_pow_mul, Nat.add_sub_cancel]
    · rw [if_neg hle]
      have hlt : n < p - 1 := by omega
      have h0 : coeff n (X ^ (p - 1) * c p (derivative ℚ g)) = 0 := by
        rw [coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [coeff_X_pow]
        have hne : x.1 ≠ p - 1 := by omega
        simp [hne]
      rw [h0, mul_zero]
  rw [aç]
  by_cases χ : p ∣ n + 1
  · rw [if_pos χ]
    rcases χ with ⟨q, hq⟩
    have bC : 1 ≤ q := by
      by_contra h0
      have : q = 0 := by omega
      rw [this, mul_zero] at hq; omega
    have hle : p - 1 ≤ n := by
      have : p * 1 ≤ p * q := Nat.mul_le_mul_left p bC
      omega
    rw [if_pos hle, l]
    have ü : n - (p - 1) = p * (q - 1) := by
      cases q with
      | zero => omega
      | succ q' => simp only [Nat.add_sub_cancel]; rw [mul_add, mul_one] at hq; omega
    rw [ü, if_pos (dvd_mul_right p (q - 1)), Nat.mul_div_cancel_left (q - 1) hp,
      coeff_derivative]
    have az : (n + 1) / p = q := by rw [hq, Nat.mul_div_cancel_left q hp]
    have hq1 : q - 1 + 1 = q := by omega
    rw [az, hq1]
    have hnq : ((n : ℚ) + 1) = (p : ℚ) * (q : ℚ) := by
      have : (n + 1 : ℕ) = p * q := hq
      exact_mod_cast this
    have hqm : (((q - 1 : ℕ) : ℚ) + 1) = (q : ℚ) := by
      exact_mod_cast hq1
    rw [hnq, hqm]
    ring
  · rw [if_neg χ, zero_mul]
    by_cases hle : p - 1 ≤ n
    · rw [if_pos hle, l]
      have ae : ¬ p ∣ n - (p - 1) := by
        intro h
        apply χ
        have heq : n + 1 = (n - (p - 1)) + p := by omega
        rw [heq]
        exact dvd_add h (dvd_refl p)
      rw [if_neg ae, mul_zero]
    · rw [if_neg hle]

private lemma β {g : PowerSeries ℚ} (hg0 : constantCoeff g = 0) :
    ∀ (j k : ℕ), k < j → coeff k (g ^ j) = 0 := by
  intro j
  induction j with
  | zero => intro k hk; omega
  | succ j ih =>
    intro k hk
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, coeff_zero_eq_constantCoeff, hg0, mul_zero]
    · have hlt : x.1 < j := by omega
      rw [ih x.1 hlt, zero_mul]

private lemma L {g : PowerSeries ℚ} (hg0 : constantCoeff g = 0)
    (N : ℕ) :
    let E : PowerSeries ℚ :=
      ∑ j ∈ Finset.range (N + 1), C (1 / (j.factorial : ℚ)) * g ^ j
    ∀ k : ℕ, k < N →
      coeff k (derivative ℚ E) =
        coeff k (E * derivative ℚ g) := by
  intro E k hk
  have ba : derivative ℚ E =
      (∑ j ∈ Finset.range N, C (1 / (j.factorial : ℚ)) * g ^ j) *
        derivative ℚ g := by
    simp only [E, map_sum, Finset.sum_mul]
    rw [Finset.sum_range_succ']
    have h0 : derivative ℚ (C (1 / ((0 : ℕ).factorial : ℚ)) * g ^ 0) = 0 := by
      simp
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hC : derivative ℚ (C (1 / ((j + 1).factorial : ℚ))) = 0 := by
      simp
    rw [Derivation.leibniz, hC, smul_zero, add_zero, smul_eq_mul, derivative_pow]
    simp only [Nat.add_sub_cancel]
    have bμ : (((j + 1).factorial : ℕ) : ℚ) = ((j + 1 : ℕ) : ℚ) * (j.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have aM : C (1 / (((j + 1).factorial : ℕ) : ℚ)) * (((j + 1 : ℕ) : PowerSeries ℚ)) =
        C (1 / (j.factorial : ℚ)) := by
      rw [← map_natCast C (j + 1), ← map_mul]
      congr 1
      rw [bμ]
      have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hjf : (j.factorial : ℚ) ≠ 0 := by positivity
      field_simp
    calc C (1 / (((j + 1).factorial : ℕ) : ℚ)) *
            (((j + 1 : ℕ) : PowerSeries ℚ) * g ^ j * derivative ℚ g)
        = (C (1 / (((j + 1).factorial : ℕ) : ℚ)) * ((j + 1 : ℕ) : PowerSeries ℚ)) *
            g ^ j * derivative ℚ g := by ring
      _ = C (1 / (j.factorial : ℚ)) * g ^ j * derivative ℚ g := by
            rw [aM]
  rw [ba]
  have cj : E = (∑ j ∈ Finset.range N, C (1 / (j.factorial : ℚ)) * g ^ j) +
      C (1 / (N.factorial : ℚ)) * g ^ N := Finset.sum_range_succ _ N
  rw [cj, add_mul, map_add]
  have cc : coeff k
      (C (1 / (N.factorial : ℚ)) * g ^ N * derivative ℚ g) = 0 := by
    rw [mul_assoc, coeff_C_mul, coeff_mul]
    have cf : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k,
        coeff x.1 (g ^ N) * coeff x.2 (derivative ℚ g) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [β hg0 N x.1 (by omega), zero_mul]
    rw [cf, mul_zero]
  rw [cc, add_zero]

/-! ### Part 4: Master supercongruence theorem for `(1 - x)^A (1 + x)^B` -/

private lemma ω {p : ℕ} (hp : p.Prime) (f : PowerSeries ℤ)
    (K N : ℕ) (hN : 1 ≤ N) (s : ℕ) (hK : p ^ s ∣ K) :
    o p (s - padicValNat p N) (coeff N ((map (Int.castRingHom ℚ) f) ^ K)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have cβ : coeff N ((map (Int.castRingHom ℚ) f) ^ K) =
      ((coeff N (f ^ K) : ℤ) : ℚ) := by
    rw [← map_pow, coeff_map]; rfl
  rw [cβ]
  by_cases hs : padicValNat p N ≤ s
  · have ac : coeff (N - 1) (derivative ℤ (f ^ K)) =
        (N : ℤ) * coeff N (f ^ K) := by
      rw [coeff_derivative]
      have hN1 : N - 1 + 1 = N := by omega
      rw [hN1]
      have aζ : (((N - 1 : ℕ) : ℤ) + 1) = (N : ℤ) := by exact_mod_cast hN1
      rw [aζ, mul_comm]
    have bp : derivative ℤ (f ^ K) =
        (K : PowerSeries ℤ) * f ^ (K - 1) * derivative ℤ f :=
      derivative_pow f K
    have aN : (p : ℤ) ^ s ∣ (N : ℤ) * coeff N (f ^ K) := by
      rw [← ac, bp, mul_assoc, ← map_natCast C K, coeff_C_mul]
      rcases hK with ⟨u, hu⟩
      refine ⟨(u : ℤ) * coeff (N - 1) (f ^ (K - 1) * derivative ℤ f), ?_⟩
      have cv : (K : ℤ) = (p : ℤ) ^ s * (u : ℤ) := by exact_mod_cast hu
      rw [cv]; ring
    have az : o p s (((N : ℤ) * coeff N (f ^ K) : ℤ) : ℚ) :=
      aa p s hp _ aN
    have ν := ö hp (by omega : N ≠ 0) az hs
    have bñ : (((N : ℤ) * coeff N (f ^ K) : ℤ) : ℚ) / (N : ℚ) =
        ((coeff N (f ^ K) : ℤ) : ℚ) := by
      push_cast
      have hN0 : (N : ℚ) ≠ 0 := by positivity
      field_simp
    rw [bñ] at ν
    exact ν
  · have h0 : s - padicValNat p N = 0 := by omega
    rw [h0]
    exact α p hp _

private lemma ñ (A B : ℤ) {p t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ht : 1 ≤ t) :
    let q : ℕ → ℤ := fun k => -(A + B * (-1 : ℤ) ^ (k + 1))
    let Ψ : PowerSeries ℚ :=
      mk fun k => if k = 0 ∨ p ∣ k then 0 else (q (k - 1) : ℚ) / (k : ℚ)
    o p (padicValNat p t + 1) (coeff (p * t) (Ψ ^ 2)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro q Ψ
  set s := padicValNat p t
  let M : ℕ := p * t
  let S := (Finset.Ico 1 M).filter (fun a => ¬ p ∣ a)
  have aδ : coeff M (Ψ ^ 2) =
      ∑ a ∈ S, ((q (a - 1) * q (M - a - 1) : ℤ) : ℚ) *
        ((1 : ℚ) / ((a : ℚ) * ((M - a : ℕ) : ℚ))) := by
    rw [sq, coeff_mul]
    have é :
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal M,
          coeff x.1 Ψ * coeff x.2 Ψ =
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal M).filter (fun x => x.1 ∈ S),
          coeff x.1 Ψ * coeff x.2 Ψ := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro x hx am
      rw [Finset.mem_filter, not_and] at am
      have bi : x.1 ∉ S := am hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      simp only [S, Finset.mem_filter, Finset.mem_Ico, not_and, not_not] at bi
      by_cases h1 : x.1 = 0
      · simp [Ψ, h1]
      · by_cases h2 : x.1 < M
        · have hp1 : p ∣ x.1 := bi ⟨by omega, h2⟩
          simp [Ψ, hp1]
        · have hx2 : x.2 = 0 := by omega
          simp [Ψ, hx2]
    rw [é]
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x hx y hy heq
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hy).1
      exact Prod.ext heq (by omega)
    · intro a ha
      have ha_lt : a < M := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).2
      refine ⟨(a, M - a), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨by omega, ha⟩
    · intro x hx
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
      have haS := (Finset.mem_filter.mp hx).2
      have hax : x.2 = M - x.1 := by omega
      rw [hax]
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at haS
      have hne1 : x.1 ≠ 0 := by omega
      have hne2 : M - x.1 ≠ 0 := by omega
      have aτ : ¬ p ∣ M - x.1 := by
        intro ν
        have hMp : p ∣ M := dvd_mul_right p t
        have : p ∣ x.1 := (Nat.dvd_add_left ν).mp (by rw [Nat.add_sub_of_le (le_of_lt haS.1.2)]; exact hMp)
        exact haS.2 this
      simp only [Ψ, coeff_mk, hne1, haS.2, hne2, aτ, or_self, ↓reduceIte]
      push_cast
      ring
  rw [aδ]
  have aν : Odd p := hp.odd_of_ne_two (by omega)
  let cE : ℤ := -(A + B)
  let cO : ℤ := -(A - B)
  have W : ∀ k : ℕ, 1 ≤ k → q (k - 1) = if Even k then cE else cO := by
    intro k hk
    have hk1 : k - 1 + 1 = k := by omega
    simp only [q, hk1, cE, cO]
    split_ifs with he
    · rw [Even.neg_one_pow he]; ring
    · rw [Odd.neg_one_pow (Nat.not_even_iff_odd.mp he)]; ring
  rcases Nat.even_or_odd t with ⟨t', ht'⟩ | ht_odd
  · -- t = 2 * t' is even: split S into even a and odd a!
    have cρ : 1 ≤ t' := by omega
    have hM2 : M = 2 * (p * t') := by simp only [M, ht']; ring
    have ci : padicValNat p t' = s := by
      have h2t : t = 2 * t' := by omega
      have aτ : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
      have cη : (2 : ℕ) ≠ 0 := by norm_num
      have bç : t' ≠ 0 := by omega
      have ε : padicValNat p (2 * t') = padicValNat p 2 + padicValNat p t' :=
        padicValNat.mul cη bç
      rw [padicValNat.eq_zero_of_not_dvd aτ, zero_add] at ε
      simp only [s, h2t, ε]
    let Seven := S.filter (fun a => Even a)
    let Sodd := S.filter (fun a => ¬ Even a)
    have aθ :
        ∑ a ∈ S, ((q (a - 1) * q (M - a - 1) : ℤ) : ℚ) *
          ((1 : ℚ) / ((a : ℚ) * ((M - a : ℕ) : ℚ))) =
        ((cE * cE : ℤ) : ℚ) *
          (∑ a ∈ Seven, (1 : ℚ) / ((a : ℚ) * ((M - a : ℕ) : ℚ))) +
        ((cO * cO : ℤ) : ℚ) *
          (∑ a ∈ Sodd, (1 : ℚ) / ((a : ℚ) * ((M - a : ℕ) : ℚ))) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun a => Even a), Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun a ha => ?_
        have haS := (Finset.mem_filter.mp ha).1
        have haE : Even a := (Finset.mem_filter.mp ha).2
        have ay := Finset.mem_Ico.mp (Finset.mem_filter.mp haS).1
        have ad : Even (M - a) := by
          rcases haE with ⟨r, hr⟩
          refine ⟨p * t' - r, ?_⟩
          omega
        rw [W a ay.1, W (M - a) (by omega), if_pos haE, if_pos ad]
      · refine Finset.sum_congr rfl fun a ha => ?_
        have haS := (Finset.mem_filter.mp ha).1
        have haO : ¬ Even a := (Finset.mem_filter.mp ha).2
        have ay := Finset.mem_Ico.mp (Finset.mem_filter.mp haS).1
        have bf : ¬ Even (M - a) := by
          intro ad
          rcases ad with ⟨r, hr⟩
          apply haO
          refine ⟨p * t' - r, ?_⟩
          omega
        rw [W a ay.1, W (M - a) (by omega), if_neg haO, if_neg bf]
    rw [aθ]
    have añ :
        ∑ a ∈ Seven, (1 : ℚ) / ((a : ℚ) * ((M - a : ℕ) : ℚ)) =
        (1 / 4 : ℚ) *
          ∑ a' ∈ (Finset.Ico 1 (p * t')).filter (fun a' => ¬ p ∣ a'),
            (1 : ℚ) / ((a' : ℚ) * ((p * t' - a' : ℕ) : ℚ)) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun a' _ => 2 * a') ?_ ?_ ?_ ?_
      · intro a' ha'
        simp only [Finset.mem_filter, Finset.mem_Ico] at ha'
        simp only [Seven, S, Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, ⟨a', by omega⟩⟩
        intro ν
        rcases hp.dvd_mul.mp ν with h2 | ha''
        · have := Nat.le_of_dvd (by norm_num) h2; omega
        · exact ha'.2 ha''
      · intro a₁ _ a₂ _ heq; omega
      · intro a ha
        simp only [Seven, S, Finset.mem_filter, Finset.mem_Ico] at ha
        rcases ha.2 with ⟨a', rfl⟩
        refine ⟨a', ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        intro ν
        have h2a : p ∣ a' + a' := by rw [show a' + a' = 2 * a' by omega]; exact dvd_mul_of_dvd_right ν 2
        exact ha.1.2 h2a
      · intro a' ha'
        have ha'_lt : a' < p * t' := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha').1).2
        have ü : M - 2 * a' = 2 * (p * t' - a') := by omega
        rw [ü]
        push_cast
        ring
    have aY : o p (s + 1) (∑ a ∈ S, (1 : ℚ) / ((a : ℚ) * ((M - a : ℕ) : ℚ))) :=
      μ hp hp5 ht
    have ak : o p (s + 1) (∑ a ∈ Seven, (1 : ℚ) / ((a : ℚ) * ((M - a : ℕ) : ℚ))) := by
      rw [añ]
      have aη := μ hp hp5 cρ
      rw [ci] at aη
      have aZ : o p 0 (1 / 4 : ℚ) := by
        refine ⟨1, 4, by norm_num, ?_, by norm_num⟩
        intro h
        have := Nat.le_of_dvd (by norm_num) h; omega
      simpa using γ hp aZ aη
    have bw :
        ∑ a ∈ Sodd, (1 : ℚ) / ((a : ℚ) * ((M - a : ℕ) : ℚ)) =
        (∑ a ∈ S, (1 : ℚ) / ((a : ℚ) * ((M - a : ℕ) : ℚ))) -
        (∑ a ∈ Seven, (1 : ℚ) / ((a : ℚ) * ((M - a : ℕ) : ℚ))) := by
      have htot := Finset.sum_filter_add_sum_filter_not S (fun a => Even a)
        (f := fun a => (1 : ℚ) / ((a : ℚ) * ((M - a : ℕ) : ℚ)))
      linarith
    have aä : o p (s + 1) (∑ a ∈ Sodd, (1 : ℚ) / ((a : ℚ) * ((M - a : ℕ) : ℚ))) := by
      rw [bw]
      exact aW hp aY ak
    exact ç hp
      (by simpa using γ hp (α p hp (cE * cE)) ak)
      (by simpa using γ hp (α p hp (cO * cO)) aä)
  · -- t is odd: M = p * t is odd, so q(a-1) * q(M-a-1) = cE * cO for every a ∈ S!
    have aV : Odd M := aν.mul ht_odd
    have aα :
        ∑ a ∈ S, ((q (a - 1) * q (M - a - 1) : ℤ) : ℚ) *
          ((1 : ℚ) / ((a : ℚ) * ((M - a : ℕ) : ℚ))) =
        ((cE * cO : ℤ) : ℚ) *
          ∑ a ∈ S, (1 : ℚ) / ((a : ℚ) * ((M - a : ℕ) : ℚ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ay := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
      rw [W a ay.1, W (M - a) (by omega)]
      by_cases haE : Even a
      · have bf : ¬ Even (M - a) := by
          intro ad
          have hME : Even M := by
            rw [← Nat.add_sub_of_le (le_of_lt ay.2)]
            exact haE.add ad
          exact (Nat.not_even_iff_odd.mpr aV) hME
        rw [if_pos haE, if_neg bf]
      · have ad : Even (M - a) := by
          rcases Nat.not_even_iff_odd.mp haE with ⟨r, hr⟩
          rcases aV with ⟨u, hu⟩
          exact ⟨u - r, by omega⟩
        rw [if_neg haE, if_pos ad]
        push_cast; ring
    rw [aα]
    simpa using γ hp (α p hp (cE * cO)) (μ hp hp5 ht)

theorem τ
    (A B : ℤ) (D : ℕ) (hD : 1 ≤ D)
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r)
    (f : PowerSeries ℤ)
    (hf0 : constantCoeff f = 1)
    (aρ : derivative ℚ (map (Int.castRingHom ℚ) f) *
      (1 - X ^ 2) =
      map (Int.castRingHom ℚ) f *
      (C (B - A : ℚ) - C (A + B : ℚ) * X)) :
    ((p : ℤ) ^ (3 * r) ∣
      coeff (D * (m * p ^ r)) (f ^ (m * p ^ r)) -
      coeff (D * (m * p ^ (r - 1))) (f ^ (m * p ^ (r - 1)))) := by
  haveI : Fact p.Prime := ⟨hp⟩
  let fq : PowerSeries ℚ := map (Int.castRingHom ℚ) f
  let q : ℕ → ℤ := fun k => -(A + B * (-1 : ℤ) ^ (k + 1))
  let Q : PowerSeries ℚ := mk fun k => (q k : ℚ)
  let Ψ : PowerSeries ℚ :=
    mk fun k => if k = 0 ∨ p ∣ k then 0 else (q (k - 1) : ℚ) / (k : ℚ)
  have bχ : Q * (1 - X ^ 2) =
      C (B - A : ℚ) - C (A + B : ℚ) * X := by
    ext k
    rw [mul_sub, mul_one, map_sub, map_sub, coeff_C, coeff_C_mul]
    cases k with
    | zero =>
      simp [Q, q]
      ring
    | succ k' =>
      cases k' with
      | zero =>
        have h0 : coeff 1 (Q * X ^ 2) = 0 := by
          rw [mul_comm, coeff_mul]
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
          rw [coeff_X_pow]
          have : x.1 ≠ 2 := by omega
          simp [this]
        rw [h0]
        simp [Q, q]
      | succ k'' =>
        have h2 : coeff (k'' + 1 + 1) (Q * X ^ 2) = coeff k'' Q := by
          rw [show k'' + 1 + 1 = k'' + 2 by rfl, mul_comm, coeff_X_pow_mul]
        have hX0 : coeff (k'' + 1 + 1) (X : PowerSeries ℚ) = 0 := by
          rw [coeff_X]
          split_ifs with h
          · omega
          · rfl
        rw [h2, hX0, mul_zero, if_neg (by omega), sub_zero]
        simp only [Q, coeff_mk, q]
        have R : (-1 : ℤ) ^ (k'' + 1 + 1 + 1) = (-1 : ℤ) ^ (k'' + 1) := by
          rw [show k'' + 1 + 1 + 1 = (k'' + 1) + 2 by omega, pow_add]; ring
        rw [R]; ring
  have as : IsUnit (1 - X ^ 2 : PowerSeries ℚ) :=
    isUnit_iff_constantCoeff.mpr (by simp)
  have ag : derivative ℚ fq = fq * Q := by
    have h1 : derivative ℚ fq * (1 - X ^ 2) =
        (fq * Q) * (1 - X ^ 2) := by
      rw [mul_assoc, bχ]
      exact aρ
    exact as.mul_right_cancel h1
  -- Key decomposition: Q = X^(p-1) * expandP p Q + derivative ℚ Ψ
  have aL : Q = X ^ (p - 1) * c p Q + derivative ℚ Ψ := by
    ext k
    rw [map_add, coeff_derivative]
    have hxp : coeff k (X ^ (p - 1) * c p Q) =
        if p - 1 ≤ k then coeff (k - (p - 1)) (c p Q) else 0 := by
      by_cases hle : p - 1 ≤ k
      · rw [if_pos hle]
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hle
        rw [coeff_X_pow_mul, Nat.add_sub_cancel]
      · rw [if_neg hle, coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [coeff_X_pow]
        have : x.1 ≠ p - 1 := by omega
        simp [this]
    rw [hxp]
    have aν : Odd p := hp.odd_of_ne_two (by omega)
    by_cases χ : p ∣ k + 1
    · have ck : coeff (k + 1) Ψ = 0 := by simp [Ψ, χ]
      rw [ck, zero_mul, add_zero]
      rcases χ with ⟨u, hu⟩
      have hu1 : 1 ≤ u := by
        by_contra h0
        have : u = 0 := by omega
        rw [this, mul_zero] at hu; omega
      have hle : p - 1 ≤ k := by
        have : p * 1 ≤ p * u := Nat.mul_le_mul_left p hu1
        omega
      rw [if_pos hle, l]
      have ü : k - (p - 1) = p * (u - 1) := by
        cases u with
        | zero => omega
        | succ u' => simp only [Nat.add_sub_cancel]; rw [mul_add, mul_one] at hu; omega
      rw [ü, if_pos (dvd_mul_right p (u - 1)), Nat.mul_div_cancel_left (u - 1) hp.pos]
      simp only [Q, coeff_mk, q]
      have R : (-1 : ℤ) ^ (k + 1) = (-1 : ℤ) ^ (u - 1 + 1) := by
        have hu' : u - 1 + 1 = u := by omega
        rw [hu, hu', pow_mul, Odd.neg_one_pow aν]
      rw [R]
    · have cz : (if p - 1 ≤ k then coeff (k - (p - 1)) (c p Q) else 0) = 0 := by
        split_ifs with hle
        · rw [l, if_neg]
          intro h
          apply χ
          have : k + 1 = (k - (p - 1)) + p := by omega
          rw [this]; exact dvd_add h (dvd_refl p)
        · rfl
      rw [cz, zero_add]
      have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [Ψ, Q, coeff_mk, hne, χ, or_self, ↓reduceIte, Nat.add_sub_cancel]
      have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
  -- Set up U = fq^(m * p^r) and V = (expandP p fq)^(m * p^(r-1)) * E_N
  let K : ℕ := m * p ^ r
  let K' : ℕ := m * p ^ (r - 1)
  have aκ : K = K' * p := by
    simp only [K, K']
    have hr1 : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr1, pow_succ]
    ring
  let N : ℕ := D * K
  let g : PowerSeries ℚ := C (K : ℚ) * Ψ
  have hg0 : constantCoeff g = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    simp [g, Ψ]
  let E : PowerSeries ℚ :=
    ∑ j ∈ Finset.range (N + 1), C (1 / (j.factorial : ℚ)) * g ^ j
  let U : PowerSeries ℚ := fq ^ K
  let V : PowerSeries ℚ := (c p fq) ^ K' * E
  have aé : derivative ℚ U = C (K : ℚ) * Q * U := by
    simp only [U]
    rw [derivative_pow, ag]
    have bâ : 1 ≤ K := Nat.mul_pos hm (pow_pos hp.pos r)
    have R : fq ^ (K - 1) * fq = fq ^ K := by
      rw [← pow_succ, Nat.sub_add_cancel bâ]
    rw [← map_natCast C K]
    calc C (K : ℚ) * fq ^ (K - 1) * (fq * Q)
        = C (K : ℚ) * Q * (fq ^ (K - 1) * fq) := by ring
      _ = C (K : ℚ) * Q * fq ^ K := by rw [R]
  have aà : ∀ k : ℕ, k < N →
      coeff k (derivative ℚ V) =
        coeff k (C (K : ℚ) * Q * V) := by
    intro k hk
    have aK : derivative ℚ ((c p fq) ^ K') =
        C (K : ℚ) * (X ^ (p - 1) * c p Q) * (c p fq) ^ K' := by
      rw [derivative_pow, Z p hp.pos fq, ag,
        ê p hp.pos]
      have bτ : 1 ≤ K' := Nat.mul_pos hm (pow_pos hp.pos (r - 1))
      have R : (c p fq) ^ (K' - 1) * c p fq = (c p fq) ^ K' := by
        rw [← pow_succ, Nat.sub_add_cancel bτ]
      have hCK : C (K : ℚ) = (K' : PowerSeries ℚ) * C (p : ℚ) := by
        rw [← map_natCast C K', ← map_mul]
        congr 1
        exact_mod_cast aκ
      rw [hCK]
      calc (K' : PowerSeries ℚ) * (c p fq) ^ (K' - 1) *
            (C (p : ℚ) * X ^ (p - 1) * (c p fq * c p Q))
          = (K' : PowerSeries ℚ) * C (p : ℚ) *
              (X ^ (p - 1) * c p Q) *
              ((c p fq) ^ (K' - 1) * c p fq) := by ring
        _ = (K' : PowerSeries ℚ) * C (p : ℚ) *
              (X ^ (p - 1) * c p Q) * (c p fq) ^ K' := by rw [R]
    have bη : derivative ℚ V =
        (c p fq) ^ K' * derivative ℚ E +
        E * derivative ℚ ((c p fq) ^ K') := by
      simp only [V, Derivation.leibniz, smul_eq_mul]
    rw [bη, map_add]
    have aφ : coeff k ((c p fq) ^ K' * derivative ℚ E) =
        coeff k ((c p fq) ^ K' * (E * derivative ℚ g)) := by
      rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [L hg0 N x.2 (by omega)]
    rw [aφ, aK]
    have hdg : derivative ℚ g = C (K : ℚ) * derivative ℚ Ψ := by
      simp only [g, Derivation.leibniz, smul_eq_mul]
      have hC0 : derivative ℚ (C (K : ℚ)) = 0 := by simp
      rw [hC0, mul_zero, add_zero]
    rw [hdg, ← map_add]
    congr 1
    have bê : (c p fq) ^ K' * (E * (C (K : ℚ) * derivative ℚ Ψ)) +
        E * (C (K : ℚ) * (X ^ (p - 1) * c p Q) * (c p fq) ^ K') =
        C (K : ℚ) * (X ^ (p - 1) * c p Q + derivative ℚ Ψ) * V := by
      simp only [V]; ring
    rw [bê, ← aL]
  -- Prove coeff k U = coeff k V for all k ≤ N by strong induction!
  have bb : ∀ k : ℕ, k ≤ N → coeff k U = coeff k V := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      cases k with
      | zero =>
        have bY : coeff 0 fq = 1 := by
          rw [coeff_map, coeff_zero_eq_constantCoeff, hf0, map_one]
        have cq : coeff 0 (c p fq) = 1 := by
          rw [l, if_pos (dvd_zero p), Nat.zero_div, bY]
        have hE0 : coeff 0 E = 1 := by
          simp only [E, map_sum, coeff_C_mul]
          rw [Finset.sum_eq_single 0]
          · simp
          · intro j _ hj0
            rw [β hg0 j 0 (Nat.pos_of_ne_zero hj0), mul_zero]
          · intro h0; simp at h0
        have hU0 : coeff 0 U = 1 := by
          rw [coeff_zero_eq_constantCoeff]
          simp only [U, map_pow, ← coeff_zero_eq_constantCoeff, bY, one_pow]
        have hV0 : coeff 0 V = 1 := by
          rw [coeff_zero_eq_constantCoeff]
          simp only [V, map_mul, map_pow, ← coeff_zero_eq_constantCoeff,
            cq, one_pow, one_mul, hE0]
        rw [hU0, hV0]
      | succ k' =>
        have bm : coeff (k' + 1) U * ((k' : ℚ) + 1) =
            coeff (k' + 1) V * ((k' : ℚ) + 1) := by
          rw [← coeff_derivative, ← coeff_derivative,
            aé, aà k' (by omega), coeff_mul, coeff_mul]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
          rw [ih x.2 (by omega) (by omega)]
        have hk1 : ((k' : ℚ) + 1) ≠ 0 := by positivity
        exact mul_right_cancel₀ hk1 bm
  -- Extract coefficient at N = D * K and split j = 0, 1, 2, ≥ 3!
  have aw : coeff N U =
      ∑ j ∈ Finset.range (N + 1),
        (((K : ℚ) ^ j) / (j.factorial : ℚ)) *
          coeff N ((c p fq) ^ K' * Ψ ^ j) := by
    rw [bb N (le_refl N)]
    simp only [V, E, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hgj : g ^ j = C ((K : ℚ) ^ j) * Ψ ^ j := by
      simp only [g, mul_pow, map_pow]
    rw [hgj]
    have bψ : (c p fq) ^ K' * (C (1 / (j.factorial : ℚ)) *
        (C ((K : ℚ) ^ j) * Ψ ^ j)) =
        C ((K : ℚ) ^ j / (j.factorial : ℚ)) * ((c p fq) ^ K' * Ψ ^ j) := by
      rw [← mul_assoc (C (1 / (j.factorial : ℚ))), ← map_mul]
      have hc : (1 / (j.factorial : ℚ)) * (K : ℚ) ^ j = (K : ℚ) ^ j / (j.factorial : ℚ) := by ring
      rw [hc]; ring
    rw [bψ, coeff_C_mul]
  -- Evaluate j = 0 term = a(K')!
  have bL : coeff N ((c p fq) ^ K' * Ψ ^ 0) =
      ((coeff (D * K') (f ^ K') : ℤ) : ℚ) := by
    rw [pow_zero, mul_one, ← σ p hp.pos fq K', l]
    have aσ : N = p * (D * K') := by simp only [N, aκ]; ring
    rw [aσ, if_pos (dvd_mul_right p (D * K')), Nat.mul_div_cancel_left (D * K') hp.pos]
    simp only [fq, ← map_pow, coeff_map]; rfl
  -- Evaluate j = 1 term = 0!
  have aφ : coeff N ((c p fq) ^ K' * Ψ ^ 1) = 0 := by
    rw [pow_one, ← σ p hp.pos fq K', coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [l]
    by_cases h1 : p ∣ x.1
    · have bJ : p ∣ N := by
        have : N = p * (D * K') := by simp only [N, aκ]; ring
        rw [this]; exact dvd_mul_right p _
      have h2 : p ∣ x.2 := (Nat.dvd_add_right h1).mp (by rw [hx]; exact bJ)
      have cu : coeff x.2 Ψ = 0 := by simp [Ψ, h2]
      rw [cu, mul_zero]
    · simp [h1]
  -- Evaluate j = 2 term has pDiv p (3 * r)!
  have bF : o p (3 * r)
      ((((K : ℚ) ^ 2) / ((2 : ℕ).factorial : ℚ)) *
        coeff N ((c p fq) ^ K' * Ψ ^ 2)) := by
    have hK2 : o p (2 * r) (((K : ℚ) ^ 2) / ((2 : ℕ).factorial : ℚ)) := by
      have h2f : ((2 : ℕ).factorial : ℚ) = 2 := by norm_num
      rw [h2f]
      refine ⟨(m : ℤ) ^ 2, 2, by norm_num, fun h => by have := Nat.le_of_dvd (by norm_num) h; omega, ?_⟩
      simp only [K]
      push_cast
      rw [mul_pow, ← pow_mul]
      ring
    have bj : o p r (coeff N ((c p fq) ^ K' * Ψ ^ 2)) := by
      rw [← σ p hp.pos fq K', coeff_mul]
      refine Y hp _ _ fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [l]
      by_cases h1 : p ∣ x.1
      · rw [if_pos h1]
        have aσ : N = p * (D * K') := by simp only [N, aκ]; ring
        have h2 : p ∣ x.2 := (Nat.dvd_add_right h1).mp (by rw [hx, aσ]; exact dvd_mul_right p _)
        rcases h2 with ⟨t, ht⟩
        by_cases ht0 : t = 0
        · rw [ht, ht0, mul_zero]
          have h0 : coeff 0 (Ψ ^ 2) = 0 :=
            β (by rw [← coeff_zero_eq_constantCoeff]; simp [Ψ]) 2 0 (by omega)
          rw [h0, mul_zero]
          exact ξ p r hp
        · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
          rw [ht]
          have bs : o p (padicValNat p t + 1) (coeff (p * t) (Ψ ^ 2)) :=
            ñ A B hp hp5 ht1
          set s := padicValNat p t
          by_cases hsr : r - 1 ≤ s
          · have bô : o p 0 (coeff (x.1 / p) (fq ^ K')) := by
              have : coeff (x.1 / p) (fq ^ K') = ((coeff (x.1 / p) (f ^ K') : ℤ) : ℚ) := by
                simp only [fq, ← map_pow, coeff_map]; rfl
              rw [this]; exact α p hp _
            have ε := γ hp bô bs
            exact G (by omega) ε
          · have hs_lt : s < r - 1 := by omega
            have bu : x.1 / p = D * K' - t := by
              rcases h1 with ⟨a, ha⟩
              rw [ha, Nat.mul_div_cancel_left a hp.pos]
              have ε : p * (a + t) = p * (D * K') := by
                rw [mul_add, ← ha, ← ht, hx, aσ]
              have := Nat.eq_of_mul_eq_mul_left hp.pos ε
              omega
            have bθ : 1 ≤ x.1 / p := by
              rw [bu]
              by_contra h0
              have hle : D * K' ≤ t := by omega
              have hlt : t ≤ D * K' := by
                have : p * t ≤ p * (D * K') := by omega
                exact Nat.le_of_mul_le_mul_left this hp.pos
              have heq : t = D * K' := le_antisymm hlt hle
              have aμ : p ^ (r - 1) ∣ t := by
                rw [heq]; exact dvd_mul_of_dvd_right (dvd_mul_left (p ^ (r - 1)) m) D
              have hge : r - 1 ≤ s := (padicValNat_dvd_iff_le ht0).mp aμ
              omega
            have hval_x1 : padicValNat p (x.1 / p) ≤ s := by
              by_contra hgt
              have hge : s + 1 ≤ padicValNat p (x.1 / p) := by omega
              have aR : p ^ (s + 1) ∣ x.1 / p :=
                (padicValNat_dvd_iff_le (by omega)).mpr hge
              have bd : p ^ (s + 1) ∣ D * K' := by
                have hle : s + 1 ≤ r - 1 := by omega
                have aö : p ^ (s + 1) ∣ p ^ (r - 1) := pow_dvd_pow p hle
                exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right aö m) D
              have bz : x.1 / p + t = D * K' := by omega
              have aμ : p ^ (s + 1) ∣ t :=
                (Nat.dvd_add_right aR).mp (by rw [bz]; exact bd)
              have hle_s : s + 1 ≤ s := (padicValNat_dvd_iff_le ht0).mp aμ
              omega
            have bσ := ω hp f K' (x.1 / p) bθ (r - 1)
              (dvd_mul_left (p ^ (r - 1)) m)
            have ε := γ hp bσ bs
            exact G (by omega) ε
      · rw [if_neg h1, zero_mul]
        exact ξ p r hp
    have ε := γ hp hK2 bj
    exact G (by omega) ε
  -- Evaluate j ≥ 3 terms all have pDiv p (3 * r)!
  have aâ : ∀ k : ℕ, o p 0 (coeff k Ψ) := by
    intro k
    simp only [Ψ, coeff_mk]
    split_ifs with h
    · exact ξ p 0 hp
    · push_neg at h
      refine ⟨q (k - 1), k, h.1, h.2, by simp⟩
  have ar : ∀ (j k : ℕ), o p 0 (coeff k (Ψ ^ j)) := by
    intro j
    induction j with
    | zero =>
      intro k
      rw [pow_zero, coeff_one]
      split_ifs
      · exact α p hp 1
      · exact ξ p 0 hp
    | succ j ih =>
      intro k
      rw [pow_succ, coeff_mul]
      refine Y hp _ _ fun x _ => ?_
      simpa using γ hp (ih x.1) (aâ x.2)
  have aH : ∀ j ∈ Finset.range (N + 1), 3 ≤ j →
      o p (3 * r)
        ((((K : ℚ) ^ j) / (j.factorial : ℚ)) *
          coeff N ((c p fq) ^ K' * Ψ ^ j)) := by
    intro j _ hj
    have aD : o p 0 (coeff N ((c p fq) ^ K' * Ψ ^ j)) := by
      rw [← σ p hp.pos fq K', coeff_mul]
      refine Y hp _ _ fun x _ => ?_
      rw [l]
      have h1 : o p 0 (if p ∣ x.1 then coeff (x.1 / p) (fq ^ K') else 0) := by
        split_ifs
        · have : coeff (x.1 / p) (fq ^ K') = ((coeff (x.1 / p) (f ^ K') : ℤ) : ℚ) := by
            simp only [fq, ← map_pow, coeff_map]; rfl
          rw [this]; exact α p hp _
        · exact ξ p 0 hp
      simpa using γ hp h1 (ar j x.2)
    have bμ := φ hp hp5 hr hj m
    have bx : (K : ℚ) = (m : ℚ) * (p : ℚ) ^ r := by simp [K]
    rw [bx]
    simpa using γ hp bμ aD
  -- Combine all j = 0, 1, 2, ≥ 3!
  have hN_ge3 : 3 ≤ N := by
    have h1 : 1 * (1 * 5) ≤ D * (m * p ^ r) := by
      have hp1 : 5 ≤ p ^ r := le_trans hp5 (Nat.le_self_pow (by omega) p)
      exact Nat.mul_le_mul hD (Nat.mul_le_mul hm hp1)
    dsimp only [N, K]
    omega
  have bδ : ((coeff (D * K) (f ^ K) - coeff (D * K') (f ^ K') : ℤ) : ℚ) =
      ∑ j ∈ Finset.Icc 2 N,
        (((K : ℚ) ^ j) / (j.factorial : ℚ)) *
          coeff N ((c p fq) ^ K' * Ψ ^ j) := by
    have bA : coeff N U = ((coeff (D * K) (f ^ K) : ℤ) : ℚ) := by
      simp only [U, N, fq, ← map_pow, coeff_map]; rfl
    have bρ : Finset.range (N + 1) = insert 0 (insert 1 (Finset.Icc 2 N)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [bA, bρ, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      bL, aφ] at aw
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
      mul_zero, zero_add] at aw
    push_cast
    linarith
  have aχ : o p (3 * r)
      ((coeff (D * K) (f ^ K) - coeff (D * K') (f ^ K') : ℤ) : ℚ) := by
    rw [bδ]
    refine Y hp _ _ fun j hj => ?_
    have hj_b := Finset.mem_Icc.mp hj
    by_cases hj2 : j = 2
    · subst hj2; exact bF
    · exact aH j (Finset.mem_range.mpr (by omega)) (by omega)
  exact aq hp _ aχ

/-! ### Part 5: Large Schröder Series & Elementary Lagrange Inversion -/

private lemma ζ :
    (1 - X : PowerSeries ℚ) * mk (1 : ℕ → ℚ) = 1 := by
  ext j
  rw [sub_mul, one_mul, map_sub, coeff_one]
  cases j with
  | zero => simp
  | succ j' => simp [coeff_succ_X_mul]

private lemma â (m k : ℕ) :
    coeff k ((mk (1 : ℕ → ℚ)) ^ (m + 1)) = ((k + m).choose m : ℚ) := by
  induction m generalizing k with
  | zero =>
    simp
  | succ m ih =>
    induction k with
    | zero =>
      rw [coeff_zero_eq_constantCoeff, map_pow]
      simp
    | succ k ihk =>
      have ε : (1 - X : PowerSeries ℚ) * (mk (1 : ℕ → ℚ)) ^ (m + 2) =
          (mk (1 : ℕ → ℚ)) ^ (m + 1) := by
        rw [pow_succ', ← mul_assoc, ζ, one_mul]
      have aδ := congrArg (coeff (k + 1)) ε
      rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul] at aδ
      have bk : coeff (k + 1) ((mk (1 : ℕ → ℚ)) ^ (m + 2)) =
          coeff k ((mk (1 : ℕ → ℚ)) ^ (m + 2)) +
          coeff (k + 1) ((mk (1 : ℕ → ℚ)) ^ (m + 1)) := by
        linarith
      rw [bk, ihk, ih]
      have hch : (k + 1 + (m + 1)).choose (m + 1) = (k + (m + 1)).choose (m + 1) + (k + 1 + m).choose m := by
        rw [show k + 1 + (m + 1) = (k + m + 1) + 1 by omega,
            show k + (m + 1) = k + m + 1 by omega,
            show k + 1 + m = k + m + 1 by omega,
            Nat.choose_succ_succ]
        ring
      exact_mod_cast hch.symm

private lemma η (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), ((k.choose j * (k + j).choose j : ℕ) : ℚ) / (j + 1)) =
    ∑ j ∈ Finset.range (k + 1), (catalan j : ℚ) * (((k + j).choose (2 * j) : ℕ) : ℚ) := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have bX : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have cξ : ((j : ℚ) + 1) ≠ 0 := by positivity
  rw [div_eq_iff cξ]
  have aê : k.choose j * (k + j).choose j = catalan j * (k + j).choose (2 * j) * (j + 1) := by
    have hcb : (j + 1) * catalan j = (2 * j).choose j := by
      simpa [Nat.centralBinom] using succ_mul_catalan_eq_centralBinom j
    have hcm : (k + j).choose (2 * j) * (2 * j).choose j = (k + j).choose j * (k + j - j).choose (2 * j - j) :=
      Nat.choose_mul (by omega)
    rw [show k + j - j = k by omega, show 2 * j - j = j by omega] at hcm
    calc k.choose j * (k + j).choose j
        = (k + j).choose j * k.choose j := by ring
      _ = (k + j).choose (2 * j) * (2 * j).choose j := hcm.symm
      _ = (k + j).choose (2 * j) * ((j + 1) * catalan j) := by rw [← hcb]
      _ = catalan j * (k + j).choose (2 * j) * (j + 1) := by ring
  exact_mod_cast aê

private def θ : PowerSeries ℤ :=
  mk fun k =>
    ∑ j ∈ Finset.range (k + 1), (catalan j : ℤ) * (((k + j).choose (2 * j) : ℕ) : ℤ)

private lemma à (S : PowerSeries ℚ)
    (hS : S = mk fun k =>
      ∑ j ∈ Finset.range (k + 1), ((k.choose j * (k + j).choose j : ℕ) : ℚ) / (j + 1)) :
    S = map (Int.castRingHom ℚ) θ := by
  ext k
  rw [hS, coeff_mk, coeff_map, θ, coeff_mk]
  rw [η]
  simp only [map_sum, map_mul, eq_intCast, Int.cast_natCast]

private lemma v (d k : ℕ) (g : PowerSeries ℚ) :
    coeff k (X ^ d * g) =
      if d ≤ k then coeff (k - d) g else 0 := by
  by_cases h : d ≤ k
  · rw [if_pos h]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [coeff_X_pow_mul, Nat.add_sub_cancel]
  · rw [if_neg h, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_X_pow, if_neg (by omega), zero_mul]

private lemma ab (S : PowerSeries ℚ)
    (hS : S = mk fun k =>
      ∑ j ∈ Finset.range (k + 1), ((k.choose j * (k + j).choose j : ℕ) : ℚ) / (j + 1)) :
    X * S ^ 2 - (1 - X) * S + 1 = 0 := by
  suffices h : (1 - X) * S = 1 + X * S ^ 2 by
    linear_combination -h
  ext N
  let T : PowerSeries ℚ :=
    ∑ j ∈ Finset.range (N + 1),
      C (catalan j : ℚ) * (X ^ j * (mk (1 : ℕ → ℚ)) ^ (2 * j + 1))
  have hST : ∀ k ≤ N, coeff k S = coeff k T := by
    intro k hk
    rw [hS, coeff_mk, η]
    simp only [T, map_sum, coeff_C_mul, v]
    have aθ : Finset.range (N + 1) = Finset.range (k + 1) ∪ Finset.Ico (k + 1) (N + 1) := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have bü : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) (N + 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    rw [aθ, Finset.sum_union bü]
    have cn : ∑ j ∈ Finset.Ico (k + 1) (N + 1),
        (catalan j : ℚ) * (if j ≤ k then coeff (k - j) ((mk 1) ^ (2 * j + 1)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have := (Finset.mem_Ico.mp hj).1
      rw [if_neg (by omega), mul_zero]
    rw [cn, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have bX : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [if_pos bX, â, show k - j + 2 * j = k + j by omega]
  have bt : coeff N ((1 - X) * S) =
      coeff N ((1 - X) * T) := by
    rw [sub_mul, one_mul, map_sub, sub_mul, one_mul, map_sub, hST N le_rfl]
    cases N with
    | zero => simp
    | succ N' => simp [coeff_succ_X_mul, hST N' (by omega)]
  have aô : coeff N (1 + X * S ^ 2) =
      coeff N (1 + X * T ^ 2) := by
    rw [map_add, map_add]
    congr 1
    cases N with
    | zero => simp
    | succ N' =>
      rw [coeff_succ_X_mul, coeff_succ_X_mul, sq, sq,
        coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [hST x.1 (by omega), hST x.2 (by omega)]
  rw [bt, aô]
  -- Simplify (1 - X) * T
  have bG : (1 - X) * T =
      1 + ∑ m ∈ Finset.range N,
        C (catalan (m + 1) : ℚ) *
          (X ^ (m + 1) * (mk (1 : ℕ → ℚ)) ^ (2 * m + 2)) := by
    rw [Finset.mul_sum]
    have af : ∀ j, (1 - X : PowerSeries ℚ) *
        (C (catalan j : ℚ) * (X ^ j * (mk (1 : ℕ → ℚ)) ^ (2 * j + 1))) =
        C (catalan j : ℚ) * (X ^ j * (mk (1 : ℕ → ℚ)) ^ (2 * j)) := by
      intro j
      calc (1 - X : PowerSeries ℚ) *
            (C (catalan j : ℚ) * (X ^ j * (mk (1 : ℕ → ℚ)) ^ (2 * j + 1)))
          = C (catalan j : ℚ) * X ^ j *
            ((1 - X) * mk (1 : ℕ → ℚ)) * (mk (1 : ℕ → ℚ)) ^ (2 * j) := by
              rw [pow_succ']; ring
        _ = C (catalan j : ℚ) * (X ^ j * (mk (1 : ℕ → ℚ)) ^ (2 * j)) := by
              rw [ζ, mul_one]; ring
    simp_rw [af]
    rw [Finset.sum_range_succ']
    simp only [catalan_zero, Nat.cast_one, map_one, pow_zero, mul_one, mul_zero]
    rw [add_comm]
    congr 1
  rw [bG, map_add, map_add]
  congr 1
  -- Expand X * T^2 and take coeff N
  have cr : X * T ^ 2 =
      ∑ j1 ∈ Finset.range (N + 1), ∑ j2 ∈ Finset.range (N + 1),
        C ((catalan j1 * catalan j2 : ℕ) : ℚ) *
          (X ^ (j1 + j2 + 1) * (mk (1 : ℕ → ℚ)) ^ (2 * (j1 + j2) + 2)) := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j1 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j2 _ => ?_
    push_cast
    rw [map_mul]
    have cm : (X : PowerSeries ℚ) * X ^ j1 * X ^ j2 =
        X ^ (j1 + j2 + 1) := by
      rw [pow_succ, pow_add]; ring
    have cl : (mk (1 : ℕ → ℚ)) ^ (2 * j1 + 1) * (mk (1 : ℕ → ℚ)) ^ (2 * j2 + 1) =
        (mk (1 : ℕ → ℚ)) ^ (2 * (j1 + j2) + 2) := by
      rw [← pow_add]; congr 1; omega
    calc X *
          (C (catalan j1 : ℚ) * (X ^ j1 * (mk 1) ^ (2 * j1 + 1)) *
            (C (catalan j2 : ℚ) * (X ^ j2 * (mk 1) ^ (2 * j2 + 1))))
        = C (catalan j1 : ℚ) * C (catalan j2 : ℚ) *
          ((X * X ^ j1 * X ^ j2) *
            ((mk 1) ^ (2 * j1 + 1) * (mk 1) ^ (2 * j2 + 1))) := by ring
      _ = C (catalan j1 : ℚ) * C (catalan j2 : ℚ) *
          (X ^ (j1 + j2 + 1) * (mk 1) ^ (2 * (j1 + j2) + 2)) := by
            rw [cm, cl]
  rw [cr]
  simp only [map_sum, coeff_C_mul]
  -- Group double sum by m = j1 + j2 < N (terms with j1 + j2 ≥ N vanish since X^(j1+j2+1) has deg > N)
  have bφ : (∑ j1 ∈ Finset.range (N + 1), ∑ j2 ∈ Finset.range (N + 1),
      ((catalan j1 * catalan j2 : ℕ) : ℚ) *
        coeff N (X ^ (j1 + j2 + 1) * (mk (1 : ℕ → ℚ)) ^ (2 * (j1 + j2) + 2))) =
      ∑ m ∈ Finset.range N, (catalan (m + 1) : ℚ) *
        coeff N (X ^ (m + 1) * (mk (1 : ℕ → ℚ)) ^ (2 * m + 2)) := by
    rw [← Finset.sum_product']
    have é : ∑ x ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)),
        ((catalan x.1 * catalan x.2 : ℕ) : ℚ) *
          coeff N (X ^ (x.1 + x.2 + 1) * (mk (1 : ℕ → ℚ)) ^ (2 * (x.1 + x.2) + 2)) =
        ∑ x ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun x => x.1 + x.2 < N),
        ((catalan x.1 * catalan x.2 : ℕ) : ℚ) *
          coeff N (X ^ (x.1 + x.2 + 1) * (mk (1 : ℕ → ℚ)) ^ (2 * (x.1 + x.2) + 2)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx ap => ?_
      have hge : N ≤ x.1 + x.2 := by
        simp only [Finset.mem_filter, not_and, not_lt] at ap
        exact ap hx
      rw [v, if_neg (by omega), mul_zero]
    rw [é]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 + x.2) (t := Finset.range N)
      (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmN : m < N := Finset.mem_range.mp hm
    have aε : ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun x => x.1 + x.2 < N)).filter
        (fun x => x.1 + x.2 = m) = Finset.HasAntidiagonal.antidiagonal m := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
      omega
    rw [aε]
    have aα : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m,
        ((catalan x.1 * catalan x.2 : ℕ) : ℚ) *
          coeff N (X ^ (x.1 + x.2 + 1) * (mk (1 : ℕ → ℚ)) ^ (2 * (x.1 + x.2) + 2)) =
        (∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, ((catalan x.1 * catalan x.2 : ℕ) : ℚ)) *
          coeff N (X ^ (m + 1) * (mk (1 : ℕ → ℚ)) ^ (2 * m + 2)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
    rw [aα, catalan_succ' m]
    push_cast
    rfl
  exact bφ.symm

private lemma δ (F : PowerSeries ℚ) (hF0 : coeff 0 F = 0) :
    ∀ j k, k < j → coeff k (F ^ j) = 0 := by
  intro j
  induction j with
  | zero => intro k hk; omega
  | succ j ih =>
    intro k hk
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, hF0, mul_zero]
    · rw [ih x.1 (by omega), zero_mul]

private lemma è (S : PowerSeries ℚ)
    (al : X * S ^ 2 - (1 - X) * S + 1 = 0)
    (k m : ℕ) (hm : 1 ≤ m) :
    ((k + m : ℕ) : ℚ) * coeff k (S ^ m) =
      (m : ℚ) * coeff k (((1 + X) * mk (1 : ℕ → ℚ)) ^ (k + m)) := by
  set n := k + m
  have hn : 1 ≤ n := by omega
  let P : PowerSeries ℚ := (1 + X) * mk (1 : ℕ → ℚ)
  let F : PowerSeries ℚ := X * (1 - X) * mk (fun j => (-1 : ℚ) ^ j)
  let U : PowerSeries ℚ := X * S
  have bω : (1 - X) * P = 1 + X := by
    calc (1 - X) * P
        = (1 + X) * ((1 - X) * mk (1 : ℕ → ℚ)) := by
            simp only [P]; ring
      _ = 1 + X := by rw [ζ, mul_one]
  have aQ : (1 + X : PowerSeries ℚ) * mk (fun j => (-1 : ℚ) ^ j) = 1 := by
    ext j
    rw [add_mul, one_mul, map_add, coeff_one]
    cases j with
    | zero => simp
    | succ j' =>
      simp [coeff_succ_X_mul, pow_succ]
  have aS : (1 + X) * F = X * (1 - X) := by
    calc (1 + X) * F
        = X * (1 - X) *
          ((1 + X) * mk (fun j => (-1 : ℚ) ^ j)) := by
            simp only [F]; ring
      _ = X * (1 - X) := by rw [aQ, mul_one]
  have hFP : F * P = X := by
    have bà : IsUnit ((1 + X) * (1 - X) : PowerSeries ℚ) :=
      isUnit_iff_constantCoeff.mpr (by simp)
    refine bà.mul_left_cancel ?_
    calc (1 + X) * (1 - X) * (F * P)
        = ((1 + X) * F) * ((1 - X) * P) := by ring
      _ = (X * (1 - X)) * (1 + X) := by rw [aS, bω]
      _ = (1 + X) * (1 - X) * X := by ring
  have hF0 : coeff 0 F = 0 := by
    simp [F, coeff_zero_eq_constantCoeff]
  have bv : U ^ 2 - U + X * U + X = 0 := by
    calc U ^ 2 - U + X * U + X
        = X * (X * S ^ 2 - (1 - X) * S + 1) := by
            simp only [U]; ring
      _ = 0 := by rw [al, mul_zero]
  -- Truncated evaluation eval A = ∑_{j ≤ n} (coeff j A) * F^j
  let ev : PowerSeries ℚ → PowerSeries ℚ := fun A =>
    ∑ j ∈ Finset.range (n + 1), C (coeff j A) * F ^ j
  have aG : ∀ A B, ev (A + B) = ev A + ev B := by
    intro A B
    simp only [ev, map_add, add_mul, Finset.sum_add_distrib]
  have bl : ∀ A B, ev (A - B) = ev A - ev B := by
    intro A B
    simp only [ev, map_sub, sub_mul, Finset.sum_sub_distrib]
  have aX : ev 0 = 0 := by simp [ev]
  have be : ev X = F := by
    simp only [ev]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro j _ hj1
      rw [coeff_X, if_neg hj1, map_zero, zero_mul]
    · intro h1; simp only [Finset.mem_range] at h1; omega
  have an : ∀ A B j, j ≤ n → coeff j (ev (A * B)) = coeff j (ev A * ev B) := by
    intro A B j hj
    have bt : coeff j (ev (A * B)) =
        ∑ r ∈ Finset.range (n + 1), ∑ x ∈ Finset.HasAntidiagonal.antidiagonal r,
          (coeff x.1 A * coeff x.2 B) * coeff j (F ^ r) := by
      simp only [ev, map_sum, coeff_C_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [coeff_mul, Finset.sum_mul]
    have aô : coeff j (ev A * ev B) =
        ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          (coeff a A * coeff b B) * coeff j (F ^ (a + b)) := by
      have cμ : ev A * ev B =
          ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
            C (coeff a A * coeff b B) * F ^ (a + b) := by
        simp only [ev]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_mul, pow_add]; ring
      rw [cμ]
      simp only [map_sum, coeff_C_mul]
    rw [bt, aô, ← Finset.sum_product']
    have é : ∑ x ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)),
        (coeff x.1 A * coeff x.2 B) * coeff j (F ^ (x.1 + x.2)) =
        ∑ x ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun x => x.1 + x.2 ≤ n),
        (coeff x.1 A * coeff x.2 B) * coeff j (F ^ (x.1 + x.2)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx ap => ?_
      have hgt : n < x.1 + x.2 := by
        simp only [Finset.mem_filter, not_and, not_le] at ap
        exact ap hx
      rw [δ F hF0 (x.1 + x.2) j (by omega), mul_zero]
    rw [é, ← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 + x.2)
      (t := Finset.range (n + 1)) (fun x hx => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hx).2; omega))]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have aε : ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun x => x.1 + x.2 ≤ n)).filter
        (fun x => x.1 + x.2 = r) = Finset.HasAntidiagonal.antidiagonal r := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
      omega
    rw [aε]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
  -- Prove coeff j (ev U) = coeff j X for all j ≤ n
  let V : PowerSeries ℚ := ev U
  have bξ : ∀ j ≤ n, coeff j (V ^ 2 - V + F * V + F) = 0 := by
    intro j hj
    have h0 : coeff j (ev (U ^ 2 - U + X * U + X)) = 0 := by
      rw [bv, aX, map_zero]
    rw [aG, aG, bl, be, map_add, map_add, map_sub] at h0
    rw [sq, an U U j hj, an X U j hj, be] at h0
    rw [map_add, map_add, map_sub, sq]
    exact h0
  have bc : X ^ 2 - X + F * X + F = 0 := by
    have h := aS
    linear_combination h
  have aF : ∀ j ≤ n, coeff j ((V - X) * (V + X - 1 + F)) = 0 := by
    intro j hj
    have cκ : (V - X) * (V + X - 1 + F) =
        (V ^ 2 - V + F * V + F) - (X ^ 2 - X + F * X + F) := by ring
    rw [cκ, bc, sub_zero]
    exact bξ j hj
  have hW0 : coeff 0 (V + X - 1 + F) = -1 := by
    have hV0 : coeff 0 V = 0 := by
      simp only [V, ev, map_sum, coeff_C_mul]
      refine Finset.sum_eq_zero fun j _ => ?_
      cases j with
      | zero => simp [U, coeff_zero_eq_constantCoeff]
      | succ j' => rw [δ F hF0 (j' + 1) 0 (by omega), mul_zero]
    rw [map_add, map_sub, map_add, hV0, hF0, coeff_X, if_neg (by omega), coeff_one, if_pos rfl]
    ring
  have aE : ∀ j ≤ n, coeff j (V - X) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have h0 := aF j hj
      rw [coeff_mul] at h0
      rw [Finset.sum_eq_single (j, 0)] at h0
      · rw [hW0] at h0; linarith
      · intro x hx hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have hx1 : x.1 < j := by
          rcases x with ⟨a, b⟩
          simp only [ne_eq, Prod.mk.injEq] at hne
          omega
        rw [ih x.1 hx1 (by omega), zero_mul]
      · intro cθ
        exfalso; apply cθ
        rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
  -- Lift V ≡ X (mod X^(n+1)) to ev (U^m) ≡ X^m (mod X^(n+1))
  have aj : ∀ A1 A2 B1 B2 : PowerSeries ℚ,
      (∀ j ≤ n, coeff j A1 = coeff j A2) →
      (∀ j ≤ n, coeff j B1 = coeff j B2) →
      ∀ j ≤ n, coeff j (A1 * B1) = coeff j (A2 * B2) := by
    intro A1 A2 B1 B2 hA hB j hj
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [hA x.1 (by omega), hB x.2 (by omega)]
  have bB : ∀ t : ℕ, 1 ≤ t → ∀ j ≤ n, coeff j (ev (U ^ t)) = coeff j (X ^ t) := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      cases t with
      | zero =>
        intro j hj
        have := aE j hj
        rw [map_sub] at this
        simpa [V] using sub_eq_zero.mp this
      | succ t' =>
        intro j hj
        rw [pow_succ, an _ _ j hj]
        have h1 := ih (by omega)
        have h2 : ∀ i ≤ n, coeff i (ev U) = coeff i X := by
          intro i hi
          have := aE i hi
          rw [map_sub] at this
          exact sub_eq_zero.mp this
        rw [pow_succ]
        exact aj _ _ _ _ h1 h2 j hj
  -- Compute coeff n (ev (U^m) * F' * P^(n+1)) two ways!
  have bT : derivative ℚ F * P + F * derivative ℚ P = 1 := by
    have h := congrArg (derivative ℚ) hFP
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_X] at h
    linear_combination h
  have bν : derivative ℚ F * P ^ 2 = P - X * derivative ℚ P := by
    calc derivative ℚ F * P ^ 2
        = (derivative ℚ F * P + F * derivative ℚ P) * P -
          (F * P) * derivative ℚ P := by ring
      _ = 1 * P - X * derivative ℚ P := by rw [bT, hFP]
      _ = P - X * derivative ℚ P := by ring
  -- Way 1: ev (U^m) ≡ X^m (mod X^(n+1))
  have co : coeff n (ev (U ^ m) * (derivative ℚ F * P ^ (n + 1))) =
      coeff n (X ^ m * (derivative ℚ F * P ^ (n + 1))) :=
    aj _ _ _ _ (bB m hm) (fun _ _ => rfl) n le_rfl
  -- Evaluate Way 1: n * coeff n (X^m * F' * P^(n+1)) = m * coeff k (P^n)
  have aJ : (n : ℚ) * coeff n (X ^ m * (derivative ℚ F * P ^ (n + 1))) =
      (m : ℚ) * coeff k (P ^ n) := by
    have aC : X ^ m * (derivative ℚ F * P ^ (n + 1)) =
        X ^ m * P ^ n - X ^ (m + 1) * (derivative ℚ P * P ^ (n - 1)) := by
      have aω : P ^ (n + 1) = P ^ 2 * P ^ (n - 1) := by
        rw [← pow_add]; congr 1; omega
      have hPn : P ^ n = P * P ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      calc X ^ m * (derivative ℚ F * P ^ (n + 1))
          = X ^ m * (derivative ℚ F * P ^ 2) * P ^ (n - 1) := by
              rw [aω]; ring
        _ = X ^ m * (P - X * derivative ℚ P) * P ^ (n - 1) := by
              rw [bν]
        _ = X ^ m * (P * P ^ (n - 1)) -
            (X ^ m * X) * (derivative ℚ P * P ^ (n - 1)) := by ring
        _ = X ^ m * P ^ n -
            X ^ (m + 1) * (derivative ℚ P * P ^ (n - 1)) := by
              rw [← hPn, ← pow_succ]
    rw [aC, map_sub]
    -- Use derivative (X^(m+1) * P^n) = (m+1) * X^m * P^n + n * X^(m+1) * P^(n-1) * P'
    have ao : derivative ℚ (X ^ (m + 1) * P ^ n) =
        C ((m + 1 : ℕ) : ℚ) * (X ^ m * P ^ n) +
        C (n : ℚ) * (X ^ (m + 1) * (derivative ℚ P * P ^ (n - 1))) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have hdX : derivative ℚ (X ^ (m + 1) : PowerSeries ℚ) =
          C ((m + 1 : ℕ) : ℚ) * X ^ m := by
        rw [derivative_pow, derivative_X, mul_one, Nat.add_sub_cancel]
        simp only [map_natCast]
      have hdP : derivative ℚ (P ^ n) =
          C (n : ℚ) * (P ^ (n - 1) * derivative ℚ P) := by
        rw [derivative_pow]
        simp only [map_natCast]; ring
      rw [hdX, hdP]; ring
    have κ := congrArg (coeff n) ao
    rw [coeff_derivative, map_add, coeff_C_mul, coeff_C_mul] at κ
    have hc1 : coeff (n + 1) (X ^ (m + 1) * P ^ n) = coeff k (P ^ n) := by
      rw [show n + 1 = k + (m + 1) by omega, coeff_X_pow_mul]
    have hc2 : coeff n (X ^ m * P ^ n) = coeff k (P ^ n) := by
      rw [show n = k + m by omega, coeff_X_pow_mul]
    rw [hc1, hc2] at κ
    rw [hc2]
    push_cast at κ ⊢
    linear_combination κ
  -- Way 2: expand ev (U^m) = ∑_{i ≤ n} coeff i (U^m) * F^i
  have ca : coeff n (ev (U ^ m) * (derivative ℚ F * P ^ (n + 1))) =
      coeff k (S ^ m) := by
    simp only [ev, Finset.sum_mul, map_sum]
    have af : ∀ i ∈ Finset.range (n + 1),
        coeff n (C (coeff i (U ^ m)) * F ^ i *
          (derivative ℚ F * P ^ (n + 1))) =
        if i = n then coeff n (U ^ m) else 0 := by
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_assoc, coeff_C_mul]
      by_cases heq : i = n
      · subst heq
        rw [if_pos rfl]
        have aC : F ^ n * (derivative ℚ F * P ^ (n + 1)) =
            X ^ n * (1 - F * derivative ℚ P) := by
          have aω : P ^ (n + 1) = P ^ n * P := pow_succ P n
          calc F ^ n * (derivative ℚ F * P ^ (n + 1))
              = (F * P) ^ n * (derivative ℚ F * P) := by
                  rw [aω, mul_pow F P]; ring
            _ = X ^ n * (1 - F * derivative ℚ P) := by
                  rw [hFP]; linear_combination X ^ n * bT
        rw [aC, v, if_pos le_rfl, Nat.sub_self, map_sub,
          coeff_zero_eq_constantCoeff, map_one, map_mul,
          ← coeff_zero_eq_constantCoeff, hF0, zero_mul, sub_zero, mul_one]
      · rw [if_neg heq]
        have hilt : i < n := by omega
        have aC : F ^ i * (derivative ℚ F * P ^ (n + 1)) =
            X ^ i * P ^ (n - i) -
            X ^ (i + 1) * (derivative ℚ P * P ^ (n - 1 - i)) := by
          have aω : P ^ (n + 1) = P ^ i * P ^ 2 * P ^ (n - 1 - i) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          have cν : P ^ (n - i) = P * P ^ (n - 1 - i) := by
            rw [← pow_succ']; congr 1; omega
          calc F ^ i * (derivative ℚ F * P ^ (n + 1))
              = (F * P) ^ i * (derivative ℚ F * P ^ 2) * P ^ (n - 1 - i) := by
                  rw [aω, mul_pow F P]; ring
            _ = X ^ i * (P - X * derivative ℚ P) * P ^ (n - 1 - i) := by
                  rw [hFP, bν]
            _ = X ^ i * (P * P ^ (n - 1 - i)) -
                (X ^ i * X) * (derivative ℚ P * P ^ (n - 1 - i)) := by ring
            _ = X ^ i * P ^ (n - i) -
                X ^ (i + 1) * (derivative ℚ P * P ^ (n - 1 - i)) := by
                  rw [← cν, ← pow_succ]
        have aξ : coeff n (F ^ i * (derivative ℚ F * P ^ (n + 1))) = 0 := by
          rw [aC, map_sub]
          have ao : derivative ℚ (X ^ (i + 1) * P ^ (n - i)) =
              C ((i + 1 : ℕ) : ℚ) * (X ^ i * P ^ (n - i)) +
              C ((n - i : ℕ) : ℚ) * (X ^ (i + 1) * (derivative ℚ P * P ^ (n - 1 - i))) := by
            rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
            have hdX : derivative ℚ (X ^ (i + 1) : PowerSeries ℚ) =
                C ((i + 1 : ℕ) : ℚ) * X ^ i := by
              rw [derivative_pow, derivative_X, mul_one, Nat.add_sub_cancel]
              simp only [map_natCast]
            have hdP : derivative ℚ (P ^ (n - i)) =
                C ((n - i : ℕ) : ℚ) * (P ^ (n - 1 - i) * derivative ℚ P) := by
              rw [derivative_pow, show n - i - 1 = n - 1 - i by omega]
              simp only [map_natCast]; ring
            rw [hdX, hdP]; ring
          have κ := congrArg (coeff n) ao
          rw [coeff_derivative, map_add, coeff_C_mul, coeff_C_mul] at κ
          have hc1 : coeff (n + 1) (X ^ (i + 1) * P ^ (n - i)) =
              coeff (n - i) (P ^ (n - i)) := by
            rw [v, if_pos (by omega), show n + 1 - (i + 1) = n - i by omega]
          have hc2 : coeff n (X ^ i * P ^ (n - i)) =
              coeff (n - i) (P ^ (n - i)) := by
            rw [v, if_pos (by omega)]
          rw [hc1, hc2] at κ
          have bζ : ((n - i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have ai : ((n - i : ℕ) : ℚ) = (n : ℚ) - (i : ℚ) := Nat.cast_sub (by omega)
          have aP : ((n - i : ℕ) : ℚ) *
              (coeff n (X ^ i * P ^ (n - i)) -
                coeff n (X ^ (i + 1) * (derivative ℚ P * P ^ (n - 1 - i)))) = 0 := by
            rw [hc2, ai]
            rw [ai] at κ
            push_cast at κ
            linear_combination κ
          exact (mul_eq_zero.mp aP).resolve_left bζ
        rw [aξ, mul_zero]
    rw [Finset.sum_congr rfl af, Finset.sum_ite_eq' (Finset.range (n + 1)) n,
      if_pos (Finset.mem_range.mpr (by omega))]
    simp only [U, mul_pow]
    rw [show n = k + m by omega, coeff_X_pow_mul]
  rw [← ca, co]
  exact aJ

private lemma ä :
    let f : PowerSeries ℤ := ((1 + X) * mk 1) ^ 3
    derivative ℚ (map (Int.castRingHom ℚ) f) * (1 - X ^ 2) =
      map (Int.castRingHom ℚ) f *
      (C ((3 : ℤ) - (-3 : ℤ) : ℚ) - C ((-3 : ℤ) + (3 : ℤ) : ℚ) * X) := by
  intro f
  let f1 : PowerSeries ℤ := (1 + X) * mk 1
  set fq1 := map (Int.castRingHom ℚ) f1
  have bβ : (1 - X : PowerSeries ℚ) * fq1 = 1 + X := by
    have hmk : map (Int.castRingHom ℚ) (mk (1 : ℕ → ℤ)) =
        mk (1 : ℕ → ℚ) := by ext j; simp
    simp only [fq1, f1, map_mul, map_add, map_one, map_X, hmk]
    calc (1 - X : PowerSeries ℚ) * ((1 + X) * mk (1 : ℕ → ℚ))
        = (1 + X) * ((1 - X) * mk (1 : ℕ → ℚ)) := by ring
      _ = 1 + X := by rw [ζ, mul_one]
  have hd1 : derivative ℚ fq1 * (1 - X ^ 2) = fq1 * 2 := by
    have ac := congrArg (derivative ℚ) bβ
    simp only [Derivation.leibniz, smul_eq_mul, map_sub, map_add, Derivation.map_one_eq_zero,
      derivative_X, zero_sub, mul_neg, mul_one, zero_add] at ac
    have ε := congrArg (· * (1 + X)) ac
    have h1 : ((1 - X) * derivative ℚ fq1 + -fq1) * (1 + X) =
        derivative ℚ fq1 * (1 - X ^ 2) - fq1 * (1 + X) := by ring
    rw [h1, one_mul] at ε
    have h3 := congrArg (· + fq1 * (1 + X)) ε
    simp only [sub_add_cancel] at h3
    calc derivative ℚ fq1 * (1 - X ^ 2)
        = (1 + X) + fq1 * (1 + X) := h3
      _ = (1 - X) * fq1 + fq1 * (1 + X) :=
          congrArg (· + fq1 * (1 + X)) bβ.symm
      _ = fq1 * 2 := by ring
  have hfq : map (Int.castRingHom ℚ) f = fq1 ^ 3 := by
    simp only [f, fq1, f1, map_pow]
  rw [hfq, derivative_pow]
  have hc : C ((3 : ℤ) - (-3 : ℤ) : ℚ) -
      C ((-3 : ℤ) + (3 : ℤ) : ℚ) * X = (6 : PowerSeries ℚ) := by
    have h1 : ((3 : ℤ) - (-3 : ℤ) : ℚ) = 6 := by norm_num
    have h2 : ((-3 : ℤ) + (3 : ℤ) : ℚ) = 0 := by norm_num
    rw [h1, h2, map_zero, zero_mul, sub_zero]
    exact map_ofNat C 6
  rw [hc]
  calc (((3 : ℕ) : PowerSeries ℚ) * fq1 ^ (3 - 1) * derivative ℚ fq1) * (1 - X ^ 2)
      = 3 * fq1 ^ 2 * (derivative ℚ fq1 * (1 - X ^ 2)) := by
          norm_num; ring
    _ = 3 * fq1 ^ 2 * (fq1 * 2) := by rw [hd1]
    _ = fq1 ^ 3 * 6 := by ring

/-! ### Part 6: Instantiation to OEIS A333482 -/

theorem aA :
    ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
      ∃ z : ℤ, OMA.S_oeis_a333482.a (n * p ^ r) - OMA.S_oeis_a333482.a (n * p ^ (r - 1)) =
        (p : ℚ) ^ (3 * r) * z := by
  intro p hp hp5 n r hn hr
  have al := ab OMA.S_oeis_a333482.S rfl
  have bP := à OMA.S_oeis_a333482.S rfl
  let f : PowerSeries ℤ := ((1 + X) * mk 1) ^ 3
  have hf0 : constantCoeff f = 1 := by simp [f]
  have aρ := ä
  have bD := τ (-3) 3 2 (by norm_num) p hp hp5 n r hn hr f hf0 aρ
  set K := n * p ^ r
  set K' := n * p ^ (r - 1)
  have bR : 1 ≤ K := Nat.mul_pos hn (pow_pos hp.pos r)
  have bg : 1 ≤ K' := Nat.mul_pos hn (pow_pos hp.pos (r - 1))
  have bN : map (Int.castRingHom ℚ) f =
      ((1 + X) * mk (1 : ℕ → ℚ)) ^ 3 := by
    have hmk : map (Int.castRingHom ℚ) (mk (1 : ℕ → ℤ)) =
        mk (1 : ℕ → ℚ) := by ext j; simp
    simp [f, hmk]
  have bW : ∀ N : ℕ, 1 ≤ N →
      3 * OMA.S_oeis_a333482.a N = ((coeff (2 * N) (f ^ N) : ℤ) : ℚ) := by
    intro N hN
    have h := è OMA.S_oeis_a333482.S al (2 * N) N hN
    have hNpos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
    have h3N : 2 * N + N = 3 * N := by omega
    have cζ : ((1 + X) * mk (1 : ℕ → ℚ)) ^ (3 * N) =
        (map (Int.castRingHom ℚ) f) ^ N := by
      rw [bN, ← pow_mul]
    rw [h3N, cζ, ← map_pow, coeff_map] at h
    simp only [OMA.S_oeis_a333482.a, eq_intCast] at h ⊢
    push_cast at h ⊢
    nlinarith
  have aT : ∀ N : ℕ, OMA.S_oeis_a333482.a N = ((coeff (2 * N) (θ ^ N) : ℤ) : ℚ) := by
    intro N
    simp only [OMA.S_oeis_a333482.a, bP, ← map_pow, coeff_map]
    rfl
  let d : ℤ := coeff (2 * K) (θ ^ K) -
      coeff (2 * K') (θ ^ K')
  have bU : OMA.S_oeis_a333482.a K - OMA.S_oeis_a333482.a K' = (d : ℚ) := by
    rw [aT K, aT K']; push_cast [d]; rfl
  have bè : (3 : ℚ) * (d : ℚ) =
      ((coeff (2 * K) (f ^ K) - coeff (2 * K') (f ^ K') : ℤ) : ℚ) := by
    rw [← bU, mul_sub, bW K bR, bW K' bg]
    push_cast; ring
  have h3d : (3 : ℤ) * d = coeff (2 * K) (f ^ K) - coeff (2 * K') (f ^ K') := by
    exact_mod_cast bè
  have bE : (p : ℤ) ^ (3 * r) ∣ (3 : ℤ) * d := by
    rw [h3d]; exact bD
  have bε : IsCoprime ((p : ℤ) ^ (3 * r)) 3 := by
    have aê : Nat.Coprime (p ^ (3 * r)) 3 := by
      refine Nat.Coprime.pow_left (3 * r) ?_
      exact (hp.coprime_iff_not_dvd.mpr (by intro h; have := Nat.le_of_dvd (by norm_num) h; omega))
    exact_mod_cast aê.isCoprime
  rcases bε.dvd_of_dvd_mul_left bE with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  rw [bU, hz]
  push_cast
  ring

end OeisA333482Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a333482.main :=
  OeisA333482Proof.aA
