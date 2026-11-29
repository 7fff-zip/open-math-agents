import OMAStatements.S_oeis_a268552

namespace OMA.S_oeis_a268552

namespace Proof

open Finset BigOperators

/-! ### Part 1: Elementary p-adic divisibility in ℚ -/

private def DivP (p k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ 0 < b ∧ q * (b : ℚ) = (p : ℚ) ^ k * (a : ℚ)

private lemma DivP.zero (p k : ℕ) (hp : p.Prime) : DivP p k 0 :=
  ⟨0, 1, by simpa using hp.not_dvd_one, Nat.one_pos, by simp⟩

private lemma DivP.mono {p k₁ k₂ : ℕ} {q : ℚ} (h : k₁ ≤ k₂) (hq : DivP p k₂ q) :
    DivP p k₁ q := by
  rcases hq with ⟨a, b, hpb, hb, heq⟩
  refine ⟨(p : ℤ) ^ (k₂ - k₁) * a, b, hpb, hb, ?_⟩
  rw [heq]; push_cast
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h]

private lemma DivP.add {p k : ℕ} {x y : ℚ} (hp : p.Prime)
    (hx : DivP p k x) (hy : DivP p k y) : DivP p k (x + y) := by
  rcases hx with ⟨a₁, b₁, hpb₁, hb₁, heq₁⟩
  rcases hy with ⟨a₂, b₂, hpb₂, hb₂, heq₂⟩
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, fun h => (hp.dvd_mul.mp h).elim hpb₁ hpb₂,
    Nat.mul_pos hb₁ hb₂, ?_⟩
  push_cast
  calc (x + y) * ((b₁ : ℚ) * (b₂ : ℚ))
      = (x * (b₁ : ℚ)) * (b₂ : ℚ) + (y * (b₂ : ℚ)) * (b₁ : ℚ) := by ring
    _ = (p : ℚ) ^ k * (a₁ : ℚ) * (b₂ : ℚ) + (p : ℚ) ^ k * (a₂ : ℚ) * (b₁ : ℚ) := by
          rw [heq₁, heq₂]
    _ = (p : ℚ) ^ k * ((a₁ : ℚ) * (b₂ : ℚ) + (a₂ : ℚ) * (b₁ : ℚ)) := by ring

private lemma DivP.neg {p k : ℕ} {x : ℚ} (hx : DivP p k x) : DivP p k (-x) := by
  rcases hx with ⟨a, b, hpb, hb, heq⟩
  exact ⟨-a, b, hpb, hb, by push_cast; linarith⟩

private lemma DivP.sub {p k : ℕ} {x y : ℚ} (hp : p.Prime)
    (hx : DivP p k x) (hy : DivP p k y) : DivP p k (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hp hy.neg

private lemma DivP.mul {p k₁ k₂ : ℕ} {x y : ℚ} (hp : p.Prime)
    (hx : DivP p k₁ x) (hy : DivP p k₂ y) : DivP p (k₁ + k₂) (x * y) := by
  rcases hx with ⟨a₁, b₁, hpb₁, hb₁, heq₁⟩
  rcases hy with ⟨a₂, b₂, hpb₂, hb₂, heq₂⟩
  refine ⟨a₁ * a₂, b₁ * b₂, fun h => (hp.dvd_mul.mp h).elim hpb₁ hpb₂,
    Nat.mul_pos hb₁ hb₂, ?_⟩
  push_cast
  calc x * y * ((b₁ : ℚ) * (b₂ : ℚ))
      = (x * (b₁ : ℚ)) * (y * (b₂ : ℚ)) := by ring
    _ = ((p : ℚ) ^ k₁ * (a₁ : ℚ)) * ((p : ℚ) ^ k₂ * (a₂ : ℚ)) := by rw [heq₁, heq₂]
    _ = (p : ℚ) ^ (k₁ + k₂) * ((a₁ : ℚ) * (a₂ : ℚ)) := by rw [pow_add]; ring

private lemma DivP.pow {p k : ℕ} {x : ℚ} (hp : p.Prime) (hx : DivP p k x) :
    ∀ n : ℕ, DivP p (n * k) (x ^ n)
  | 0 => ⟨1, 1, by simpa using hp.not_dvd_one, Nat.one_pos, by simp⟩
  | n + 1 => by
      rw [pow_succ, Nat.add_mul, one_mul]
      exact (hx.pow hp n).mul hp hx

private lemma DivP.sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, DivP p k (f i)) : DivP p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DivP.zero p k hp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add hp
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma DivP.int_zero (p : ℕ) (hp : p.Prime) (a : ℤ) : DivP p 0 (a : ℚ) :=
  ⟨a, 1, by simpa using hp.not_dvd_one, Nat.one_pos, by simp⟩

private lemma DivP.nat_zero (p : ℕ) (hp : p.Prime) (n : ℕ) : DivP p 0 (n : ℚ) :=
  ⟨(n : ℤ), 1, by simpa using hp.not_dvd_one, Nat.one_pos, by simp⟩

private lemma DivP.of_int_dvd {p k : ℕ} (hp : p.Prime) {a : ℤ}
    (h : ((p : ℤ) ^ k) ∣ a) : DivP p k (a : ℚ) := by
  rcases h with ⟨c, rfl⟩
  exact ⟨c, 1, by simpa using hp.not_dvd_one, Nat.one_pos, by push_cast; ring⟩

private lemma DivP.of_nat_dvd {p k : ℕ} (hp : p.Prime) {n : ℕ}
    (h : p ^ k ∣ n) : DivP p k (n : ℚ) := by
  rcases h with ⟨c, rfl⟩
  exact ⟨(c : ℤ), 1, by simpa using hp.not_dvd_one, Nat.one_pos, by push_cast; ring⟩

private lemma DivP.to_int_dvd {p k : ℕ} (hp : p.Prime) {a : ℤ}
    (h : DivP p k (a : ℚ)) : ((p : ℤ) ^ k) ∣ a := by
  rcases h with ⟨c, b, hpb, _, heq⟩
  have hz : a * (b : ℤ) = (p : ℤ) ^ k * c := by exact_mod_cast heq
  have hdvd : ((p : ℤ) ^ k) ∣ a * (b : ℤ) := ⟨c, hz⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) (b : ℤ) := by
    have h1 : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hpb
    exact_mod_cast (h1.pow_left k).isCoprime
  exact hcop.dvd_of_dvd_mul_right hdvd

private lemma DivP.to_nat_modEq {p k : ℕ} (hp : p.Prime) {a b : ℕ}
    (h : DivP p k ((a : ℚ) - (b : ℚ))) : Nat.ModEq (p ^ k) a b := by
  have hz : ((p : ℤ) ^ k) ∣ ((a : ℤ) - (b : ℤ)) :=
    DivP.to_int_dvd hp (by push_cast; exact h)
  rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
  have : ((b : ℤ) - (a : ℤ)) = -((a : ℤ) - (b : ℤ)) := by ring
  rw [this]; exact dvd_neg.mpr hz

private lemma DivP.inv_nat {p : ℕ} {n : ℕ} (hpn : ¬ p ∣ n) (hn : 0 < n) :
    DivP p 0 ((n : ℚ)⁻¹) := by
  refine ⟨1, n, hpn, hn, ?_⟩
  have hne : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [hne]

private lemma DivP.div_nat_of_padic {p k e : ℕ} (hp : p.Prime) {x : ℚ} {n : ℕ}
    (hn : n ≠ 0) (hx : DivP p (k + e) x) (hvn : padicValNat p n ≤ e) :
    DivP p k (x / (n : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p n
  have hdvd : p ^ v ∣ n := pow_padicValNat_dvd
  rcases hdvd with ⟨u, hu⟩
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with rfl | h
    · simp at hu; exact absurd hu hn
    · exact h
  have hpu : ¬ p ∣ u := by
    intro hdiv
    have hpow : p ^ (v + 1) ∣ n := by
      rcases hdiv with ⟨w, rfl⟩
      exact ⟨w, by rw [hu, pow_succ]; ring⟩
    have := padicValNat_dvd_iff_le hn |>.mp hpow
    omega
  have hxv : DivP p (k + v) x := hx.mono (Nat.add_le_add_left hvn k)
  rcases hxv with ⟨a, b, hpb, hb, heq⟩
  refine ⟨a, b * u, fun h => (hp.dvd_mul.mp h).elim hpb hpu, Nat.mul_pos hb hu0, ?_⟩
  have hpne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hune : (u : ℚ) ≠ 0 := by exact_mod_cast hu0.ne'
  have hnq : (n : ℚ) = (p : ℚ) ^ v * (u : ℚ) := by exact_mod_cast hu
  rw [hnq]
  have h1 : x * (b : ℚ) = (p : ℚ) ^ k * (p : ℚ) ^ v * (a : ℚ) := by
    rw [heq, pow_add]
  have h2 : (x / ((p : ℚ) ^ v * (u : ℚ))) * ((b * u : ℕ) : ℚ) =
      (x * (b : ℚ)) / (p : ℚ) ^ v := by
    push_cast; field_simp
  rw [h2, h1]
  field_simp

private lemma DivP.unit_inv {p : ℕ} (_hp : p.Prime) {x : ℚ}
    (hx : DivP p 1 (x - 1)) : DivP p 0 x⁻¹ := by
  rcases hx with ⟨a, b, hpb, hb, heq⟩
  have hbne : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hx_eq : x = ((b : ℤ) + (p : ℤ) * a : ℚ) / (b : ℚ) := by
    rw [eq_div_iff hbne]; push_cast at heq ⊢; linarith
  have hnum_not_dvd : ¬ (p : ℤ) ∣ ((b : ℤ) + (p : ℤ) * a) := by
    intro h
    have h1 : (p : ℤ) ∣ (b : ℤ) := by
      have := dvd_sub h (dvd_mul_right (p : ℤ) a)
      simpa using this
    exact hpb (Int.ofNat_dvd.mp h1)
  have hnum_ne : ((b : ℤ) + (p : ℤ) * a) ≠ 0 := by
    intro h0; rw [h0] at hnum_not_dvd; exact hnum_not_dvd (dvd_zero _)
  set m := ((b : ℤ) + (p : ℤ) * a).natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr hnum_ne
  have hpm : ¬ p ∣ m := fun h => hnum_not_dvd (Int.natCast_dvd.mpr h)
  rcases lt_or_gt_of_ne hnum_ne with hneg | hpos
  · refine ⟨-(b : ℤ), m, hpm, hm_pos, ?_⟩
    have hm_eq : (m : ℚ) = -((b : ℤ) + (p : ℤ) * a : ℚ) := by
      have : (m : ℤ) = -((b : ℤ) + (p : ℤ) * a) := Int.ofNat_natAbs_of_nonpos hneg.le
      exact_mod_cast this
    rw [hx_eq, hm_eq]
    have hne : ((b : ℤ) + (p : ℤ) * a : ℚ) ≠ 0 := by exact_mod_cast hnum_ne
    field_simp; push_cast; ring
  · refine ⟨(b : ℤ), m, hpm, hm_pos, ?_⟩
    have hm_eq : (m : ℚ) = ((b : ℤ) + (p : ℤ) * a : ℚ) := by
      have : (m : ℤ) = (b : ℤ) + (p : ℤ) * a := Int.ofNat_natAbs_of_nonneg hpos.le
      exact_mod_cast this
    rw [hx_eq, hm_eq]
    have hne : ((b : ℤ) + (p : ℤ) * a : ℚ) ≠ 0 := by exact_mod_cast hnum_ne
    field_simp; push_cast; ring

private lemma DivP.prod_one_add {ι : Type*} {p k : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, DivP p k (f i)) :
    DivP p k ((∏ i ∈ s, (1 + f i)) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DivP.zero p k hp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hdecomp : (1 + f a) * (∏ i ∈ s, (1 + f i)) - 1 =
          f a + ((∏ i ∈ s, (1 + f i)) - 1) + f a * ((∏ i ∈ s, (1 + f i)) - 1) := by ring
      rw [hdecomp]
      exact (h1.add hp h2).add hp ((h1.mul hp h2).mono (Nat.le_add_right k k))

private lemma DivP.of_prod_eq_of_unit {p k : ℕ} (hp : p.Prime) {x y u : ℚ}
    (hxy : DivP p k (x - y)) (hu : DivP p 0 u) : DivP p k (u * x - u * y) := by
  rw [← mul_sub]
  simpa [zero_add] using hu.mul hp hxy

private lemma five_mul_padicValNat_le {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : n ≠ 0) :
    5 * padicValNat p n ≤ n := by
  have : Fact p.Prime := ⟨hp⟩
  set k := padicValNat p n
  have h1 : p ^ k ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) pow_padicValNat_dvd
  have h2 : ∀ m : ℕ, 5 * m ≤ p ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        cases m with
        | zero => simp; omega
        | succ m =>
            have hpm : 5 ≤ p ^ (m + 1) := by
              calc 5 ≤ p := hp5
                _ = p ^ 1 := (pow_one p).symm
                _ ≤ p ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            rw [pow_succ']
            nlinarith
  exact le_trans (h2 k) h1

private lemma padicValNat_le_pred {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    padicValNat p n ≤ n - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set k := padicValNat p n
  have h1 : p ^ k ≤ n := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have h2 : k + 1 ≤ p ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ']
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
  omega

private lemma padicValNat_pow_sub_one_le {p t : ℕ} (hp : p.Prime) (ht : 2 ≤ t) :
    padicValNat p t ≤ t - 1 :=
  padicValNat_le_pred hp (by omega)

/-! ### Part 2: Power sums mod p and Wolstenholme's theorem -/

private lemma zmod_sum_pow_eq_zero {p d : ℕ} (hp : p.Prime)
    (hd : d = 0 ∨ ¬ (p - 1) ∣ d) :
    (∑ c ∈ Finset.range p, (c : ZMod p) ^ d) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hd with rfl | hndvd
  · simp
  · have hd0 : d ≠ 0 := fun h => hndvd (h ▸ dvd_zero _)
    have hsum_eq : (∑ c ∈ Finset.range p, (c : ZMod p) ^ d) =
        ∑ x : ZMod p, x ^ d := by
      refine Finset.sum_nbij (fun c => (c : ZMod p)) ?_ ?_ ?_ ?_
      · intro c _; exact Finset.mem_univ _
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        have := (ZMod.natCast_eq_natCast_iff' a b p).mp hab
        rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      · intro x _
        refine ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
      · intro c _; rfl
    rw [hsum_eq]
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    have hgd_ne : (g : ZMod p) ^ d ≠ 1 := by
      intro h1
      have hg1 : g ^ d = 1 := Units.ext (by simpa using h1)
      exact hndvd (hord ▸ orderOf_dvd_of_pow_eq_one hg1)
    have hmul : (g : ZMod p) ^ d * (∑ x : ZMod p, x ^ d) = ∑ x : ZMod p, x ^ d := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) g.isUnit.ne_zero) _ _ fun x => ?_
      change (g : ZMod p) ^ d * x ^ d = ((g : ZMod p) * x) ^ d
      rw [mul_pow]
    have hfac : ((g : ZMod p) ^ d - 1) * (∑ x : ZMod p, x ^ d) = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hgd_ne)

private lemma sum_range_pow_dvd {p d : ℕ} (hp : p.Prime)
    (hd : d = 0 ∨ ¬ (p - 1) ∣ d) :
    p ∣ ∑ c ∈ Finset.range p, c ^ d := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact zmod_sum_pow_eq_zero hp hd

private lemma sum_inv_sq_divP {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    DivP p 1 (∑ j ∈ Finset.Ico 1 p, ((j : ℚ) ^ 2)⁻¹) := by
  have : Fact p.Prime := ⟨hp⟩
  -- For each j in [1, p), (j : Q)^(-2) - (j : Q)^(p - 3) is divisible by p
  have hterm : ∀ j ∈ Finset.Ico 1 p,
      DivP p 1 (((j : ℚ) ^ 2)⁻¹ - (j : ℚ) ^ (p - 3)) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hjp : ¬ p ∣ j := Nat.not_dvd_of_pos_of_lt hj.1 hj.2
    have hne : (j : ℚ) ≠ 0 := by exact_mod_cast (show 0 < j by omega).ne'
    have hdiff : ((j : ℚ) ^ 2)⁻¹ - (j : ℚ) ^ (p - 3) =
        (1 - (j : ℚ) ^ (p - 1)) * ((j : ℚ) ^ 2)⁻¹ := by
      have hp3 : 2 + (p - 3) = p - 1 := by omega
      field_simp
      rw [← pow_add, hp3]
    rw [hdiff]
    have hflt : (p : ℤ) ∣ (1 - (j : ℤ) ^ (p - 1)) := by
      have hz : ((1 - (j : ℤ) ^ (p - 1) : ℤ) : ZMod p) = 0 := by
        push_cast
        have hj0 : (j : ZMod p) ≠ 0 := by
          intro h0; exact hjp ((ZMod.natCast_eq_zero_iff j p).mp h0)
        rw [ZMod.pow_card_sub_one_eq_one hj0, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
    have h1 : DivP p 1 (1 - (j : ℚ) ^ (p - 1)) := by
      have := DivP.of_int_dvd (k := 1) hp (by simpa using hflt)
      simpa using this
    have h2 : DivP p 0 (((j : ℚ) ^ 2)⁻¹) := by
      have hsq : ¬ p ∣ j ^ 2 := fun h => hjp (hp.dvd_of_dvd_pow h)
      have := DivP.inv_nat hsq (Nat.pow_pos (by omega))
      simpa using this
    simpa using h1.mul hp h2
  have hsum_diff : DivP p 1 ((∑ j ∈ Finset.Ico 1 p, ((j : ℚ) ^ 2)⁻¹) -
      (∑ j ∈ Finset.Ico 1 p, (j : ℚ) ^ (p - 3))) := by
    rw [← Finset.sum_sub_distrib]
    exact DivP.sum hp _ _ hterm
  have hndvd : ¬ (p - 1) ∣ (p - 3) := by
    intro h
    have hle := Nat.le_of_dvd (by omega) h
    omega
  have hpow_dvd : p ∣ ∑ j ∈ Finset.range p, j ^ (p - 3) :=
    sum_range_pow_dvd hp (Or.inr hndvd)
  have hrange_eq : ∑ j ∈ Finset.range p, j ^ (p - 3) =
      ∑ j ∈ Finset.Ico 1 p, j ^ (p - 3) := by
    have h1 : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h1, Finset.sum_insert (by simp), zero_pow (by omega), zero_add]
  have hpow_divP : DivP p 1 (∑ j ∈ Finset.Ico 1 p, (j : ℚ) ^ (p - 3)) := by
    have := DivP.of_nat_dvd (k := 1) hp (by simpa [hrange_eq] using hpow_dvd)
    simpa using this
  have hfinal := hsum_diff.add hp hpow_divP
  simpa using hfinal

private lemma wolstenholme_half {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    DivP p 1 (∑ j ∈ Finset.Icc 1 ((p - 1) / 2), ((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹) := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  set h := (p - 1) / 2
  have h2 : 2 * h = p - 1 := by omega
  -- Sum over Ico 1 p of 1/(j*(p-j)) equals 2 * sum over Icc 1 h
  have hsym : (∑ j ∈ Finset.Ico 1 p, ((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹) =
      2 * (∑ j ∈ Finset.Icc 1 h, ((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹) := by
    have hsplit : Finset.Ico 1 p = Finset.Icc 1 h ∪ Finset.Icc (h + 1) (p - 1) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) (p - 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
    rw [hsplit, Finset.sum_union hdisj, two_mul]
    congr 1
    refine Finset.sum_nbij (fun j => p - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega
    · intro y hy; simp only [Finset.mem_coe, Finset.mem_Icc] at hy
      exact ⟨p - y, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
    · intro j hj; simp only [Finset.mem_Icc] at hj
      have hsub : p - (p - j) = j := by omega
      rw [hsub, mul_comm]
  -- Compare 1/(j*(p-j)) with -1/j^2 mod p
  have hdiff : DivP p 1 ((∑ j ∈ Finset.Ico 1 p, ((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹) +
      (∑ j ∈ Finset.Ico 1 p, ((j : ℚ) ^ 2)⁻¹)) := by
    rw [← Finset.sum_add_distrib]
    refine DivP.sum hp _ _ fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hjp : ¬ p ∣ j := Nat.not_dvd_of_pos_of_lt hj.1 hj.2
    have hpjp : ¬ p ∣ (p - j) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hjne : (j : ℚ) ≠ 0 := by exact_mod_cast (show 0 < j by omega).ne'
    have hpjne : ((p - j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show 0 < p - j by omega).ne'
    have hid : ((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹ + ((j : ℚ) ^ 2)⁻¹ =
        (p : ℚ) * (((j : ℚ) ^ 2 * ((p - j : ℕ) : ℚ))⁻¹) := by
      have hpj : ((p - j : ℕ) : ℚ) = (p : ℚ) - (j : ℚ) := by
        rw [Nat.cast_sub hj.2.le]
      field_simp
      rw [hpj]; ring
    rw [hid]
    have hden : ¬ p ∣ (j ^ 2 * (p - j)) :=
      fun h => (hp.dvd_mul.mp h).elim (fun h1 => hjp (hp.dvd_of_dvd_pow h1)) hpjp
    have hinv : DivP p 0 (((j : ℚ) ^ 2 * ((p - j : ℕ) : ℚ))⁻¹) := by
      have := DivP.inv_nat hden (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
      simpa using this
    have hp1 : DivP p 1 (p : ℚ) := DivP.of_nat_dvd (k := 1) hp (by simp)
    simpa using hp1.mul hp hinv
  have hfull : DivP p 1 (∑ j ∈ Finset.Ico 1 p, ((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹) := by
    have := hdiff.sub hp (sum_inv_sq_divP hp hp5)
    simpa using this
  rw [hsym] at hfull
  have h2ndvd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hinv2 : DivP p 0 ((2 : ℚ)⁻¹) := by simpa using DivP.inv_nat h2ndvd (by omega)
  have := hinv2.mul hp hfull
  simpa [zero_add, ← mul_assoc] using this

/-! ### Part 3: Elementary Proof of Kazandzidis's Theorem -/

private lemma bernoulli_mul_p_divP {p : ℕ} (hp : p.Prime) :
    ∀ r : ℕ, DivP p 0 ((p : ℚ) * bernoulli r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
      have hfaul := sum_range_pow p r
      -- Split off the i = r term from sum_range_pow
      rw [Finset.sum_range_succ] at hfaul
      have hlast : bernoulli r * ((r + 1).choose r : ℚ) * (p : ℚ) ^ (r + 1 - r) / (r + 1 : ℚ) =
          (p : ℚ) * bernoulli r := by
        have hch : (r + 1).choose r = r + 1 := by
          rw [Nat.choose_symm_add, Nat.choose_one_right]
        have hrne : (r + 1 : ℚ) ≠ 0 := by positivity
        rw [Nat.add_sub_cancel_left, pow_one, hch]
        field_simp; push_cast; ring
      rw [hlast] at hfaul
      have heq : (p : ℚ) * bernoulli r =
          (∑ k ∈ Finset.range p, (k : ℚ) ^ r) -
          ∑ i ∈ Finset.range r,
            bernoulli i * ((r + 1).choose i : ℚ) * (p : ℚ) ^ (r + 1 - i) / (r + 1 : ℚ) := by
        linarith
      rw [heq]
      refine (DivP.sum hp _ _ fun k _ => ?_).sub hp (DivP.sum hp _ _ fun i hi => ?_)
      · exact (DivP.nat_zero p hp k).pow hp r |>.mono (Nat.zero_le _)
      · rw [Finset.mem_range] at hi
        set t := r + 1 - i
        have ht2 : 2 ≤ t := by omega
        -- Rewrite ((r+1).choose i)/(r+1) = (r.choose (t-1))/t
        have hch : ((r + 1).choose i : ℚ) / (r + 1 : ℚ) =
            (r.choose (t - 1) : ℚ) / (t : ℚ) := by
          have htne : (t : ℚ) ≠ 0 := by positivity
          have hrne : (r + 1 : ℚ) ≠ 0 := by positivity
          rw [div_eq_div_iff hrne htne]
          have hnat : (r + 1).choose i * t = r.choose (t - 1) * (r + 1) := by
            have hsym : (r + 1).choose i = (r + 1).choose t := by
              rw [← Nat.choose_symm (by omega : i ≤ r + 1)]
            rw [hsym]
            have h1 : t = (t - 1) + 1 := by omega
            have := Nat.add_one_mul_choose_eq r (t - 1)
            rw [← h1] at this
            linarith
          exact_mod_cast hnat
        have hterm_eq : bernoulli i * ((r + 1).choose i : ℚ) * (p : ℚ) ^ t / (r + 1 : ℚ) =
            (((p : ℚ) * bernoulli i) * (r.choose (t - 1) : ℚ) * (p : ℚ) ^ (t - 1)) / (t : ℚ) := by
          have ht1 : t = (t - 1) + 1 := by omega
          have hpow : (p : ℚ) ^ t = (p : ℚ) * (p : ℚ) ^ (t - 1) := by
            conv_lhs => rw [ht1, pow_succ']
          calc bernoulli i * ((r + 1).choose i : ℚ) * (p : ℚ) ^ t / (r + 1 : ℚ)
              = bernoulli i * (((r + 1).choose i : ℚ) / (r + 1 : ℚ)) * (p : ℚ) ^ t := by ring
            _ = bernoulli i * ((r.choose (t - 1) : ℚ) / (t : ℚ)) * ((p : ℚ) * (p : ℚ) ^ (t - 1)) := by
                  rw [hch, hpow]
            _ = (((p : ℚ) * bernoulli i) * (r.choose (t - 1) : ℚ) * (p : ℚ) ^ (t - 1)) / (t : ℚ) := by
                  ring
        rw [hterm_eq]
        have hnum : DivP p (t - 1)
            (((p : ℚ) * bernoulli i) * (r.choose (t - 1) : ℚ) * (p : ℚ) ^ (t - 1)) := by
          have h1 := ih i hi
          have h2 := DivP.nat_zero p hp (r.choose (t - 1))
          have h3 : DivP p (t - 1) ((p : ℚ) ^ (t - 1)) := by
            have := DivP.of_nat_dvd (k := t - 1) hp (dvd_refl (p ^ (t - 1)))
            simpa using this
          simpa using (h1.mul hp h2).mul hp h3
        exact DivP.div_nat_of_padic (k := 0) (e := t - 1) hp (by omega)
          (by simpa using hnum) (padicValNat_pow_sub_one_le hp ht2)

private lemma odd_pow_sub_dvd (x y : ℤ) :
    ∀ m : ℕ, 1 ≤ m → (x * y * (x + y)) ∣ ((x + y) ^ (2 * m + 1) - x ^ (2 * m + 1) - y ^ (2 * m + 1)) := by
  intro m hm
  have hodd_dvd : ∀ k : ℕ, (x + y) ∣ (x ^ (2 * k + 1) + y ^ (2 * k + 1)) := by
    intro k
    induction k with
    | zero => exact ⟨1, by ring⟩
    | succ k ih =>
        rcases ih with ⟨q, hq⟩
        refine ⟨(x ^ 2) * q + y ^ (2 * k + 1) * (y - x), ?_⟩
        have h1 : x ^ (2 * (k + 1) + 1) + y ^ (2 * (k + 1) + 1) =
            x ^ 2 * (x ^ (2 * k + 1) + y ^ (2 * k + 1)) +
            y ^ (2 * k + 1) * (y ^ 2 - x ^ 2) := by ring
        rw [h1, hq]; ring
  induction m, hm using Nat.le_induction with
  | base => exact ⟨3, by ring⟩
  | succ m hm ih =>
      rcases ih with ⟨q, hq⟩
      rcases hodd_dvd m with ⟨u, hu⟩
      rcases hodd_dvd (m - 1) with ⟨v, hv⟩
      have hm2 : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
      have hdecomp : (x + y) ^ (2 * (m + 1) + 1) - x ^ (2 * (m + 1) + 1) - y ^ (2 * (m + 1) + 1) =
          (x + y) ^ 2 * ((x + y) ^ (2 * m + 1) - x ^ (2 * m + 1) - y ^ (2 * m + 1)) +
          x * y * (2 * (x ^ (2 * m + 1) + y ^ (2 * m + 1)) +
            x * y * (x ^ (2 * (m - 1) + 1) + y ^ (2 * (m - 1) + 1))) := by
        have hpow_x : x ^ (2 * (m - 1) + 1) * x ^ 2 = x ^ (2 * m + 1) := by
          rw [← pow_add]; congr 1; omega
        have hpow_y : y ^ (2 * (m - 1) + 1) * y ^ 2 = y ^ (2 * m + 1) := by
          rw [← pow_add]; congr 1; omega
        have hxp : x ^ (2 * (m + 1) + 1) = x ^ 2 * x ^ (2 * m + 1) := by
          rw [← pow_add]; congr 1; omega
        have hyp : y ^ (2 * (m + 1) + 1) = y ^ 2 * y ^ (2 * m + 1) := by
          rw [← pow_add]; congr 1; omega
        have hxyp : (x + y) ^ (2 * (m + 1) + 1) = (x + y) ^ 2 * (x + y) ^ (2 * m + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hxyp, hxp, hyp]
        have hmid1 : x ^ 2 * y ^ 2 * x ^ (2 * (m - 1) + 1) = y ^ 2 * x ^ (2 * m + 1) := by
          calc x ^ 2 * y ^ 2 * x ^ (2 * (m - 1) + 1)
              = y ^ 2 * (x ^ (2 * (m - 1) + 1) * x ^ 2) := by ring
            _ = y ^ 2 * x ^ (2 * m + 1) := by rw [hpow_x]
        have hmid2 : x ^ 2 * y ^ 2 * y ^ (2 * (m - 1) + 1) = x ^ 2 * y ^ (2 * m + 1) := by
          calc x ^ 2 * y ^ 2 * y ^ (2 * (m - 1) + 1)
              = x ^ 2 * (y ^ (2 * (m - 1) + 1) * y ^ 2) := by ring
            _ = x ^ 2 * y ^ (2 * m + 1) := by rw [hpow_y]
        linear_combination -hmid1 - hmid2
      rw [hdecomp, hq, hu, hv]
      exact ⟨(x + y) ^ 2 * q + 2 * u + x * y * v, by ring⟩

private noncomputable def faulhaberPoly (r : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (r + 1),
    Polynomial.monomial (r + 1 - i) (bernoulli i * ((r + 1).choose i : ℚ) / (r + 1 : ℚ))

private lemma faulhaberPoly_eval (r n : ℕ) :
    (faulhaberPoly r).eval (n : ℚ) = ∑ k ∈ Finset.range n, (k : ℚ) ^ r := by
  rw [faulhaberPoly, Polynomial.eval_finsetSum, sum_range_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_monomial]; ring

private lemma faulhaberPoly_coeff (r m : ℕ) :
    (faulhaberPoly r).coeff m =
      if 1 ≤ m ∧ m ≤ r + 1 then
        bernoulli (r + 1 - m) * ((r + 1).choose (r + 1 - m) : ℚ) / (r + 1 : ℚ)
      else 0 := by
  rw [faulhaberPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single (r + 1 - m)]
    · rw [if_pos (by omega)]
    · intro i hi hne; rw [Finset.mem_range] at hi; rw [if_neg (by omega)]
    · intro hnot; rw [Finset.mem_range] at hnot; omega
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [if_neg (by omega)]

private noncomputable def sdPoly (d : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.C ((d.choose j : ℚ)) * faulhaberPoly (d + j)

private lemma sdPoly_eval (d n : ℕ) :
    (sdPoly d).eval (n : ℚ) = ∑ k ∈ Finset.range n, ((k : ℚ) * ((k : ℚ) + 1)) ^ d := by
  rw [sdPoly, Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_mul, Polynomial.eval_C, faulhaberPoly_eval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ((k : ℚ) * ((k : ℚ) + 1)) ^ d = (k : ℚ) ^ d * ((k : ℚ) + 1) ^ d := mul_pow _ _ _
  rw [h1, add_pow]
  simp only [one_pow, mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]; ring

private lemma sdPoly_odd (d : ℕ) : (sdPoly d).comp (-Polynomial.X) = -(sdPoly d) := by
  set G : Polynomial ℚ := sdPoly d + (sdPoly d).comp (-Polynomial.X)
  suffices hG : G = 0 by
    exact eq_neg_of_add_eq_zero_right hG
  have hstep : ∀ n : ℕ, G.eval ((n : ℚ) + 1) = G.eval (n : ℚ) := by
    -- Wait: check G(n) = 0 by showing G(X+1) - G(X) = 0 on all naturals?
    -- Actually G(X+1) - G(X) evaluates at n to:
    --   (sdPoly d (n+1) - sdPoly d n) + (sdPoly d (-n-1) - sdPoly d (-n))
    -- Use P(X) := sdPoly d (X+1) - sdPoly d X - (X*(X+1))^d = 0 on all naturals!
    intro n
    have hdiff_poly : (sdPoly d).comp (Polynomial.X + 1) - sdPoly d =
        (Polynomial.X * (Polynomial.X + 1)) ^ d := by
      set H : Polynomial ℚ := (sdPoly d).comp (Polynomial.X + 1) - sdPoly d -
        (Polynomial.X * (Polynomial.X + 1)) ^ d
      suffices H = 0 from sub_eq_zero.mp this
      by_contra hne
      have hroots : ∀ m : ℕ, H.IsRoot (m : ℚ) := by
        intro m
        rw [Polynomial.IsRoot.def]
        simp only [H, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_mul]
        have hm1 : ((m : ℚ) + 1) = (((m + 1 : ℕ) : ℚ)) := by push_cast; ring
        rw [hm1, sdPoly_eval, sdPoly_eval, Finset.sum_range_succ]
        push_cast; ring
      have hinf : (Set.range (fun m : ℕ => (m : ℚ))).Infinite :=
        Set.infinite_range_of_injective Nat.cast_injective
      have hsub : Set.range (fun m : ℕ => (m : ℚ)) ⊆ (H.roots.toFinset : Set ℚ) := by
        rintro _ ⟨m, rfl⟩
        simpa [Polynomial.mem_roots hne] using hroots m
      exact hinf ((H.roots.toFinset.finite_toSet).subset hsub)
    have h1 := congrArg (Polynomial.eval (n : ℚ)) hdiff_poly
    have h2 := congrArg (Polynomial.eval (-(n : ℚ) - 1)) hdiff_poly
    simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_mul] at h1 h2
    have h3 : (-(n : ℚ) - 1) + 1 = -(n : ℚ) := by ring
    have h4 : (-(n : ℚ) - 1) * -(n : ℚ) = (n : ℚ) * ((n : ℚ) + 1) := by ring
    rw [h3, h4] at h2
    simp only [G, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
    have h5 : -((n : ℚ) + 1) = -(n : ℚ) - 1 := by ring
    rw [h5]
    linarith
  have hzero_nat : ∀ n : ℕ, G.eval (n : ℚ) = 0 := by
    intro n
    induction n with
    | zero =>
        simp only [G, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_neg,
          Polynomial.eval_X, Nat.cast_zero, neg_zero]
        have h0 := sdPoly_eval d 0
        simp only [Nat.cast_zero, Finset.range_zero, Finset.sum_empty] at h0
        linarith
    | succ n ih =>
        push_cast
        rw [hstep n, ih]
  by_contra hne
  have hinf : (Set.range (fun m : ℕ => (m : ℚ))).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  have hsub : Set.range (fun m : ℕ => (m : ℚ)) ⊆ (G.roots.toFinset : Set ℚ) := by
    rintro _ ⟨m, rfl⟩
    simp [Polynomial.mem_roots hne, Polynomial.IsRoot.def, hzero_nat m]
  exact hinf ((G.roots.toFinset.finite_toSet).subset hsub)

private lemma coeff_comp_C_mul_X (P : Polynomial ℚ) (c : ℚ) (n : ℕ) :
    (P.comp (Polynomial.C c * Polynomial.X)).coeff n = P.coeff n * c ^ n := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    mul_pow, ← map_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hn : n < P.natDegree + 1
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; rw [if_neg (Ne.symm hkn), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr hn) h
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    · intro k hk; rw [Finset.mem_range] at hk; rw [if_neg (by omega), mul_zero]

private lemma sdPoly_coeff_even (d m : ℕ) : (sdPoly d).coeff (2 * m) = 0 := by
  have h := congrArg (fun P => Polynomial.coeff P (2 * m)) (sdPoly_odd d)
  have hneg : (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1) * Polynomial.X := by simp
  rw [hneg, coeff_comp_C_mul_X, Polynomial.coeff_neg] at h
  simp only [Even.neg_pow (even_two_mul m), one_pow, mul_one] at h
  linarith

private lemma sdPoly_natDegree_le (d : ℕ) : (sdPoly d).natDegree ≤ 2 * d + 1 := by
  rw [sdPoly]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj => ?_⟩
  rw [Finset.mem_range] at hj
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [faulhaberPoly]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i hi => ?_⟩
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)

private lemma sdPoly_diff_divP {p d a b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd : 2 ≤ d) (hba : b ≤ a) (hb0 : 0 < b) (hba' : b < a) :
    DivP p (3 + padicValNat p (a * b * (a - b)))
      ((p : ℚ) ^ (2 * d) / (d : ℚ) *
        ((sdPoly d).eval (a : ℚ) - (sdPoly d).eval (b : ℚ) - (sdPoly d).eval ((a - b : ℕ) : ℚ))) := by
  have : Fact p.Prime := ⟨hp⟩
  set P := sdPoly d
  have hdeg : P.natDegree ≤ 2 * d + 1 := sdPoly_natDegree_le d
  have heval_sum : ∀ x : ℚ, P.eval x =
      ∑ m ∈ Finset.range (2 * d + 2), P.coeff m * x ^ m := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  rw [heval_sum (a : ℚ), heval_sum (b : ℚ), heval_sum ((a - b : ℕ) : ℚ)]
  have hcomb : (∑ m ∈ Finset.range (2 * d + 2), P.coeff m * (a : ℚ) ^ m) -
      (∑ m ∈ Finset.range (2 * d + 2), P.coeff m * (b : ℚ) ^ m) -
      (∑ m ∈ Finset.range (2 * d + 2), P.coeff m * ((a - b : ℕ) : ℚ) ^ m) =
      ∑ m ∈ Finset.range (2 * d + 2),
        P.coeff m * ((a : ℚ) ^ m - (b : ℚ) ^ m - ((a - b : ℕ) : ℚ) ^ m) := by
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  rw [hcomb, Finset.mul_sum]
  refine DivP.sum hp _ _ fun m hm => ?_
  rw [Finset.mem_range] at hm
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h0 : P.coeff (k + k) = 0 := by rw [← two_mul]; exact sdPoly_coeff_even d k
    rw [h0, zero_mul, mul_zero]; exact DivP.zero p _ hp
  · rcases eq_or_ne k 0 with rfl | hk0
    · have hlin : (a : ℚ) ^ (2 * 0 + 1) - (b : ℚ) ^ (2 * 0 + 1) - ((a - b : ℕ) : ℚ) ^ (2 * 0 + 1) = 0 := by
        simp only [mul_zero, zero_add, pow_one, Nat.cast_sub hba]; ring
      rw [hlin, mul_zero, mul_zero]; exact DivP.zero p _ hp
    · -- k >= 1, so m = 2*k + 1 >= 3 and 2*k + 1 <= 2*d + 1
      have hpow_dvd : (((a * b * (a - b) : ℕ) : ℤ)) ∣
          ((a : ℤ) ^ (2 * k + 1) - (b : ℤ) ^ (2 * k + 1) - ((a - b : ℕ) : ℤ) ^ (2 * k + 1)) := by
        have h1 := odd_pow_sub_dvd (b : ℤ) ((a - b : ℕ) : ℤ) k (by omega)
        have hba_z : (b : ℤ) + ((a - b : ℕ) : ℤ) = (a : ℤ) := by
          exact_mod_cast Nat.add_sub_of_le hba
        rw [hba_z] at h1
        have hmul_eq : (b : ℤ) * ((a - b : ℕ) : ℤ) * (a : ℤ) = ((a * b * (a - b) : ℕ) : ℤ) := by
          push_cast; ring
        rwa [hmul_eq] at h1
      have hab_pos : a * b * (a - b) ≠ 0 := by
        have : 0 < a := by omega
        have : 0 < a - b := by omega
        positivity
      set v := padicValNat p (a * b * (a - b))
      have hpow_divP : DivP p v
          ((a : ℚ) ^ (2 * k + 1) - (b : ℚ) ^ (2 * k + 1) - ((a - b : ℕ) : ℚ) ^ (2 * k + 1)) := by
        have hdvd1 : ((p : ℤ) ^ v) ∣ ((a * b * (a - b) : ℕ) : ℤ) := by
          exact_mod_cast (pow_padicValNat_dvd (p := p) (n := a * b * (a - b)))
        have := DivP.of_int_dvd hp (dvd_trans hdvd1 hpow_dvd)
        simpa using this
      -- Now show DivP p 3 ((p^(2d)/d) * P.coeff (2k+1))
      suffices hcoeff : DivP p 3 ((p : ℚ) ^ (2 * d) / (d : ℚ) * P.coeff (2 * k + 1)) by
        have := hcoeff.mul hp hpow_divP
        simpa [mul_assoc] using this
      -- Expand P.coeff (2k+1) = sum_{j=0}^d C(d,j) * (faulhaberPoly (d+j)).coeff (2k+1)
      have hpcoeff : P.coeff (2 * k + 1) =
          ∑ j ∈ Finset.range (d + 1),
            (d.choose j : ℚ) * (faulhaberPoly (d + j)).coeff (2 * k + 1) := by
        simp only [P, sdPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
      rw [hpcoeff, Finset.mul_sum]
      refine DivP.sum hp _ _ fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [faulhaberPoly_coeff]
      split_ifs with hrange
      · -- 1 <= 2k+1 <= d+j+1
        set m' := 2 * k + 1
        set r' := d + j
        -- Rewrite ((r'+1).choose (r'+1-m')) / (r'+1) = (r'.choose (m'-1)) / m'
        have hch : ((r' + 1).choose (r' + 1 - m') : ℚ) / (r' + 1 : ℚ) =
            (r'.choose (m' - 1) : ℚ) / (m' : ℚ) := by
          have hmne : (m' : ℚ) ≠ 0 := by positivity
          have hrne : (r' + 1 : ℚ) ≠ 0 := by positivity
          rw [div_eq_div_iff hrne hmne]
          have hnat : (r' + 1).choose (r' + 1 - m') * m' = r'.choose (m' - 1) * (r' + 1) := by
            rw [Nat.choose_symm hrange.2]
            have h1 : m' = (m' - 1) + 1 := by omega
            have := Nat.add_one_mul_choose_eq r' (m' - 1)
            rw [← h1] at this
            linarith
          exact_mod_cast hnat
        have hterm_eq : (p : ℚ) ^ (2 * d) / (d : ℚ) *
            ((d.choose j : ℚ) *
              (bernoulli (r' + 1 - m') * ((r' + 1).choose (r' + 1 - m') : ℚ) / (r' + 1 : ℚ))) =
            ((p : ℚ) ^ (2 * d) * (d.choose j : ℚ) * (r'.choose (m' - 1) : ℚ) *
              bernoulli (r' + 1 - m')) / ((d * m' : ℕ) : ℚ) := by
          rw [mul_div_assoc (bernoulli _), hch]; push_cast; ring
        rw [hterm_eq]
        -- Case split on r'+1 = m' (where bernoulli 0 = 1) vs r'+1 > m'
        by_cases htop : r' + 1 = m'
        · have hb0' : bernoulli (r' + 1 - m') = 1 := by rw [htop, Nat.sub_self, bernoulli_zero]
          rw [hb0', mul_one]
          have hvp : padicValNat p (d * m') ≤ 2 * d - 3 := by
            rw [padicValNat.mul (by omega) (by omega)]
            have hvd := five_mul_padicValNat_le hp hp5 (show d ≠ 0 by omega)
            have hvm := five_mul_padicValNat_le hp hp5 (show m' ≠ 0 by omega)
            omega
          have hnum : DivP p (2 * d)
              ((p : ℚ) ^ (2 * d) * (d.choose j : ℚ) * (r'.choose (m' - 1) : ℚ)) := by
            have h1 : DivP p (2 * d) ((p : ℚ) ^ (2 * d)) := by
              simpa using DivP.of_nat_dvd (k := 2 * d) hp (dvd_refl (p ^ (2 * d)))
            have h2 := DivP.nat_zero p hp (d.choose j)
            have h3 := DivP.nat_zero p hp (r'.choose (m' - 1))
            simpa using (h1.mul hp h2).mul hp h3
          exact DivP.div_nat_of_padic (k := 3) (e := 2 * d - 3) hp (by positivity)
            (by rw [show 3 + (2 * d - 3) = 2 * d by omega]; exact hnum) hvp
        · -- r'+1 > m', so m' <= r' <= 2*d; pull one p into p * bernoulli
          have hm_le : m' ≤ 2 * d := by omega
          have hpow : (p : ℚ) ^ (2 * d) = (p : ℚ) ^ (2 * d - 1) * (p : ℚ) := by
            conv_lhs => rw [show 2 * d = (2 * d - 1) + 1 by omega, pow_succ]
          have hnum : DivP p (2 * d - 1)
              ((p : ℚ) ^ (2 * d) * (d.choose j : ℚ) * (r'.choose (m' - 1) : ℚ) *
                bernoulli (r' + 1 - m')) := by
            have hrew : (p : ℚ) ^ (2 * d) * (d.choose j : ℚ) * (r'.choose (m' - 1) : ℚ) *
                bernoulli (r' + 1 - m') =
                (p : ℚ) ^ (2 * d - 1) * (d.choose j : ℚ) * (r'.choose (m' - 1) : ℚ) *
                ((p : ℚ) * bernoulli (r' + 1 - m')) := by rw [hpow]; ring
            rw [hrew]
            have h1 : DivP p (2 * d - 1) ((p : ℚ) ^ (2 * d - 1)) := by
              simpa using DivP.of_nat_dvd (k := 2 * d - 1) hp (dvd_refl (p ^ (2 * d - 1)))
            have h2 := DivP.nat_zero p hp (d.choose j)
            have h3 := DivP.nat_zero p hp (r'.choose (m' - 1))
            have h4 := bernoulli_mul_p_divP hp (r' + 1 - m')
            simpa using ((h1.mul hp h2).mul hp h3).mul hp h4
          have hvp : padicValNat p (d * m') ≤ 2 * d - 4 := by
            rw [padicValNat.mul (by omega) (by omega)]
            by_cases hd2 : d = 2
            · -- d = 2, m' = 2k+1 >= 3 and m' <= 2*d = 4, so m' = 3!
              have hm3 : m' = 3 := by omega
              rw [hd2, hm3]
              have hnd2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
              have hnd3 : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
              rw [padicValNat.eq_zero_of_not_dvd hnd2, padicValNat.eq_zero_of_not_dvd hnd3]
            · have hvd := five_mul_padicValNat_le hp hp5 (show d ≠ 0 by omega)
              have hvm := five_mul_padicValNat_le hp hp5 (show m' ≠ 0 by omega)
              omega
          exact DivP.div_nat_of_padic (k := 3) (e := 2 * d - 4) hp (by positivity)
            (by rw [show 3 + (2 * d - 4) = 2 * d - 1 by omega]; exact hnum) hvp
      · rw [mul_zero, mul_zero]; exact DivP.zero p 3 hp

private noncomputable def expPoly (M : ℕ) : Polynomial ℚ :=
  ∑ m ∈ Finset.range (M + 1), Polynomial.monomial m (((m.factorial : ℚ))⁻¹)

private noncomputable def logPoly (M : ℕ) : Polynomial ℚ :=
  ∑ d ∈ Finset.Icc 1 M, Polynomial.monomial d (((-1 : ℚ) ^ (d - 1)) / (d : ℚ))

private lemma expPoly_eval_add_sub_mul {p M : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : DivP p 2 x) (hy : DivP p 2 y) :
    DivP p M ((expPoly M).eval x * (expPoly M).eval y - (expPoly M).eval (x + y)) := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [expPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  have hadd : ∑ n ∈ Finset.range (M + 1), ((n.factorial : ℚ))⁻¹ * (x + y) ^ n =
      ∑ n ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (n + 1),
        (((i.factorial : ℚ))⁻¹ * x ^ i) * ((((n - i).factorial : ℚ))⁻¹ * y ^ (n - i)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hch : (n.choose i : ℚ) = (n.factorial : ℚ) / ((i.factorial : ℚ) * ((n - i).factorial : ℚ)) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp hi)
      have hne1 : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
      have hne2 : ((n - i).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - i)
      rw [eq_div_iff (mul_ne_zero hne1 hne2)]
      have h1' : n.choose i * (i.factorial * (n - i).factorial) = n.factorial := by
        rw [← mul_assoc]; exact h1
      exact_mod_cast h1'
    have hne : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    rw [hch]; field_simp
  -- Rewrite as difference over product Finset.range (M+1) x^ Finset.range (M+1)
  have hmul_eq : (∑ i ∈ Finset.range (M + 1), ((i.factorial : ℚ))⁻¹ * x ^ i) *
      (∑ j ∈ Finset.range (M + 1), ((j.factorial : ℚ))⁻¹ * y ^ j) =
      ∑ ij ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
        (((ij.1.factorial : ℚ))⁻¹ * x ^ ij.1) * (((ij.2.factorial : ℚ))⁻¹ * y ^ ij.2) := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
  have hadd_eq : (∑ n ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (n + 1),
      (((i.factorial : ℚ))⁻¹ * x ^ i) * ((((n - i).factorial : ℚ))⁻¹ * y ^ (n - i))) =
      ∑ ij ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun ij => ij.1 + ij.2 ≤ M),
        (((ij.1.factorial : ℚ))⁻¹ * x ^ ij.1) * (((ij.2.factorial : ℚ))⁻¹ * y ^ ij.2) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun s => (s.2, s.1 - s.2)) ?_ ?_ ?_ ?_
    · intro ⟨n, i⟩ h
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_product] at h ⊢
      omega
    · intro ⟨n₁, i₁⟩ h₁ ⟨n₂, i₂⟩ h₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at h₁ h₂
      simp only [Prod.mk.injEq] at heq
      exact Sigma.ext (by dsimp only; omega) (heq_of_eq heq.1)
    · intro ⟨i, j⟩ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
      refine ⟨⟨i + j, i⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
      · simp
    · intro ⟨n, i⟩ _; rfl
  rw [hadd, hmul_eq, hadd_eq]
  have hsub : (∑ ij ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
        (((ij.1.factorial : ℚ))⁻¹ * x ^ ij.1) * (((ij.2.factorial : ℚ))⁻¹ * y ^ ij.2)) -
      (∑ ij ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun ij => ij.1 + ij.2 ≤ M),
        (((ij.1.factorial : ℚ))⁻¹ * x ^ ij.1) * (((ij.2.factorial : ℚ))⁻¹ * y ^ ij.2)) =
      ∑ ij ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun ij => ¬ ij.1 + ij.2 ≤ M),
        (((ij.1.factorial : ℚ))⁻¹ * x ^ ij.1) * (((ij.2.factorial : ℚ))⁻¹ * y ^ ij.2) := by
    have := Finset.sum_filter_add_sum_filter_not
      (Finset.range (M + 1) ×ˢ Finset.range (M + 1)) (fun ij => ij.1 + ij.2 ≤ M)
      (fun ij => (((ij.1.factorial : ℚ))⁻¹ * x ^ ij.1) * (((ij.2.factorial : ℚ))⁻¹ * y ^ ij.2))
    linarith
  rw [hsub]
  refine DivP.sum hp _ _ fun ⟨i, j⟩ hij => ?_
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
  have hrew : (((i.factorial : ℚ))⁻¹ * x ^ i) * (((j.factorial : ℚ))⁻¹ * y ^ j) =
      (x ^ i * y ^ j) / ((i.factorial * j.factorial : ℕ) : ℚ) := by push_cast; ring
  rw [hrew]
  have hnum : DivP p (2 * (i + j)) (x ^ i * y ^ j) := by
    have := (hx.pow hp i).mul hp (hy.pow hp j)
    rwa [show i * 2 + j * 2 = 2 * (i + j) by ring] at this
  have hvp : padicValNat p (i.factorial * j.factorial) ≤ i + j := by
    rw [padicValNat.mul (Nat.factorial_ne_zero i) (Nat.factorial_ne_zero j)]
    exact Nat.add_le_add (padicValNat_factorial_le p i) (padicValNat_factorial_le p j)
  exact (DivP.div_nat_of_padic (k := i + j) (e := i + j) hp
    (Nat.mul_ne_zero (Nat.factorial_ne_zero i) (Nat.factorial_ne_zero j))
    (by rwa [two_mul] at hnum) hvp).mono (by omega)

private lemma expPoly_eval_sum {ι : Type*} {p M : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, DivP p 2 (f i)) :
    DivP p M ((∏ i ∈ s, (expPoly M).eval (f i)) - (expPoly M).eval (∑ i ∈ s, f i)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      have h0 : (expPoly M).eval 0 = 1 := by
        simp only [expPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro m _ hm0; simp [zero_pow hm0]
        · intro h; simp at h
      rw [h0, sub_self]; exact DivP.zero p M hp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hfa := hf a (Finset.mem_insert_self a s)
      have hfs : DivP p 2 (∑ i ∈ s, f i) := DivP.sum hp s f fun i hi =>
        hf i (Finset.mem_insert_of_mem hi)
      have hih := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hEa : DivP p 0 ((expPoly M).eval (f a)) := by
        simp only [expPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
        refine DivP.sum hp _ _ fun m _ => ?_
        have hrew : ((m.factorial : ℚ))⁻¹ * (f a) ^ m = (f a) ^ m / (m.factorial : ℚ) := by ring
        rw [hrew]
        exact (DivP.div_nat_of_padic (k := m) (e := m) hp (Nat.factorial_ne_zero m)
          (by simpa [two_mul, mul_two] using hfa.pow hp m) (padicValNat_factorial_le p m)).mono
          (Nat.zero_le m)
      have hstep := expPoly_eval_add_sub_mul (M := M) hp hfa hfs
      have hdecomp : (expPoly M).eval (f a) * (∏ i ∈ s, (expPoly M).eval (f i)) -
          (expPoly M).eval (f a + ∑ i ∈ s, f i) =
          (expPoly M).eval (f a) * ((∏ i ∈ s, (expPoly M).eval (f i)) - (expPoly M).eval (∑ i ∈ s, f i)) +
          ((expPoly M).eval (f a) * (expPoly M).eval (∑ i ∈ s, f i) -
            (expPoly M).eval (f a + ∑ i ∈ s, f i)) := by ring
      rw [hdecomp]
      have hterm1 : DivP p M ((expPoly M).eval (f a) *
          ((∏ i ∈ s, (expPoly M).eval (f i)) - (expPoly M).eval (∑ i ∈ s, f i))) := by
        simpa [zero_add] using hEa.mul hp hih
      exact hterm1.add hp hstep

private lemma expPoly_comp_logPoly_coeff {M : ℕ} (hM : 1 ≤ M) :
    ∀ n ≤ M, ((expPoly M).comp (logPoly M)).coeff n = (1 + Polynomial.X : Polynomial ℚ).coeff n := by
  set P := (expPoly M).comp (logPoly M)
  have hL0 : (logPoly M).eval 0 = 0 := by
    simp only [logPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    rw [zero_pow (by omega), mul_zero]
  have hP0 : P.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, hL0]
    simp only [expPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro m _ hm0; simp [zero_pow hm0]
    · intro h; simp at h
  -- Derivatives: (1 + X) * (logPoly M)' = 1 - (-X)^M
  have hLderiv : (1 + Polynomial.X) * Polynomial.derivative (logPoly M) =
      1 - (-Polynomial.X : Polynomial ℚ) ^ M := by
    have hdL : Polynomial.derivative (logPoly M) =
        ∑ d ∈ Finset.range M, Polynomial.monomial d ((-1 : ℚ) ^ d) := by
      rw [logPoly, map_sum]
      refine Finset.sum_nbij (fun d => d - 1) ?_ ?_ ?_ ?_
      · intro d hd; simp only [Finset.mem_Icc, Finset.mem_range] at hd ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega
      · intro k hk; simp only [Finset.mem_coe, Finset.mem_range] at hk
        exact ⟨k + 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
      · intro d hd; simp only [Finset.mem_Icc] at hd
        rw [Polynomial.derivative_monomial]
        have hdne : (d : ℚ) ≠ 0 := by exact_mod_cast (show 0 < d by omega).ne'
        congr 1; field_simp
    rw [hdL]
    have hcoeff_sum : ∀ k : ℕ,
        (∑ d ∈ Finset.range M, Polynomial.monomial d ((-1 : ℚ) ^ d)).coeff k =
        if k < M then (-1 : ℚ) ^ k else 0 := by
      intro k
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial]
      split_ifs with hk
      · rw [Finset.sum_eq_single k]
        · simp
        · intro d _ hdk; simp [hdk]
        · intro h; exact absurd (Finset.mem_range.mpr hk) h
      · exact Finset.sum_eq_zero fun d hd => if_neg (by rw [Finset.mem_range] at hd; omega)
    have hcoeff_negX : ∀ k : ℕ,
        ((-Polynomial.X : Polynomial ℚ) ^ M).coeff k = if k = M then (-1 : ℚ) ^ M else 0 := by
      intro k
      rw [show (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1) * Polynomial.X by simp,
        mul_pow, ← map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with h1 <;> try omega
      · simp
      · simp
    ext k
    rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      hcoeff_sum, hcoeff_negX]
    cases k with
    | zero =>
        rw [Polynomial.coeff_X_mul_zero, add_zero, if_pos (by omega), if_pos rfl,
          if_neg (by omega), pow_zero, sub_zero]
    | succ k =>
        rw [Polynomial.coeff_X_mul, hcoeff_sum, if_neg (Nat.succ_ne_zero k), zero_sub]
        split_ifs with h1 h2 h3 <;> try omega
        · rw [pow_succ]; ring
        · have : k + 1 = M := by omega
          subst this; rw [pow_succ]; ring
        · ring
  -- Also (expPoly M)' = expPoly M - monomial M (1/M!)
  have hEderiv : Polynomial.derivative (expPoly M) =
      expPoly M - Polynomial.monomial M (((M.factorial : ℚ))⁻¹) := by
    rw [expPoly, map_sum, Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, Polynomial.monomial_zero_left,
      Polynomial.derivative_C, add_zero]
    rw [Finset.sum_range_succ (fun m => Polynomial.monomial m (((m.factorial : ℚ))⁻¹)) M,
      add_sub_cancel_right]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.derivative_monomial]
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h1 : (m : ℚ) + 1 ≠ 0 := by positivity
    congr 1; field_simp
  -- (1 + X) * P' = (P - (logPoly M)^M / M!) * (1 - (-X)^M)
  have hode : (1 + Polynomial.X) * Polynomial.derivative P =
      (P - Polynomial.C (((M.factorial : ℚ))⁻¹) * (logPoly M) ^ M) *
        (1 - (-Polynomial.X : Polynomial ℚ) ^ M) := by
    have hchain : Polynomial.derivative P =
        ((Polynomial.derivative (expPoly M)).comp (logPoly M)) * Polynomial.derivative (logPoly M) := by
      rw [mul_comm]; exact Polynomial.derivative_comp (expPoly M) (logPoly M)
    rw [hchain, ← mul_assoc, mul_comm (1 + Polynomial.X) _, mul_assoc, hLderiv, hEderiv]
    simp only [Polynomial.sub_comp, Polynomial.monomial_comp]
    rfl
  -- Coefficient recursion for k < M: (k + 1) * P.coeff (k + 1) = (1 - k) * P.coeff k
  have hX_dvd_L : Polynomial.X ∣ logPoly M := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, hL0]
  have hXM_dvd : Polynomial.X ^ M ∣ (logPoly M) ^ M := pow_dvd_pow_of_dvd hX_dvd_L M
  have hrec : ∀ k < M, ((k + 1 : ℕ) : ℚ) * P.coeff (k + 1) = (1 - (k : ℚ)) * P.coeff k := by
    intro k hk
    have hcoeff := congrArg (fun Q => Polynomial.coeff Q k) hode
    have hLHS : ((1 + Polynomial.X) * Polynomial.derivative P).coeff k =
        ((k + 1 : ℕ) : ℚ) * P.coeff (k + 1) + (k : ℚ) * P.coeff k := by
      rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_derivative]
      cases k with
      | zero => simp
      | succ k =>
          rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
          push_cast; ring
    have hRHS : ((P - Polynomial.C (((M.factorial : ℚ))⁻¹) * (logPoly M) ^ M) *
        (1 - (-Polynomial.X : Polynomial ℚ) ^ M)).coeff k = P.coeff k := by
      have hterm1 : (Polynomial.C (((M.factorial : ℚ))⁻¹) * (logPoly M) ^ M).coeff k = 0 := by
        rcases hXM_dvd with ⟨Q, hQ⟩
        rw [hQ, ← mul_assoc, mul_comm (Polynomial.C _) (Polynomial.X ^ M), mul_assoc,
          Polynomial.coeff_X_pow_mul']
        exact if_neg (by omega)
      have hterm2 : ∀ A : Polynomial ℚ, (A * (-Polynomial.X : Polynomial ℚ) ^ M).coeff k = 0 := by
        intro A
        rw [show (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1) * Polynomial.X by simp,
          mul_pow, ← map_pow, mul_comm (Polynomial.C _) (Polynomial.X ^ M), ← mul_assoc,
          mul_comm A (Polynomial.X ^ M), mul_assoc, Polynomial.coeff_X_pow_mul']
        exact if_neg (by omega)
      rw [mul_sub, mul_one, Polynomial.coeff_sub, hterm2, sub_zero, Polynomial.coeff_sub, hterm1, sub_zero]
    rw [hLHS, hRHS] at hcoeff
    linarith
  intro n hn
  induction n with
  | zero => simp [hP0]
  | succ n ih =>
      have hrec_n := hrec n (by omega)
      have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      cases n with
      | zero =>
          simp only [Nat.cast_zero, sub_zero, one_mul, hP0] at hrec_n
          have hP1 : P.coeff 1 = 1 := by
            have : (1 : ℚ) * P.coeff 1 = 1 := by simpa using hrec_n
            linarith
          rw [hP1, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
          norm_num
      | succ n =>
          have ih' := ih (by omega)
          cases n with
          | zero =>
              simp only [Nat.zero_add, Nat.cast_one, sub_self, zero_mul] at hrec_n
              have h0 : P.coeff 2 = 0 := (mul_eq_zero.mp hrec_n).resolve_left hne
              rw [h0, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
              norm_num
          | succ n =>
              have hprev : P.coeff (n + 2) = 0 := by
                rw [ih', Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
                simp
              rw [hprev, mul_zero] at hrec_n
              have h0 : P.coeff (n + 3) = 0 := (mul_eq_zero.mp hrec_n).resolve_left hne
              rw [h0, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
              simp

private lemma expPoly_logPoly_divP {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M)
    {x : ℚ} (hx : DivP p 2 x) :
    DivP p M ((expPoly M).eval ((logPoly M).eval x) - (1 + x)) := by
  have : Fact p.Prime := ⟨hp⟩
  -- Write x = p^2 * u with DivP p 0 u
  rcases hx with ⟨a, b, hpb, hb, heq⟩
  set u : ℚ := (a : ℚ) / (b : ℚ)
  have hu : DivP p 0 u := ⟨a, b, hpb, hb, by
    have hbne : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    simp [u, hbne]⟩
  have hxu : x = (p : ℚ) ^ 2 * u := by
    have hbne : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    apply mul_right_cancel₀ hbne
    rw [heq]; simp [u]; field_simp
  set P := (expPoly M).comp (logPoly M)
  -- Show (P.coeff n * p^(2*n)) has DivP p n for ALL n!
  have hscaled : ∀ n : ℕ, DivP p n (P.coeff n * (p : ℚ) ^ (2 * n)) := by
    -- Let F := (logPoly M).comp (C (p^2) * X) / p; show DivP p n (F.coeff n) for all n
    set F : Polynomial ℚ :=
      ∑ d ∈ Finset.Icc 1 M,
        Polynomial.monomial d (((-1 : ℚ) ^ (d - 1)) * (p : ℚ) ^ (2 * d - 1) / (d : ℚ))
    have hF_coeff : ∀ n : ℕ, DivP p n (F.coeff n) := by
      intro n
      dsimp only [F]
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial]
      by_cases hn : n ∈ Finset.Icc 1 M
      · rw [Finset.sum_eq_single n]
        · rw [if_pos rfl]
          rw [Finset.mem_Icc] at hn
          have hnum : DivP p (2 * n - 1) (((-1 : ℚ) ^ (n - 1)) * (p : ℚ) ^ (2 * n - 1)) := by
            have h1 := DivP.int_zero p hp ((-1 : ℤ) ^ (n - 1))
            have h2 : DivP p (2 * n - 1) ((p : ℚ) ^ (2 * n - 1)) := by
              simpa using DivP.of_nat_dvd (k := 2 * n - 1) hp (dvd_refl (p ^ (2 * n - 1)))
            simpa using h1.mul hp h2
          exact DivP.div_nat_of_padic (k := n) (e := n - 1) hp (by omega)
            (by rwa [show n + (n - 1) = 2 * n - 1 by omega]) (padicValNat_le_pred hp hn.1)
        · intro d _ hdn; exact if_neg hdn
        · intro h; exact absurd hn h
      · rw [Finset.sum_eq_zero]
        · exact DivP.zero p n hp
        · intro d hd; exact if_neg (fun h => by subst h; exact hn hd)
    have hF_pow : ∀ m n : ℕ, DivP p n ((F ^ m).coeff n) := by
      intro m
      induction m with
      | zero =>
          intro n; simp only [pow_zero, Polynomial.coeff_one]
          split_ifs with h
          · subst h; exact DivP.nat_zero p hp 1
          · exact DivP.zero p n hp
      | succ m ih =>
          intro n
          rw [pow_succ, Polynomial.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (F ^ m).coeff a * F.coeff b)]
          refine DivP.sum hp _ _ fun i hi => ?_
          rw [Finset.mem_range] at hi
          have hadd : i + (n - i) = n := by omega
          have hmul := (ih i).mul hp (hF_coeff (n - i))
          rwa [hadd] at hmul
    -- Relate P.comp (C (p^2) * X) to sum_{m=0}^M (p^m / m!) * F^m
    have hL_comp : (logPoly M).comp (Polynomial.C ((p : ℚ) ^ 2) * Polynomial.X) =
        Polynomial.C (p : ℚ) * F := by
      simp only [logPoly, F, Polynomial.sum_comp, Polynomial.monomial_comp,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_Icc] at hd
      rw [mul_pow, ← map_pow, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      congr 2
      have hd1 : 2 * d = (2 * d - 1) + 1 := by omega
      have hpow : ((p : ℚ) ^ 2) ^ d = (p : ℚ) * (p : ℚ) ^ (2 * d - 1) := by
        conv_lhs => rw [← pow_mul, hd1, pow_succ']
      rw [hpow]; ring
    have hP_comp : P.comp (Polynomial.C ((p : ℚ) ^ 2) * Polynomial.X) =
        ∑ m ∈ Finset.range (M + 1),
          Polynomial.C ((p : ℚ) ^ m / (m.factorial : ℚ)) * F ^ m := by
      dsimp only [P]
      rw [Polynomial.comp_assoc, hL_comp]
      simp only [expPoly, Polynomial.sum_comp, Polynomial.monomial_comp]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, div_eq_inv_mul]
    intro n
    have hcoeff_eq : P.coeff n * (p : ℚ) ^ (2 * n) =
        (P.comp (Polynomial.C ((p : ℚ) ^ 2) * Polynomial.X)).coeff n := by
      rw [coeff_comp_C_mul_X, pow_mul]
    rw [hcoeff_eq, hP_comp, Polynomial.finsetSum_coeff]
    refine DivP.sum hp _ _ fun m _ => ?_
    rw [Polynomial.coeff_C_mul]
    have hfac : DivP p 0 ((p : ℚ) ^ m / (m.factorial : ℚ)) := by
      have hnum : DivP p m ((p : ℚ) ^ m) := by
        simpa using DivP.of_nat_dvd (k := m) hp (dvd_refl (p ^ m))
      exact DivP.div_nat_of_padic (k := 0) (e := m) hp (Nat.factorial_ne_zero m)
        (by simpa using hnum) (padicValNat_factorial_le p m)
    simpa [zero_add] using hfac.mul hp (hF_pow m n)
  -- Evaluate P at x = p^2 * u and subtract (1 + x)
  have heval : (expPoly M).eval ((logPoly M).eval x) - (1 + x) =
      (P - (1 + Polynomial.X)).eval x := by
    simp [P, Polynomial.eval_sub, Polynomial.eval_comp]
  rw [heval, Polynomial.eval_eq_sum_range]
  refine DivP.sum hp _ _ fun n _ => ?_
  by_cases hn : n ≤ M
  · rw [Polynomial.coeff_sub, expPoly_comp_logPoly_coeff hM n hn, sub_self, zero_mul]
    exact DivP.zero p M hp
  · have hnM : M < n := Nat.lt_of_not_le hn
    have h1x : (1 + Polynomial.X : Polynomial ℚ).coeff n = 0 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
      rw [if_neg (by omega), if_neg (by omega), add_zero]
    rw [Polynomial.coeff_sub, h1x, sub_zero, hxu, mul_pow, ← pow_mul, ← mul_assoc]
    have hterm := (hscaled n).mul hp (hu.pow hp n)
    simpa [mul_zero, add_zero] using hterm.mono hnM.le

private lemma kazandzidis_aux_phi {p a b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hb0 : 0 < b) (hba : b < a) :
    let h := (p - 1) / 2
    let Phi (n : ℕ) : ℚ :=
      ∏ k ∈ Finset.range n, ∏ j ∈ Finset.Icc 1 h,
        (1 + (p : ℚ) ^ 2 * ((k : ℚ) * ((k : ℚ) + 1)) / ((j : ℚ) * ((p - j : ℕ) : ℚ)))
    DivP p (3 + padicValNat p (a * b * (a - b))) (Phi a - Phi b * Phi (a - b)) := by
  have : Fact p.Prime := ⟨hp⟩
  intro h Phi
  set K := 3 + padicValNat p (a * b * (a - b))
  set M := K
  have hM : 1 ≤ M := by omega
  let term (k j : ℕ) : ℚ :=
    (p : ℚ) ^ 2 * ((k : ℚ) * ((k : ℚ) + 1)) / ((j : ℚ) * ((p - j : ℕ) : ℚ))
  have hterm_divP : ∀ k j, j ∈ Finset.Icc 1 h → DivP p 2 (term k j) := by
    intro k j hj
    rw [Finset.mem_Icc] at hj
    have hjp : ¬ p ∣ j := Nat.not_dvd_of_pos_of_lt hj.1 (by omega)
    have hpjp : ¬ p ∣ (p - j) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hden : ¬ p ∣ (j * (p - j)) := fun hd => (hp.dvd_mul.mp hd).elim hjp hpjp
    have hinv : DivP p 0 (((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹) := by
      simpa using DivP.inv_nat hden (Nat.mul_pos hj.1 (by omega))
    have hnum : DivP p 2 ((p : ℚ) ^ 2 * ((k : ℚ) * ((k : ℚ) + 1))) := by
      have h1 : DivP p 2 ((p : ℚ) ^ 2) := by
        simpa using DivP.of_nat_dvd (k := 2) hp (dvd_refl (p ^ 2))
      have h2 := DivP.nat_zero p hp (k * (k + 1))
      simpa [Nat.cast_mul, Nat.cast_add] using h1.mul hp h2
    have hrew : term k j = ((p : ℚ) ^ 2 * ((k : ℚ) * ((k : ℚ) + 1))) *
        (((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹) := by simp [term, div_eq_mul_inv]
    rw [hrew]; simpa using hnum.mul hp hinv
  -- Show for any n, Phi n ≡ expPoly M (sum_{k<n} sum_{j=1..h} logPoly M (term k j)) (mod p^M)
  have hPhi_approx : ∀ n : ℕ,
      DivP p M (Phi n - (expPoly M).eval
        (∑ k ∈ Finset.range n, ∑ j ∈ Finset.Icc 1 h, (logPoly M).eval (term k j))) := by
    intro n
    have hprod_eq : Phi n =
        ∏ kj ∈ Finset.range n ×ˢ Finset.Icc 1 h, (1 + term kj.1 kj.2) := by
      simp only [Phi, term, Finset.prod_product]
    have hsum_eq : (∑ k ∈ Finset.range n, ∑ j ∈ Finset.Icc 1 h, (logPoly M).eval (term k j)) =
        ∑ kj ∈ Finset.range n ×ˢ Finset.Icc 1 h, (logPoly M).eval (term kj.1 kj.2) := by
      rw [Finset.sum_product]
    rw [hprod_eq, hsum_eq]
    -- Step 1: replace each (1 + term) by expPoly M (logPoly M (term))
    have hlog_divP : ∀ kj ∈ Finset.range n ×ˢ Finset.Icc 1 h,
        DivP p 2 ((logPoly M).eval (term kj.1 kj.2)) := by
      intro ⟨k, j⟩ hkj
      rw [Finset.mem_product] at hkj
      have ht := hterm_divP k j hkj.2
      simp only [logPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
      refine DivP.sum hp _ _ fun d hd => ?_
      rw [Finset.mem_Icc] at hd
      have hrew : (-1 : ℚ) ^ (d - 1) / (d : ℚ) * (term k j) ^ d =
          ((-1 : ℚ) ^ (d - 1) * (term k j) ^ d) / (d : ℚ) := by ring
      rw [hrew]
      have hnum : DivP p (2 * d) ((-1 : ℚ) ^ (d - 1) * (term k j) ^ d) := by
        have h1 := DivP.int_zero p hp ((-1 : ℤ) ^ (d - 1))
        have h2 := ht.pow hp d
        simpa [mul_comm] using h1.mul hp h2
      have hvp : padicValNat p d ≤ 2 * d - 2 := by
        have := padicValNat_le_pred hp hd.1; omega
      exact DivP.div_nat_of_padic (k := 2) (e := 2 * d - 2) hp (by omega)
        (by rwa [show 2 + (2 * d - 2) = 2 * d by omega]) hvp
    have hstep1 : DivP p M ((∏ kj ∈ Finset.range n ×ˢ Finset.Icc 1 h, (1 + term kj.1 kj.2)) -
        ∏ kj ∈ Finset.range n ×ˢ Finset.Icc 1 h,
          (expPoly M).eval ((logPoly M).eval (term kj.1 kj.2))) := by
      -- Induction on any finset S ⊆ range n ×ˢ Icc 1 h
      have hgen : ∀ (S : Finset (ℕ × ℕ)),
          (∀ kj ∈ S, DivP p 2 (term kj.1 kj.2)) →
          DivP p M ((∏ kj ∈ S, (1 + term kj.1 kj.2)) -
            ∏ kj ∈ S, (expPoly M).eval ((logPoly M).eval (term kj.1 kj.2))) := by
        classical
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp [DivP.zero p M hp]
        | @insert x S hx ih =>
            intro hS
            rw [Finset.prod_insert hx, Finset.prod_insert hx]
            have htx := hS x (Finset.mem_insert_self x S)
            have hdx := (expPoly_logPoly_divP hp hM htx).neg
            have h1x : DivP p 0 (1 + term x.1 x.2) :=
              (DivP.nat_zero p hp 1).add hp (htx.mono (Nat.zero_le 2))
            have hprod_0 : DivP p 0 (∏ kj ∈ S, (expPoly M).eval ((logPoly M).eval (term kj.1 kj.2))) := by
              have hprod_gen : ∀ (T : Finset (ℕ × ℕ)),
                  (∀ kj ∈ T, DivP p 2 (term kj.1 kj.2)) →
                  DivP p 0 (∏ kj ∈ T, (expPoly M).eval ((logPoly M).eval (term kj.1 kj.2))) := by
                intro T
                induction T using Finset.induction_on with
                | empty => intro _; simpa using DivP.nat_zero p hp 1
                | @insert y U hy ihU =>
                    intro hU
                    rw [Finset.prod_insert hy]
                    have hy2 := hU y (Finset.mem_insert_self y U)
                    have hdiff := expPoly_logPoly_divP hp hM hy2
                    have hbase : DivP p 0 (1 + term y.1 y.2) :=
                      (DivP.nat_zero p hp 1).add hp (hy2.mono (Nat.zero_le 2))
                    have hy0 : DivP p 0 ((expPoly M).eval ((logPoly M).eval (term y.1 y.2))) := by
                      simpa using (hdiff.mono (Nat.zero_le M)).add hp hbase
                    simpa using hy0.mul hp (ihU fun z hz => hU z (Finset.mem_insert_of_mem hz))
              exact hprod_gen S fun kj hkj => hS kj (Finset.mem_insert_of_mem hkj)
            have hih := ih fun kj hkj => hS kj (Finset.mem_insert_of_mem hkj)
            have hdecomp : (1 + term x.1 x.2) * (∏ kj ∈ S, (1 + term kj.1 kj.2)) -
                (expPoly M).eval ((logPoly M).eval (term x.1 x.2)) *
                  (∏ kj ∈ S, (expPoly M).eval ((logPoly M).eval (term kj.1 kj.2))) =
                (1 + term x.1 x.2) *
                  ((∏ kj ∈ S, (1 + term kj.1 kj.2)) -
                    ∏ kj ∈ S, (expPoly M).eval ((logPoly M).eval (term kj.1 kj.2))) +
                ((1 + term x.1 x.2) - (expPoly M).eval ((logPoly M).eval (term x.1 x.2))) *
                  (∏ kj ∈ S, (expPoly M).eval ((logPoly M).eval (term kj.1 kj.2))) := by ring
            rw [hdecomp]
            have hdx' : DivP p M ((1 + term x.1 x.2) -
                (expPoly M).eval ((logPoly M).eval (term x.1 x.2))) := by
              simpa [neg_sub] using hdx
            have ht1 : DivP p M ((1 + term x.1 x.2) *
                ((∏ kj ∈ S, (1 + term kj.1 kj.2)) -
                  ∏ kj ∈ S, (expPoly M).eval ((logPoly M).eval (term kj.1 kj.2)))) := by
              simpa [zero_add] using h1x.mul hp hih
            have ht2 : DivP p M (((1 + term x.1 x.2) -
                (expPoly M).eval ((logPoly M).eval (term x.1 x.2))) *
                (∏ kj ∈ S, (expPoly M).eval ((logPoly M).eval (term kj.1 kj.2)))) := by
              simpa [add_zero] using hdx'.mul hp hprod_0
            exact ht1.add hp ht2
      exact hgen _ fun ⟨k, j⟩ hkj => hterm_divP k j (Finset.mem_product.mp hkj).2
    have hstep2 := expPoly_eval_sum (M := M) hp _ _ hlog_divP
    have := hstep1.add hp hstep2
    simpa using this
  -- Define L(n) = sum_{k<n} sum_{j=1..h} logPoly M (term k j)
  let L (n : ℕ) : ℚ :=
    ∑ k ∈ Finset.range n, ∑ j ∈ Finset.Icc 1 h, (logPoly M).eval (term k j)
  have hL_divP2 : ∀ n, DivP p 2 (L n) := by
    intro n
    refine DivP.sum hp _ _ fun k _ => DivP.sum hp _ _ fun j hj => ?_
    have ht := hterm_divP k j hj
    simp only [logPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    refine DivP.sum hp _ _ fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    have hrew : (-1 : ℚ) ^ (d - 1) / (d : ℚ) * (term k j) ^ d =
        ((-1 : ℚ) ^ (d - 1) * (term k j) ^ d) / (d : ℚ) := by ring
    rw [hrew]
    have hnum : DivP p (2 * d) ((-1 : ℚ) ^ (d - 1) * (term k j) ^ d) := by
      simpa [mul_comm] using (DivP.int_zero p hp ((-1 : ℤ) ^ (d - 1))).mul hp (ht.pow hp d)
    have hvp : padicValNat p d ≤ 2 * d - 2 := by
      have := padicValNat_le_pred hp hd.1; omega
    exact DivP.div_nat_of_padic (k := 2) (e := 2 * d - 2) hp (by omega)
      (by rwa [show 2 + (2 * d - 2) = 2 * d by omega]) hvp
  -- Key step: show DivP p K (L a - L b - L (a - b))
  have hDelta : DivP p K (L a - L b - L (a - b)) := by
    have hL_expand : ∀ n : ℕ, L n =
        ∑ d ∈ Finset.Icc 1 M,
          ((-1 : ℚ) ^ (d - 1) *
            (∑ j ∈ Finset.Icc 1 h, (((j : ℚ) * ((p - j : ℕ) : ℚ)) ^ d)⁻¹) *
            ((p : ℚ) ^ (2 * d) / (d : ℚ) * (sdPoly d).eval (n : ℚ))) := by
      intro n
      simp only [L, logPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
      rw [Finset.sum_comm]
      have h1 : ∀ j ∈ Finset.Icc 1 h,
          (∑ k ∈ Finset.range n, ∑ d ∈ Finset.Icc 1 M, (-1 : ℚ) ^ (d - 1) / (d : ℚ) * (term k j) ^ d) =
          ∑ d ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range n, (-1 : ℚ) ^ (d - 1) / (d : ℚ) * (term k j) ^ d :=
        fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [sdPoly_eval, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [term, div_pow, mul_pow]
      ring
    rw [hL_expand a, hL_expand b, hL_expand (a - b)]
    simp_rw [← Finset.sum_sub_distrib]
    refine DivP.sum hp _ _ fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    have hfac : ((-1 : ℚ) ^ (d - 1) * (∑ j ∈ Finset.Icc 1 h, (((j : ℚ) * ((p - j : ℕ) : ℚ)) ^ d)⁻¹) *
          ((p : ℚ) ^ (2 * d) / (d : ℚ) * (sdPoly d).eval (a : ℚ))) -
        ((-1 : ℚ) ^ (d - 1) * (∑ j ∈ Finset.Icc 1 h, (((j : ℚ) * ((p - j : ℕ) : ℚ)) ^ d)⁻¹) *
          ((p : ℚ) ^ (2 * d) / (d : ℚ) * (sdPoly d).eval (b : ℚ))) -
        ((-1 : ℚ) ^ (d - 1) * (∑ j ∈ Finset.Icc 1 h, (((j : ℚ) * ((p - j : ℕ) : ℚ)) ^ d)⁻¹) *
          ((p : ℚ) ^ (2 * d) / (d : ℚ) * (sdPoly d).eval ((a - b : ℕ) : ℚ))) =
        (-1 : ℚ) ^ (d - 1) * (∑ j ∈ Finset.Icc 1 h, (((j : ℚ) * ((p - j : ℕ) : ℚ)) ^ d)⁻¹) *
          ((p : ℚ) ^ (2 * d) / (d : ℚ) *
            ((sdPoly d).eval (a : ℚ) - (sdPoly d).eval (b : ℚ) -
              (sdPoly d).eval ((a - b : ℕ) : ℚ))) := by ring
    rw [hfac]
    have hsign : DivP p 0 ((-1 : ℚ) ^ (d - 1)) := by
      simpa using DivP.int_zero p hp ((-1 : ℤ) ^ (d - 1))
    by_cases hd1 : d = 1
    · subst hd1
      -- d = 1: sdPoly 1 (a) - sdPoly 1 (b) - sdPoly 1 (a-b) = a * b * (a - b)
      have hsd1 : ∀ n : ℕ, (sdPoly 1).eval (n : ℚ) = ((n : ℚ) ^ 3 - (n : ℚ)) / 3 := by
        intro n
        rw [sdPoly_eval]
        induction n with
        | zero => simp
        | succ n ih =>
            rw [Finset.sum_range_succ, ih]; push_cast; ring
      have hdiff1 : (sdPoly 1).eval (a : ℚ) - (sdPoly 1).eval (b : ℚ) -
          (sdPoly 1).eval ((a - b : ℕ) : ℚ) = ((a * b * (a - b) : ℕ) : ℚ) := by
        rw [hsd1 a, hsd1 b, hsd1 (a - b)]
        have hba' : ((a - b : ℕ) : ℚ) = (a : ℚ) - (b : ℚ) := Nat.cast_sub hba.le
        push_cast; rw [hba']; ring
      rw [hdiff1]
      simp only [Nat.sub_self, pow_zero, one_mul, pow_one, mul_one, Nat.cast_one, div_one]
      have hw := wolstenholme_half hp hp5
      have hp2 : DivP p 2 ((p : ℚ) ^ 2) := by
        simpa using DivP.of_nat_dvd (k := 2) hp (dvd_refl (p ^ 2))
      have hab : DivP p (padicValNat p (a * b * (a - b))) ((a * b * (a - b) : ℕ) : ℚ) :=
        DivP.of_nat_dvd hp pow_padicValNat_dvd
      have hprod := (hw.mul hp hp2).mul hp hab
      simpa [K, mul_assoc, add_comm, add_left_comm] using hprod
    · -- d >= 2: use sdPoly_diff_divP!
      have hd2 : 2 ≤ d := by omega
      have hsum_j : DivP p 0 (∑ j ∈ Finset.Icc 1 h, (((j : ℚ) * ((p - j : ℕ) : ℚ)) ^ d)⁻¹) := by
        refine DivP.sum hp _ _ fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        have hjp : ¬ p ∣ j := Nat.not_dvd_of_pos_of_lt hj.1 (by omega)
        have hpjp : ¬ p ∣ (p - j) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        have hden : ¬ p ∣ ((j * (p - j)) ^ d) := fun hdiv =>
          (hp.dvd_mul.mp (hp.dvd_of_dvd_pow hdiv)).elim hjp hpjp
        have := DivP.inv_nat hden (Nat.pow_pos (Nat.mul_pos hj.1 (by omega)))
        simpa using this
      have hsd := sdPoly_diff_divP hp hp5 hd2 hba.le hb0 hba
      simpa [K, zero_add] using (hsign.mul hp hsum_j).mul hp hsd
  -- Combine: Phi a ≡ expPoly(L a), Phi b * Phi (a-b) ≡ expPoly(L b + L (a-b)),
  -- and expPoly(L a) ≡ expPoly(L b + L (a-b)) * expPoly(Delta) ≡ expPoly(L b + L (a-b))!
  set Delta := L a - (L b + L (a - b))
  have hDelta' : DivP p K Delta := by simpa [Delta, sub_sub] using hDelta
  have hLa_eq : L a = (L b + L (a - b)) + Delta := by ring
  have hEDelta : DivP p K ((expPoly M).eval Delta - 1) := by
    simp only [expPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    rw [Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, add_sub_cancel_right]
    refine DivP.sum hp _ _ fun m _ => ?_
    cases m with
    | zero =>
        simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, pow_one, one_mul]
        exact hDelta'
    | succ m =>
        -- m + 2 >= 2: (Delta / p)^(m+2) * (p^(m+2) / (m+2)!) has DivP p ((m+2)*(K-1)) >= K
        set k := m + 2
        have hrew : ((k.factorial : ℚ))⁻¹ * Delta ^ k = Delta ^ k / (k.factorial : ℚ) := by ring
        rw [hrew]
        have hnum : DivP p (k * K) (Delta ^ k) := hDelta'.pow hp k
        have hvp : padicValNat p k.factorial ≤ k := padicValNat_factorial_le p k
        have hle : K + k ≤ k * K := by
          have hk2 : 2 ≤ k := by omega
          have hK3 : 3 ≤ K := by omega
          nlinarith
        exact DivP.div_nat_of_padic (k := K) (e := k) hp (Nat.factorial_ne_zero k)
          (hnum.mono hle) hvp
  have hE_divP0 : ∀ y : ℚ, DivP p 2 y → DivP p 0 ((expPoly M).eval y) := by
    intro y hy
    simp only [expPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    refine DivP.sum hp _ _ fun m _ => ?_
    have hrew : ((m.factorial : ℚ))⁻¹ * y ^ m = y ^ m / (m.factorial : ℚ) := by ring
    rw [hrew]
    exact (DivP.div_nat_of_padic (k := m) (e := m) hp (Nat.factorial_ne_zero m)
      (by simpa [two_mul, mul_two] using hy.pow hp m) (padicValNat_factorial_le p m)).mono
      (Nat.zero_le m)
  have hPhi_divP0 : ∀ n, DivP p 0 (Phi n) := by
    intro n
    have h1 : DivP p 0 (Phi n - (expPoly M).eval (L n)) := (hPhi_approx n).mono (Nat.zero_le M)
    have h2 := hE_divP0 (L n) (hL_divP2 n)
    simpa using h1.add hp h2
  have h1 : DivP p K (Phi a - (expPoly M).eval (L a)) := hPhi_approx a
  have h2 : DivP p K (Phi b - (expPoly M).eval (L b)) := hPhi_approx b
  have h3 : DivP p K (Phi (a - b) - (expPoly M).eval (L (a - b))) := hPhi_approx (a - b)
  have h4 := expPoly_eval_add_sub_mul (M := M) hp (hL_divP2 b) (hL_divP2 (a - b))
  have h5 := expPoly_eval_add_sub_mul (M := M) hp
    ((hL_divP2 b).add hp (hL_divP2 (a - b))) (hDelta'.mono (by omega : 2 ≤ K))
  rw [← hLa_eq] at h5
  have h6 : DivP p K ((expPoly M).eval (L b + L (a - b)) * (expPoly M).eval Delta -
      (expPoly M).eval (L b + L (a - b))) := by
    have := (hE_divP0 _ ((hL_divP2 b).add hp (hL_divP2 (a - b)))).mul hp hEDelta
    simpa [mul_sub] using this
  have h7 : DivP p K (Phi b * Phi (a - b) -
      (expPoly M).eval (L b) * (expPoly M).eval (L (a - b))) := by
    have hd : Phi b * Phi (a - b) - (expPoly M).eval (L b) * (expPoly M).eval (L (a - b)) =
        Phi b * (Phi (a - b) - (expPoly M).eval (L (a - b))) +
        (Phi b - (expPoly M).eval (L b)) * (expPoly M).eval (L (a - b)) := by ring
    rw [hd]
    have ha1 : DivP p K (Phi b * (Phi (a - b) - (expPoly M).eval (L (a - b)))) := by
      simpa [zero_add] using (hPhi_divP0 b).mul hp h3
    have ha2 : DivP p K ((Phi b - (expPoly M).eval (L b)) * (expPoly M).eval (L (a - b))) := by
      simpa [add_zero] using h2.mul hp (hE_divP0 _ (hL_divP2 (a - b)))
    exact ha1.add hp ha2
  have h5' : DivP p K ((expPoly M).eval (L a) -
      (expPoly M).eval (L b + L (a - b)) * (expPoly M).eval Delta) := by
    simpa [neg_sub] using h5.neg
  have h4' : DivP p K ((expPoly M).eval (L b + L (a - b)) -
      (expPoly M).eval (L b) * (expPoly M).eval (L (a - b))) := by
    simpa [neg_sub] using h4.neg
  have hfinal : Phi a - Phi b * Phi (a - b) =
      (Phi a - (expPoly M).eval (L a)) +
      ((expPoly M).eval (L a) - (expPoly M).eval (L b + L (a - b)) * (expPoly M).eval Delta) +
      ((expPoly M).eval (L b + L (a - b)) * (expPoly M).eval Delta -
        (expPoly M).eval (L b + L (a - b))) +
      ((expPoly M).eval (L b + L (a - b)) - (expPoly M).eval (L b) * (expPoly M).eval (L (a - b))) -
      (Phi b * Phi (a - b) - (expPoly M).eval (L b) * (expPoly M).eval (L (a - b))) := by ring
  rw [hfinal]
  exact (((h1.add hp h5').add hp h6).add hp h4').sub hp h7

private lemma factorial_mul_p_eq (p : ℕ) (hp : p.Prime) (hp_odd : p % 2 = 1) (n : ℕ) :
    (((n * p).factorial : ℚ)) =
      (n.factorial : ℚ) * (p : ℚ) ^ n * (((p - 1).factorial : ℚ) ^ n) *
      (∏ k ∈ Finset.range n, ∏ j ∈ Finset.Icc 1 ((p - 1) / 2),
        (1 + (p : ℚ) ^ 2 * ((k : ℚ) * ((k : ℚ) + 1)) / ((j : ℚ) * ((p - j : ℕ) : ℚ)))) := by
  have hp_pos : 0 < p := hp.pos
  set h := (p - 1) / 2
  have h2 : 2 * h = p - 1 := by omega
  have hpair : ∀ k : ℕ,
      (∏ j ∈ Finset.Icc 1 (p - 1), ((k * p + j : ℕ) : ℚ)) =
      ((p - 1).factorial : ℚ) *
      ∏ j ∈ Finset.Icc 1 h,
        (1 + (p : ℚ) ^ 2 * ((k : ℚ) * ((k : ℚ) + 1)) / ((j : ℚ) * ((p - j : ℕ) : ℚ))) := by
    intro k
    have hsplit : Finset.Icc 1 (p - 1) = Finset.Icc 1 h ∪ Finset.Icc (h + 1) (p - 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) (p - 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
    have hfac_split : ((p - 1).factorial : ℚ) =
        ∏ j ∈ Finset.Icc 1 h, ((j : ℚ) * ((p - j : ℕ) : ℚ)) := by
      have hprod_Icc : ((p - 1).factorial : ℚ) = ∏ j ∈ Finset.Icc 1 (p - 1), (j : ℚ) := by
        have : ∀ m : ℕ, (m.factorial : ℚ) = ∏ j ∈ Finset.Icc 1 m, (j : ℚ) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
              rw [Nat.factorial_succ, Nat.cast_mul, ih]
              have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIcc, Finset.prod_insert (by simp)]
        exact this (p - 1)
      rw [hprod_Icc, hsplit, Finset.prod_union hdisj, Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_nbij (fun j => p - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega
      · intro y hy; simp only [Finset.mem_coe, Finset.mem_Icc] at hy
        exact ⟨p - y, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
      · intro j hj; simp only [Finset.mem_Icc] at hj; congr 1; omega
    rw [hsplit, Finset.prod_union hdisj, hfac_split, ← Finset.prod_mul_distrib]
    have hsecond : (∏ j ∈ Finset.Icc (h + 1) (p - 1), ((k * p + j : ℕ) : ℚ)) =
        ∏ j ∈ Finset.Icc 1 h, ((k * p + (p - j) : ℕ) : ℚ) := by
      refine Finset.prod_nbij (fun j => p - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega
      · intro y hy; simp only [Finset.mem_coe, Finset.mem_Icc] at hy
        exact ⟨p - y, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
      · intro j hj; simp only [Finset.mem_Icc] at hj; congr 2; omega
    rw [hsecond, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hjne : (j : ℚ) ≠ 0 := by exact_mod_cast (show 0 < j by omega).ne'
    have hpjne : ((p - j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show 0 < p - j by omega).ne'
    have hsub : ((p - j : ℕ) : ℚ) = (p : ℚ) - (j : ℚ) := Nat.cast_sub (by omega)
    push_cast
    field_simp
    rw [hsub]; ring
  induction n with
  | zero => simp
  | succ n ih =>
      -- ((n+1)*p)! = (n*p)! * (prod_{j=1}^{p-1} (n*p + j)) * ((n+1)*p)
      have hstep : (((n + 1) * p).factorial : ℚ) =
          ((n * p).factorial : ℚ) * (∏ j ∈ Finset.Icc 1 (p - 1), ((n * p + j : ℕ) : ℚ)) *
          (((n + 1) * p : ℕ) : ℚ) := by
        have hblock : ∀ m : ℕ, ((n * p + m).factorial : ℚ) =
            ((n * p).factorial : ℚ) * ∏ j ∈ Finset.Icc 1 m, ((n * p + j : ℕ) : ℚ) := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
              rw [← add_assoc, Nat.factorial_succ, Nat.cast_mul, ihm]
              have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIcc, Finset.prod_insert (by simp)]; push_cast; ring
        have h1 := hblock p
        have hIp : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIp, Finset.prod_insert (by simp; omega)] at h1
        have hmul : (n + 1) * p = n * p + p := by ring
        rw [hmul, h1]; ring
      rw [hstep, ih, hpair n, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul,
        pow_succ, pow_succ]
      push_cast; ring

private theorem kazandzidis {p a b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hb0 : 0 < b) (hba : b < a) :
    DivP p (3 + padicValNat p (a * b * (a - b)) + padicValNat p (a.choose b))
      (((a * p).choose (b * p) : ℚ) - (a.choose b : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  set h := (p - 1) / 2
  let Phi (n : ℕ) : ℚ :=
    ∏ k ∈ Finset.range n, ∏ j ∈ Finset.Icc 1 h,
      (1 + (p : ℚ) ^ 2 * ((k : ℚ) * ((k : ℚ) + 1)) / ((j : ℚ) * ((p - j : ℕ) : ℚ)))
  -- Exact identity: C(ap, bp) * Phi b * Phi (a-b) = C(a, b) * Phi a
  have hident : ((a * p).choose (b * p) : ℚ) * (Phi b * Phi (a - b)) =
      (a.choose b : ℚ) * Phi a := by
    have h1 : ((a * p).choose (b * p) : ℚ) * (((b * p).factorial : ℚ) * (((a - b) * p).factorial : ℚ)) =
        ((a * p).factorial : ℚ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_right p hba.le)
      rw [← Nat.sub_mul, mul_assoc] at hnat
      exact_mod_cast hnat
    have h2 : (a.choose b : ℚ) * ((b.factorial : ℚ) * ((a - b).factorial : ℚ)) =
        (a.factorial : ℚ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hba.le
      rw [mul_assoc] at hnat
      exact_mod_cast hnat
    rw [factorial_mul_p_eq p hp hp_odd a, factorial_mul_p_eq p hp hp_odd b,
      factorial_mul_p_eq p hp hp_odd (a - b)] at h1
    have hpow_p : (p : ℚ) ^ a = (p : ℚ) ^ b * (p : ℚ) ^ (a - b) := by
      rw [← pow_add, Nat.add_sub_of_le hba.le]
    have hpow_f : (((p - 1).factorial : ℚ) ^ a) =
        (((p - 1).factorial : ℚ) ^ b) * (((p - 1).factorial : ℚ) ^ (a - b)) := by
      rw [← pow_add, Nat.add_sub_of_le hba.le]
    rw [← h2, hpow_p, hpow_f] at h1
    have hne1 : (b.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero b
    have hne2 : ((a - b).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (a - b)
    have hne3 : (p : ℚ) ^ b ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    have hne4 : (p : ℚ) ^ (a - b) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    have hne5 : (((p - 1).factorial : ℚ) ^ b) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero (p - 1))
    have hne6 : (((p - 1).factorial : ℚ) ^ (a - b)) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero (p - 1))
    set C := (b.factorial : ℚ) * ((a - b).factorial : ℚ) * (p : ℚ) ^ b * (p : ℚ) ^ (a - b) *
      (((p - 1).factorial : ℚ) ^ b) * (((p - 1).factorial : ℚ) ^ (a - b))
    have hCne : C ≠ 0 := by positivity
    have h1' : (((a * p).choose (b * p) : ℚ) * (Phi b * Phi (a - b))) * C =
        ((a.choose b : ℚ) * Phi a) * C := by
      calc (((a * p).choose (b * p) : ℚ) * (Phi b * Phi (a - b))) * C
          = ((a * p).choose (b * p) : ℚ) *
              (((b.factorial : ℚ) * (p : ℚ) ^ b * ((p - 1).factorial : ℚ) ^ b * Phi b) *
               (((a - b).factorial : ℚ) * (p : ℚ) ^ (a - b) * ((p - 1).factorial : ℚ) ^ (a - b) *
                 Phi (a - b))) := by simp only [C]; ring
        _ = (a.choose b : ℚ) * ((b.factorial : ℚ) * ((a - b).factorial : ℚ)) *
              ((p : ℚ) ^ b * (p : ℚ) ^ (a - b)) *
              (((p - 1).factorial : ℚ) ^ b * ((p - 1).factorial : ℚ) ^ (a - b)) * Phi a := h1
        _ = ((a.choose b : ℚ) * Phi a) * C := by simp only [C]; ring
    exact mul_right_cancel₀ hCne h1'
  -- Phi b * Phi (a-b) is a p-adic unit (equiv 1 mod p^2)
  have hPhi_unit : ∀ n, DivP p 1 (Phi n - 1) := by
    intro n
    have hprod_eq : Phi n = ∏ kj ∈ Finset.range n ×ˢ Finset.Icc 1 h,
        (1 + (p : ℚ) ^ 2 * ((kj.1 : ℚ) * ((kj.1 : ℚ) + 1)) /
          ((kj.2 : ℚ) * ((p - kj.2 : ℕ) : ℚ))) := by
      simp only [Phi, Finset.prod_product]
    rw [hprod_eq]
    refine (DivP.prod_one_add (k := 2) hp _ _ fun ⟨k, j⟩ hkj => ?_).mono (by omega)
    rw [Finset.mem_product, Finset.mem_Icc] at hkj
    have hjp : ¬ p ∣ j := Nat.not_dvd_of_pos_of_lt hkj.2.1 (by omega)
    have hpjp : ¬ p ∣ (p - j) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hden : ¬ p ∣ (j * (p - j)) := fun hd => (hp.dvd_mul.mp hd).elim hjp hpjp
    have hinv : DivP p 0 (((j : ℚ) * ((p - j : ℕ) : ℚ))⁻¹) := by
      simpa using DivP.inv_nat hden (Nat.mul_pos hkj.2.1 (by omega))
    have hnum : DivP p 2 ((p : ℚ) ^ 2 * ((k : ℚ) * ((k : ℚ) + 1))) := by
      have h1 : DivP p 2 ((p : ℚ) ^ 2) := by
        simpa using DivP.of_nat_dvd (k := 2) hp (dvd_refl (p ^ 2))
      have h2 := DivP.nat_zero p hp (k * (k + 1))
      simpa [Nat.cast_mul, Nat.cast_add] using h1.mul hp h2
    rw [div_eq_mul_inv]; simpa using hnum.mul hp hinv
  have hprod_unit : DivP p 0 ((Phi b * Phi (a - b))⁻¹) := by
    have h1 := hPhi_unit b
    have h2 := hPhi_unit (a - b)
    have h3 : DivP p 1 (Phi b * Phi (a - b) - 1) := by
      have hd : Phi b * Phi (a - b) - 1 =
          (Phi b - 1) + (Phi (a - b) - 1) + (Phi b - 1) * (Phi (a - b) - 1) := by ring
      rw [hd]
      exact (h1.add hp h2).add hp ((h1.mul hp h2).mono (by omega))
    exact DivP.unit_inv hp h3
  have hPhi_ne : Phi b * Phi (a - b) ≠ 0 := by
    intro h0
    rcases hprod_unit with ⟨_, _, _, _, heq⟩
    have h1 := hPhi_unit b
    have h2 := hPhi_unit (a - b)
    have h3 : DivP p 1 (Phi b * Phi (a - b) - 1) := by
      have hd : Phi b * Phi (a - b) - 1 =
          (Phi b - 1) + (Phi (a - b) - 1) + (Phi b - 1) * (Phi (a - b) - 1) := by ring
      rw [hd]; exact (h1.add hp h2).add hp ((h1.mul hp h2).mono (by omega))
    rw [h0, zero_sub] at h3
    have h4 := DivP.to_int_dvd hp (a := -1) (by simpa using h3)
    have h5 : p ∣ 1 := by
      have : (p : ℤ) ∣ 1 := by simpa using dvd_neg.mp h4
      exact Int.ofNat_dvd.mp this
    exact hp.not_dvd_one h5
  have hdiff_eq : ((a * p).choose (b * p) : ℚ) - (a.choose b : ℚ) =
      (a.choose b : ℚ) * (Phi a - Phi b * Phi (a - b)) * (Phi b * Phi (a - b))⁻¹ := by
    have : (((a * p).choose (b * p) : ℚ) - (a.choose b : ℚ)) * (Phi b * Phi (a - b)) =
        (a.choose b : ℚ) * (Phi a - Phi b * Phi (a - b)) := by
      rw [sub_mul, hident, mul_sub]
    rw [← this, mul_inv_cancel_right₀ hPhi_ne]
  rw [hdiff_eq]
  have hcab : DivP p (padicValNat p (a.choose b)) (a.choose b : ℚ) :=
    DivP.of_nat_dvd hp pow_padicValNat_dvd
  have hphi := kazandzidis_aux_phi hp hp5 hb0 hba
  have hres := (hcab.mul hp hphi).mul hp hprod_unit
  simpa [add_comm, add_left_comm, add_assoc] using hres

/-! ### Part 4: Eisenstein Ring ℤ[λ] (λ² - λ + 1 = 0) and Trace -/

private structure Eisen where
  re : ℤ
  im : ℤ

private lemma Eisen.mk_eq {x y : Eisen} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; congr

private def Eisen.eZero : Eisen := ⟨0, 0⟩
private def Eisen.eOne : Eisen := ⟨1, 0⟩
private def Eisen.eAdd (x y : Eisen) : Eisen := ⟨x.re + y.re, x.im + y.im⟩
private def Eisen.eNeg (x : Eisen) : Eisen := ⟨-x.re, -x.im⟩
private def Eisen.eSub (x y : Eisen) : Eisen := ⟨x.re - y.re, x.im - y.im⟩
private def Eisen.eMul (x y : Eisen) : Eisen :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩

private instance : CommRing Eisen where
  zero := Eisen.eZero
  one := Eisen.eOne
  add := Eisen.eAdd
  neg := Eisen.eNeg
  sub := Eisen.eSub
  mul := Eisen.eMul
  add_assoc a b c := by
    apply Eisen.mk_eq
    · change (a.re + b.re) + c.re = a.re + (b.re + c.re); ring
    · change (a.im + b.im) + c.im = a.im + (b.im + c.im); ring
  zero_add a := by
    apply Eisen.mk_eq
    · change 0 + a.re = a.re; ring
    · change 0 + a.im = a.im; ring
  add_zero a := by
    apply Eisen.mk_eq
    · change a.re + 0 = a.re; ring
    · change a.im + 0 = a.im; ring
  nsmul n x := ⟨(n : ℤ) * x.re, (n : ℤ) * x.im⟩
  nsmul_zero x := by
    apply Eisen.mk_eq
    · change (0 : ℤ) * x.re = 0; ring
    · change (0 : ℤ) * x.im = 0; ring
  nsmul_succ n x := by
    apply Eisen.mk_eq
    · change ((n + 1 : ℕ) : ℤ) * x.re = (n : ℤ) * x.re + x.re; push_cast; ring
    · change ((n + 1 : ℕ) : ℤ) * x.im = (n : ℤ) * x.im + x.im; push_cast; ring
  add_comm a b := by
    apply Eisen.mk_eq
    · change a.re + b.re = b.re + a.re; ring
    · change a.im + b.im = b.im + a.im; ring
  zsmul n x := ⟨n * x.re, n * x.im⟩
  zsmul_zero' x := by
    apply Eisen.mk_eq
    · change (0 : ℤ) * x.re = 0; ring
    · change (0 : ℤ) * x.im = 0; ring
  zsmul_succ' n x := by
    apply Eisen.mk_eq
    · change ((n + 1 : ℕ) : ℤ) * x.re = (n : ℤ) * x.re + x.re; push_cast; ring
    · change ((n + 1 : ℕ) : ℤ) * x.im = (n : ℤ) * x.im + x.im; push_cast; ring
  zsmul_neg' n x := by
    apply Eisen.mk_eq
    · change Int.negSucc n * x.re = -(((n + 1 : ℕ) : ℤ) * x.re)
      rw [Int.negSucc_eq]; push_cast; ring
    · change Int.negSucc n * x.im = -(((n + 1 : ℕ) : ℤ) * x.im)
      rw [Int.negSucc_eq]; push_cast; ring
  neg_add_cancel a := by
    apply Eisen.mk_eq
    · change -a.re + a.re = 0; ring
    · change -a.im + a.im = 0; ring
  sub_eq_add_neg a b := by
    apply Eisen.mk_eq
    · change a.re - b.re = a.re + -b.re; ring
    · change a.im - b.im = a.im + -b.im; ring
  mul_assoc a b c := by
    apply Eisen.mk_eq
    · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re + a.im * b.im) * c.im =
        a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re + b.im * c.im)
      ring
    · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re + a.im * b.im) * c.re +
        (a.re * b.im + a.im * b.re + a.im * b.im) * c.im =
        a.re * (b.re * c.im + b.im * c.re + b.im * c.im) + a.im * (b.re * c.re - b.im * c.im) +
        a.im * (b.re * c.im + b.im * c.re + b.im * c.im)
      ring
  one_mul a := by
    apply Eisen.mk_eq
    · change 1 * a.re - 0 * a.im = a.re; ring
    · change 1 * a.im + 0 * a.re + 0 * a.im = a.im; ring
  mul_one a := by
    apply Eisen.mk_eq
    · change a.re * 1 - a.im * 0 = a.re; ring
    · change a.re * 0 + a.im * 1 + a.im * 0 = a.im; ring
  left_distrib a b c := by
    apply Eisen.mk_eq
    · change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
        (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
      ring
    · change a.re * (b.im + c.im) + a.im * (b.re + c.re) + a.im * (b.im + c.im) =
        (a.re * b.im + a.im * b.re + a.im * b.im) + (a.re * c.im + a.im * c.re + a.im * c.im)
      ring
  right_distrib a b c := by
    apply Eisen.mk_eq
    · change (a.re + b.re) * c.re - (a.im + b.im) * c.im =
        (a.re * c.re - a.im * c.im) + (b.re * c.re - b.im * c.im)
      ring
    · change (a.re + b.re) * c.im + (a.im + b.im) * c.re + (a.im + b.im) * c.im =
        (a.re * c.im + a.im * c.re + a.im * c.im) + (b.re * c.im + b.im * c.re + b.im * c.im)
      ring
  zero_mul a := by
    apply Eisen.mk_eq
    · change 0 * a.re - 0 * a.im = 0; ring
    · change 0 * a.im + 0 * a.re + 0 * a.im = 0; ring
  mul_zero a := by
    apply Eisen.mk_eq
    · change a.re * 0 - a.im * 0 = 0; ring
    · change a.re * 0 + a.im * 0 + a.im * 0 = 0; ring
  mul_comm a b := by
    apply Eisen.mk_eq
    · change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im; ring
    · change a.re * b.im + a.im * b.re + a.im * b.im = b.re * a.im + b.im * a.re + b.im * a.im; ring
  natCast n := ⟨(n : ℤ), 0⟩
  natCast_zero := by apply Eisen.mk_eq <;> rfl
  natCast_succ n := by
    apply Eisen.mk_eq
    · change ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1; push_cast; ring
    · change (0 : ℤ) = 0 + 0; ring
  intCast z := ⟨z, 0⟩
  intCast_ofNat n := by apply Eisen.mk_eq <;> rfl
  intCast_negSucc n := by
    apply Eisen.mk_eq
    · change Int.negSucc n = -((n + 1 : ℕ) : ℤ); omega
    · rfl

private lemma Eisen.zero_re : (0 : Eisen).re = 0 := rfl
private lemma Eisen.zero_im : (0 : Eisen).im = 0 := rfl
private lemma Eisen.one_re : (1 : Eisen).re = 1 := rfl
private lemma Eisen.one_im : (1 : Eisen).im = 0 := rfl
private lemma Eisen.add_re (x y : Eisen) : (x + y).re = x.re + y.re := rfl
private lemma Eisen.add_im (x y : Eisen) : (x + y).im = x.im + y.im := rfl
private lemma Eisen.mul_re (x y : Eisen) : (x * y).re = x.re * y.re - x.im * y.im := rfl
private lemma Eisen.mul_im (x y : Eisen) : (x * y).im = x.re * y.im + x.im * y.re + x.im * y.im := rfl
private lemma Eisen.natCast_re (n : ℕ) : (n : Eisen).re = (n : ℤ) := rfl
private lemma Eisen.natCast_im (n : ℕ) : (n : Eisen).im = 0 := rfl
private lemma Eisen.intCast_re (z : ℤ) : (z : Eisen).re = z := rfl
private lemma Eisen.intCast_im (z : ℤ) : (z : Eisen).im = 0 := rfl

private def eLam : Eisen := ⟨0, 1⟩
private def eLamInv : Eisen := ⟨1, -1⟩

private lemma eLam_mul_inv : eLam * eLamInv = 1 := by
  apply Eisen.mk_eq <;> simp [eLam, eLamInv, Eisen.mul_re, Eisen.mul_im, Eisen.one_re, Eisen.one_im]

private lemma eLam_add_inv : eLam + eLamInv = 1 := by
  apply Eisen.mk_eq <;> simp [eLam, eLamInv, Eisen.add_re, Eisen.add_im, Eisen.one_re, Eisen.one_im]

private lemma eLam_pow_six : eLam ^ 6 = 1 := by
  apply Eisen.mk_eq <;>
    simp [pow_succ, pow_zero, eLam, Eisen.mul_re, Eisen.mul_im, Eisen.one_re, Eisen.one_im]

private lemma eLamInv_eq_pow_five : eLamInv = eLam ^ 5 := by
  apply Eisen.mk_eq <;>
    simp [pow_succ, pow_zero, eLam, eLamInv, Eisen.mul_re, Eisen.mul_im]

private def eTr : Eisen →+ ℤ where
  toFun z := 2 * z.re + z.im
  map_zero' := rfl
  map_add' x y := by
    simp only [Eisen.add_re, Eisen.add_im]
    ring

private lemma eTr_apply (z : Eisen) : eTr z = 2 * z.re + z.im := rfl

private lemma eTr_intCast (z : ℤ) : eTr (z : Eisen) = 2 * z := by
  rw [eTr_apply, Eisen.intCast_re, Eisen.intCast_im]; ring

private lemma eTr_natCast_mul (n : ℕ) (z : Eisen) : eTr ((n : Eisen) * z) = (n : ℤ) * eTr z := by
  rw [eTr_apply, eTr_apply, Eisen.mul_re, Eisen.mul_im, Eisen.natCast_re, Eisen.natCast_im]
  ring

private lemma eLam_pow_mod_six (t : ℕ) : eLam ^ t = eLam ^ (t % 6) := by
  conv_lhs => rw [← Nat.div_add_mod t 6, pow_add, pow_mul, eLam_pow_six, one_pow, one_mul]

private lemma eTr_eLam_pow_neg (t : ℕ) : eTr (eLam ^ (6 - t % 6)) = eTr (eLam ^ (t % 6)) := by
  have hlt : t % 6 < 6 := Nat.mod_lt t (by omega)
  interval_cases (t % 6) <;>
    simp [eTr_apply, pow_succ, pow_zero, eLam, Eisen.mul_re, Eisen.mul_im, Eisen.one_re, Eisen.one_im]

private lemma eTr_weight_mul_p {p M j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hj : j ≤ 2 * M) :
    eTr (eLam ^ (j * p) * eLamInv ^ (2 * (M * p) - j * p)) =
      eTr (eLam ^ j * eLamInv ^ (2 * M - j)) := by
  rw [eLamInv_eq_pow_five, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
  have hsub : 2 * (M * p) - j * p = (2 * M - j) * p := by
    have h1 : 2 * (M * p) = (2 * M) * p := by ring
    rw [h1, ← Nat.sub_mul]
  rw [hsub, show j * p + 5 * ((2 * M - j) * p) = (j + 5 * (2 * M - j)) * p by ring]
  set t := j + 5 * (2 * M - j)
  have hp_not2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
  have hp_not3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
  have hmod : p % 6 = 1 ∨ p % 6 = 5 := by omega
  rcases hmod with h1 | h5
  · rw [eLam_pow_mod_six (t * p), eLam_pow_mod_six t]
    have hm : (t * p) % 6 = t % 6 := by
      rw [Nat.mul_mod, h1, mul_one, Nat.mod_mod]
    rw [hm]
  · rw [eLam_pow_mod_six (t * p), eLam_pow_mod_six t]
    by_cases ht0 : t % 6 = 0
    · have hm : (t * p) % 6 = 0 := by rw [Nat.mul_mod, ht0, zero_mul, Nat.zero_mod]
      rw [hm, ht0]
    · have hm : (t * p) % 6 = 6 - t % 6 := by
        rw [Nat.mul_mod, h5]
        have hlt : t % 6 < 6 := Nat.mod_lt t (by omega)
        omega
      rw [hm]
      exact eTr_eLam_pow_neg t

/-! ### Part 5: 3-Variable MacMahon Identity via 4-Term Polynomial Recurrence -/

private noncomputable def mv3 (m₁ m₂ m₃ : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![m₁, m₂, m₃]

private lemma mv3_apply_0 (a b c : ℕ) : mv3 a b c 0 = a := rfl
private lemma mv3_apply_1 (a b c : ℕ) : mv3 a b c 1 = b := rfl
private lemma mv3_apply_2 (a b c : ℕ) : mv3 a b c 2 = c := rfl

private lemma mv3_zero : mv3 0 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

private lemma single0_add_mv3 (a b c : ℕ) : Finsupp.single (0 : Fin 3) 1 + mv3 a b c = mv3 (a + 1) b c := by
  ext i; fin_cases i <;> simp [mv3, Nat.add_comm]

private lemma single1_add_mv3 (a b c : ℕ) : Finsupp.single (1 : Fin 3) 1 + mv3 a b c = mv3 a (b + 1) c := by
  ext i; fin_cases i <;> simp [mv3, Nat.add_comm]

private lemma single2_add_mv3 (a b c : ℕ) : Finsupp.single (2 : Fin 3) 1 + mv3 a b c = mv3 a b (c + 1) := by
  ext i; fin_cases i <;> simp [mv3, Nat.add_comm]

private lemma X_pow_mul_three {R : Type*} [CommRing R] (a b c : ℕ) :
    (MvPolynomial.X (0 : Fin 3) ^ a * MvPolynomial.X (1 : Fin 3) ^ b * MvPolynomial.X (2 : Fin 3) ^ c :
      MvPolynomial (Fin 3) R) =
      MvPolynomial.monomial (mv3 a b c) 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, mul_one, mul_one]
  have hd : Finsupp.single (0 : Fin 3) a + Finsupp.single (1 : Fin 3) b + Finsupp.single (2 : Fin 3) c =
      mv3 a b c := by
    ext i; fin_cases i <;> simp [mv3]
  rw [hd]

private noncomputable def P3 : MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 +
    MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2

private noncomputable def Q3 : MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 +
    MvPolynomial.X 1 * MvPolynomial.X 2

private lemma coeff_P3_pow_eq_zero_of_lt :
    ∀ k : ℕ, ∀ d : Fin 3 →₀ ℕ, d 0 + d 1 + d 2 < 2 * k → MvPolynomial.coeff d (P3 ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro d hd; omega
  | succ k ih =>
      intro d hd
      rw [pow_succ']
      have hX01 : MvPolynomial.coeff d (MvPolynomial.X 0 * MvPolynomial.X 1 * P3 ^ k) = 0 := by
        rw [mul_assoc, MvPolynomial.coeff_X_mul']
        split_ifs with h0
        · rw [MvPolynomial.coeff_X_mul']
          split_ifs with h1
          · refine ih _ ?_
            simp only [Finsupp.mem_support_iff, ne_eq] at h0 h1
            simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte] at h1 ⊢
            omega
          · rfl
        · rfl
      have hX02 : MvPolynomial.coeff d (MvPolynomial.X 0 * MvPolynomial.X 2 * P3 ^ k) = 0 := by
        rw [mul_assoc, MvPolynomial.coeff_X_mul']
        split_ifs with h0
        · rw [MvPolynomial.coeff_X_mul']
          split_ifs with h2
          · refine ih _ ?_
            simp only [Finsupp.mem_support_iff, ne_eq] at h0 h2
            simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte] at h2 ⊢
            omega
          · rfl
        · rfl
      have hX12 : MvPolynomial.coeff d (MvPolynomial.X 1 * MvPolynomial.X 2 * P3 ^ k) = 0 := by
        rw [mul_assoc, MvPolynomial.coeff_X_mul']
        split_ifs with h1
        · rw [MvPolynomial.coeff_X_mul']
          split_ifs with h2
          · refine ih _ ?_
            simp only [Finsupp.mem_support_iff, ne_eq] at h1 h2
            simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte] at h2 ⊢
            omega
          · rfl
        · rfl
      have hX012 : MvPolynomial.coeff d (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * P3 ^ k) = 0 := by
        rw [mul_assoc, mul_assoc, MvPolynomial.coeff_X_mul']
        split_ifs with h0
        · rw [MvPolynomial.coeff_X_mul']
          split_ifs with h1
          · rw [MvPolynomial.coeff_X_mul']
            split_ifs with h2
            · refine ih _ ?_
              simp only [Finsupp.mem_support_iff, ne_eq] at h0 h1 h2
              simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte] at h1 h2 ⊢
              omega
            · rfl
          · rfl
        · rfl
      have hexp : P3 * P3 ^ k =
          MvPolynomial.X 0 * MvPolynomial.X 1 * P3 ^ k + MvPolynomial.X 0 * MvPolynomial.X 2 * P3 ^ k +
          MvPolynomial.X 1 * MvPolynomial.X 2 * P3 ^ k + MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * P3 ^ k := by
        conv_lhs => arg 1; unfold P3
        ring
      rw [hexp, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
        hX01, hX02, hX12, hX012]
      ring

private noncomputable def dA (m₁ m₂ m₃ : ℕ) : ℤ :=
  MvPolynomial.coeff (mv3 m₁ m₂ m₃) (∑ k ∈ Finset.range (m₁ + m₂ + m₃ + 1), P3 ^ k)

private lemma dA_eq_sum_of_le {m₁ m₂ m₃ K : ℕ} (hK : m₁ + m₂ + m₃ ≤ K) :
    MvPolynomial.coeff (mv3 m₁ m₂ m₃) (∑ k ∈ Finset.range (K + 1), P3 ^ k) = dA m₁ m₂ m₃ := by
  unfold dA
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot => ?_
  rw [Finset.mem_range] at hk hnot
  exact coeff_P3_pow_eq_zero_of_lt k (mv3 m₁ m₂ m₃) (by simp [mv3]; omega)

private lemma coeff_P3_mul_mv3 {F : MvPolynomial (Fin 3) ℤ} {a b c : ℕ} :
    MvPolynomial.coeff (mv3 a b c) (P3 * F) =
      (if 1 ≤ a ∧ 1 ≤ b then MvPolynomial.coeff (mv3 (a - 1) (b - 1) c) F else 0) +
      (if 1 ≤ a ∧ 1 ≤ c then MvPolynomial.coeff (mv3 (a - 1) b (c - 1)) F else 0) +
      (if 1 ≤ b ∧ 1 ≤ c then MvPolynomial.coeff (mv3 a (b - 1) (c - 1)) F else 0) +
      (if 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c then MvPolynomial.coeff (mv3 (a - 1) (b - 1) (c - 1)) F else 0) := by
  have hexp : P3 * F =
      MvPolynomial.X 0 * (MvPolynomial.X 1 * F) +
      MvPolynomial.X 0 * (MvPolynomial.X 2 * F) +
      MvPolynomial.X 1 * (MvPolynomial.X 2 * F) +
      MvPolynomial.X 0 * (MvPolynomial.X 1 * (MvPolynomial.X 2 * F)) := by
    unfold P3; ring
  rw [hexp, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
  have h01 : MvPolynomial.coeff (mv3 a b c) (MvPolynomial.X 0 * (MvPolynomial.X 1 * F)) =
      if 1 ≤ a ∧ 1 ≤ b then MvPolynomial.coeff (mv3 (a - 1) (b - 1) c) F else 0 := by
    by_cases h : 1 ≤ a ∧ 1 ≤ b
    · rw [if_pos h]
      have heq : mv3 a b c = Finsupp.single 0 1 + (Finsupp.single 1 1 + mv3 (a - 1) (b - 1) c) := by
        rw [single1_add_mv3, single0_add_mv3, Nat.sub_add_cancel h.1, Nat.sub_add_cancel h.2]
      rw [heq, MvPolynomial.coeff_X_mul, MvPolynomial.coeff_X_mul]
    · rw [if_neg h, MvPolynomial.coeff_X_mul']
      split_ifs with h0
      · rw [MvPolynomial.coeff_X_mul']
        split_ifs with h1
        · simp only [Finsupp.mem_support_iff, ne_eq, Finsupp.tsub_apply, Finsupp.single_apply, mv3_apply_0, mv3_apply_1] at h0 h1
          omega
        · rfl
      · rfl
  have h02 : MvPolynomial.coeff (mv3 a b c) (MvPolynomial.X 0 * (MvPolynomial.X 2 * F)) =
      if 1 ≤ a ∧ 1 ≤ c then MvPolynomial.coeff (mv3 (a - 1) b (c - 1)) F else 0 := by
    by_cases h : 1 ≤ a ∧ 1 ≤ c
    · rw [if_pos h]
      have heq : mv3 a b c = Finsupp.single 0 1 + (Finsupp.single 2 1 + mv3 (a - 1) b (c - 1)) := by
        rw [single2_add_mv3, single0_add_mv3, Nat.sub_add_cancel h.1, Nat.sub_add_cancel h.2]
      rw [heq, MvPolynomial.coeff_X_mul, MvPolynomial.coeff_X_mul]
    · rw [if_neg h, MvPolynomial.coeff_X_mul']
      split_ifs with h0
      · rw [MvPolynomial.coeff_X_mul']
        split_ifs with h2
        · simp only [Finsupp.mem_support_iff, ne_eq, Finsupp.tsub_apply, Finsupp.single_apply, mv3_apply_0, mv3_apply_2] at h0 h2
          omega
        · rfl
      · rfl
  have h12 : MvPolynomial.coeff (mv3 a b c) (MvPolynomial.X 1 * (MvPolynomial.X 2 * F)) =
      if 1 ≤ b ∧ 1 ≤ c then MvPolynomial.coeff (mv3 a (b - 1) (c - 1)) F else 0 := by
    by_cases h : 1 ≤ b ∧ 1 ≤ c
    · rw [if_pos h]
      have heq : mv3 a b c = Finsupp.single 1 1 + (Finsupp.single 2 1 + mv3 a (b - 1) (c - 1)) := by
        rw [single2_add_mv3, single1_add_mv3, Nat.sub_add_cancel h.1, Nat.sub_add_cancel h.2]
      rw [heq, MvPolynomial.coeff_X_mul, MvPolynomial.coeff_X_mul]
    · rw [if_neg h, MvPolynomial.coeff_X_mul']
      split_ifs with h1
      · rw [MvPolynomial.coeff_X_mul']
        split_ifs with h2
        · simp only [Finsupp.mem_support_iff, ne_eq, Finsupp.tsub_apply, Finsupp.single_apply, mv3_apply_1, mv3_apply_2] at h1 h2
          omega
        · rfl
      · rfl
  have h012 : MvPolynomial.coeff (mv3 a b c) (MvPolynomial.X 0 * (MvPolynomial.X 1 * (MvPolynomial.X 2 * F))) =
      if 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c then MvPolynomial.coeff (mv3 (a - 1) (b - 1) (c - 1)) F else 0 := by
    by_cases h : 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c
    · rw [if_pos h]
      have heq : mv3 a b c = Finsupp.single 0 1 + (Finsupp.single 1 1 + (Finsupp.single 2 1 + mv3 (a - 1) (b - 1) (c - 1))) := by
        rw [single2_add_mv3, single1_add_mv3, single0_add_mv3,
          Nat.sub_add_cancel h.1, Nat.sub_add_cancel h.2.1, Nat.sub_add_cancel h.2.2]
      rw [heq, MvPolynomial.coeff_X_mul, MvPolynomial.coeff_X_mul, MvPolynomial.coeff_X_mul]
    · rw [if_neg h, MvPolynomial.coeff_X_mul']
      split_ifs with h0
      · rw [MvPolynomial.coeff_X_mul']
        split_ifs with h1
        · rw [MvPolynomial.coeff_X_mul']
          split_ifs with h2
          · simp only [Finsupp.mem_support_iff, ne_eq, Finsupp.tsub_apply, Finsupp.single_apply, mv3_apply_0, mv3_apply_1, mv3_apply_2] at h0 h1 h2
            omega
          · rfl
        · rfl
      · rfl
  rw [h01, h02, h12, h012]

private lemma dA_rec (a b c : ℕ) (hpos : 0 < a + b + c) :
    dA a b c =
      (if 1 ≤ a ∧ 1 ≤ b then dA (a - 1) (b - 1) c else 0) +
      (if 1 ≤ a ∧ 1 ≤ c then dA (a - 1) b (c - 1) else 0) +
      (if 1 ≤ b ∧ 1 ≤ c then dA a (b - 1) (c - 1) else 0) +
      (if 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c then dA (a - 1) (b - 1) (c - 1) else 0) := by
  set S := a + b + c
  have hsum_id : (∑ k ∈ Finset.range (S + 1), P3 ^ k) = 1 + P3 * (∑ k ∈ Finset.range S, P3 ^ k) := by
    rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
    congr 1; refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']
  conv_lhs => unfold dA
  rw [hsum_id, MvPolynomial.coeff_add, MvPolynomial.coeff_one]
  have hne : (0 : Fin 3 →₀ ℕ) ≠ mv3 a b c := by
    intro h
    have h0 := congrArg (fun f => f 0) h
    have h1 := congrArg (fun f => f 1) h
    have h2 := congrArg (fun f => f 2) h
    simp only [Finsupp.coe_zero, Pi.zero_apply, mv3_apply_0, mv3_apply_1, mv3_apply_2] at h0 h1 h2
    omega
  rw [if_neg hne, zero_add, coeff_P3_mul_mv3]
  have hS : S = (S - 1) + 1 := by omega
  have h1 : (if 1 ≤ a ∧ 1 ≤ b then MvPolynomial.coeff (mv3 (a - 1) (b - 1) c) (∑ k ∈ Finset.range S, P3 ^ k) else 0) =
      if 1 ≤ a ∧ 1 ≤ b then dA (a - 1) (b - 1) c else 0 := by
    split_ifs with h
    · rw [hS]; exact dA_eq_sum_of_le (by omega)
    · rfl
  have h2 : (if 1 ≤ a ∧ 1 ≤ c then MvPolynomial.coeff (mv3 (a - 1) b (c - 1)) (∑ k ∈ Finset.range S, P3 ^ k) else 0) =
      if 1 ≤ a ∧ 1 ≤ c then dA (a - 1) b (c - 1) else 0 := by
    split_ifs with h
    · rw [hS]; exact dA_eq_sum_of_le (by omega)
    · rfl
  have h3 : (if 1 ≤ b ∧ 1 ≤ c then MvPolynomial.coeff (mv3 a (b - 1) (c - 1)) (∑ k ∈ Finset.range S, P3 ^ k) else 0) =
      if 1 ≤ b ∧ 1 ≤ c then dA a (b - 1) (c - 1) else 0 := by
    split_ifs with h
    · rw [hS]; exact dA_eq_sum_of_le (by omega)
    · rfl
  have h4 : (if 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c then MvPolynomial.coeff (mv3 (a - 1) (b - 1) (c - 1)) (∑ k ∈ Finset.range S, P3 ^ k) else 0) =
      if 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c then dA (a - 1) (b - 1) (c - 1) else 0 := by
    split_ifs with h
    · rw [hS]; exact dA_eq_sum_of_le (by omega)
    · rfl
  rw [h1, h2, h3, h4]

private noncomputable def L1 : MvPolynomial (Fin 3) Eisen := MvPolynomial.X 1 + MvPolynomial.X 2
private noncomputable def L2 : MvPolynomial (Fin 3) Eisen := MvPolynomial.X 0 + MvPolynomial.C eLam * MvPolynomial.X 2
private noncomputable def L3 : MvPolynomial (Fin 3) Eisen := MvPolynomial.X 0 + MvPolynomial.C eLamInv * MvPolynomial.X 1

private lemma L123_identity :
    L1 * L2 * L3 =
      MvPolynomial.X 0 * MvPolynomial.X 1 * L3 +
      MvPolynomial.X 0 * MvPolynomial.X 2 * L2 +
      MvPolynomial.X 1 * MvPolynomial.X 2 * L1 +
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
  unfold L1 L2 L3
  have hmul : MvPolynomial.C eLam * MvPolynomial.C eLamInv = (1 : MvPolynomial (Fin 3) Eisen) := by
    rw [← map_mul, eLam_mul_inv, map_one]
  have hadd : MvPolynomial.C eLam + MvPolynomial.C eLamInv = (1 : MvPolynomial (Fin 3) Eisen) := by
    rw [← map_add, eLam_add_inv, map_one]
  linear_combination
    MvPolynomial.X 1 * MvPolynomial.X 2 * (MvPolynomial.X 1 + MvPolynomial.X 2) * hmul +
    MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * hadd

private noncomputable def cA (m₁ m₂ m₃ : ℕ) : Eisen :=
  MvPolynomial.coeff (mv3 m₁ m₂ m₃) (L1 ^ m₁ * L2 ^ m₂ * L3 ^ m₃)

private lemma coeff_X_pow_mul_zero_eq {R : Type*} [CommRing R] (s : Fin 3) (d : Fin 3 →₀ ℕ) (hd : d s = 0)
    (a : R) (t : Fin 3) (m : ℕ) (F : MvPolynomial (Fin 3) R) :
    MvPolynomial.coeff d ((MvPolynomial.X s + MvPolynomial.C a * MvPolynomial.X t) ^ m * F) =
      a ^ m * MvPolynomial.coeff d (MvPolynomial.X t ^ m * F) := by
  rw [add_pow, Finset.sum_mul, MvPolynomial.coeff_sum, Finset.sum_eq_single 0]
  · simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      mul_pow, ← map_pow, mul_assoc, MvPolynomial.coeff_C_mul]
  · intro i _ hi0
    have hipos : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have hpow : (MvPolynomial.X s : MvPolynomial (Fin 3) R) ^ i =
        MvPolynomial.X s * MvPolynomial.X s ^ (i - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hipos, pow_succ']
    rw [hpow, mul_assoc, mul_assoc, mul_assoc, MvPolynomial.coeff_X_mul']
    rw [if_neg (by simp [hd])]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h

private lemma cA_zero_1 (b c : ℕ) : cA 0 b c = if b = c then 1 else 0 := by
  unfold cA
  rw [pow_zero, one_mul, L2, coeff_X_pow_mul_zero_eq 0 (mv3 0 b c) rfl eLam 2 b (L3 ^ c),
    mul_comm (MvPolynomial.X 2 ^ b), L3,
    coeff_X_pow_mul_zero_eq 0 (mv3 0 b c) rfl eLamInv 1 c (MvPolynomial.X 2 ^ b)]
  have hmon : (MvPolynomial.X (1 : Fin 3) ^ c * MvPolynomial.X (2 : Fin 3) ^ b : MvPolynomial (Fin 3) Eisen) =
      MvPolynomial.monomial (mv3 0 c b) 1 := by
    simpa [pow_zero, one_mul] using X_pow_mul_three (R := Eisen) 0 c b
  rw [hmon, MvPolynomial.coeff_monomial]
  have hiff : mv3 0 c b = mv3 0 b c ↔ b = c := by
    constructor
    · intro h; have := congrArg (fun f => f 1) h; simpa [mv3] using this.symm
    · intro h; subst h; rfl
  by_cases hbc : b = c
  · rw [if_pos (hiff.mpr hbc), if_pos hbc, hbc, mul_one, ← mul_pow, eLam_mul_inv, one_pow]
  · rw [if_neg (fun h => hbc (hiff.mp h)), if_neg hbc, mul_zero, mul_zero]

private lemma cA_zero_2 (a c : ℕ) : cA a 0 c = if a = c then 1 else 0 := by
  unfold cA
  rw [pow_zero, mul_one]
  have hL1 : L1 = MvPolynomial.X 1 + MvPolynomial.C (1 : Eisen) * MvPolynomial.X 2 := by
    unfold L1; simp
  rw [hL1, coeff_X_pow_mul_zero_eq 1 (mv3 a 0 c) rfl 1 2 a (L3 ^ c), one_pow, one_mul,
    mul_comm (MvPolynomial.X 2 ^ a)]
  have hL3_0 : MvPolynomial.coeff (mv3 a 0 c) (L3 ^ c * MvPolynomial.X 2 ^ a) =
      MvPolynomial.coeff (mv3 a 0 c) (MvPolynomial.X 0 ^ c * MvPolynomial.X 2 ^ a) := by
    rw [show L3 = MvPolynomial.X 1 * MvPolynomial.C eLamInv + MvPolynomial.X 0 by unfold L3; ring,
      add_pow, Finset.sum_mul, MvPolynomial.coeff_sum, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0
      have hipos : 1 ≤ i := Nat.pos_of_ne_zero hi0
      have hpow : ((MvPolynomial.X (1 : Fin 3) * MvPolynomial.C eLamInv : MvPolynomial (Fin 3) Eisen)) ^ i =
          MvPolynomial.X 1 * (MvPolynomial.C eLamInv * (MvPolynomial.X 1 * MvPolynomial.C eLamInv) ^ (i - 1)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hipos, pow_succ']
        ring
      rw [hpow, mul_assoc, mul_assoc, mul_assoc, MvPolynomial.coeff_X_mul']
      rw [if_neg (by simp [mv3])]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos c)) h
  rw [hL3_0]
  have hmon : (MvPolynomial.X (0 : Fin 3) ^ c * MvPolynomial.X (2 : Fin 3) ^ a : MvPolynomial (Fin 3) Eisen) =
      MvPolynomial.monomial (mv3 c 0 a) 1 := by
    simpa [pow_zero, mul_one] using X_pow_mul_three (R := Eisen) c 0 a
  rw [hmon, MvPolynomial.coeff_monomial]
  have hiff : mv3 c 0 a = mv3 a 0 c ↔ a = c := by
    constructor
    · intro h; have := congrArg (fun f => f 0) h; simpa [mv3] using this.symm
    · intro h; subst h; rfl
  by_cases hac : a = c
  · rw [if_pos (hiff.mpr hac), if_pos hac]
  · rw [if_neg (fun h => hac (hiff.mp h)), if_neg hac]

private lemma cA_zero_3 (a b : ℕ) : cA a b 0 = if a = b then 1 else 0 := by
  unfold cA
  rw [pow_zero, mul_one]
  have hL1 : L1 = MvPolynomial.X 2 + MvPolynomial.C (1 : Eisen) * MvPolynomial.X 1 := by
    unfold L1; simp [add_comm]
  rw [hL1, coeff_X_pow_mul_zero_eq 2 (mv3 a b 0) rfl 1 1 a (L2 ^ b), one_pow, one_mul,
    mul_comm (MvPolynomial.X 1 ^ a)]
  have hL2_0 : MvPolynomial.coeff (mv3 a b 0) (L2 ^ b * MvPolynomial.X 1 ^ a) =
      MvPolynomial.coeff (mv3 a b 0) (MvPolynomial.X 0 ^ b * MvPolynomial.X 1 ^ a) := by
    rw [show L2 = MvPolynomial.X 2 * MvPolynomial.C eLam + MvPolynomial.X 0 by unfold L2; ring,
      add_pow, Finset.sum_mul, MvPolynomial.coeff_sum, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0
      have hipos : 1 ≤ i := Nat.pos_of_ne_zero hi0
      have hpow : ((MvPolynomial.X (2 : Fin 3) * MvPolynomial.C eLam : MvPolynomial (Fin 3) Eisen)) ^ i =
          MvPolynomial.X 2 * (MvPolynomial.C eLam * (MvPolynomial.X 2 * MvPolynomial.C eLam) ^ (i - 1)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hipos, pow_succ']
        ring
      rw [hpow, mul_assoc, mul_assoc, mul_assoc, MvPolynomial.coeff_X_mul']
      rw [if_neg (by simp [mv3])]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos b)) h
  rw [hL2_0]
  have hmon : (MvPolynomial.X (0 : Fin 3) ^ b * MvPolynomial.X (1 : Fin 3) ^ a : MvPolynomial (Fin 3) Eisen) =
      MvPolynomial.monomial (mv3 b a 0) 1 := by
    simpa [pow_zero, mul_one] using X_pow_mul_three (R := Eisen) b a 0
  rw [hmon, MvPolynomial.coeff_monomial]
  have hiff : mv3 b a 0 = mv3 a b 0 ↔ a = b := by
    constructor
    · intro h; have := congrArg (fun f => f 0) h; simpa [mv3] using this.symm
    · intro h; subst h; rfl
  by_cases hab : a = b
  · rw [if_pos (hiff.mpr hab), if_pos hab]
  · rw [if_neg (fun h => hab (hiff.mp h)), if_neg hab]

private lemma cA_succ_rec (a b c : ℕ) :
    cA (a + 1) (b + 1) (c + 1) =
      cA a b (c + 1) + cA a (b + 1) c + cA (a + 1) b c + cA a b c := by
  unfold cA
  have hpow : L1 ^ (a + 1) * L2 ^ (b + 1) * L3 ^ (c + 1) =
      (L1 * L2 * L3) * (L1 ^ a * L2 ^ b * L3 ^ c) := by ring
  rw [hpow, L123_identity]
  have hexp : (MvPolynomial.X 0 * MvPolynomial.X 1 * L3 + MvPolynomial.X 0 * MvPolynomial.X 2 * L2 +
      MvPolynomial.X 1 * MvPolynomial.X 2 * L1 + MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) *
      (L1 ^ a * L2 ^ b * L3 ^ c) =
      MvPolynomial.X 0 * (MvPolynomial.X 1 * (L1 ^ a * L2 ^ b * L3 ^ (c + 1))) +
      MvPolynomial.X 0 * (MvPolynomial.X 2 * (L1 ^ a * L2 ^ (b + 1) * L3 ^ c)) +
      MvPolynomial.X 1 * (MvPolynomial.X 2 * (L1 ^ (a + 1) * L2 ^ b * L3 ^ c)) +
      MvPolynomial.X 0 * (MvPolynomial.X 1 * (MvPolynomial.X 2 * (L1 ^ a * L2 ^ b * L3 ^ c))) := by
    ring
  rw [hexp, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
  have e1 : mv3 (a + 1) (b + 1) (c + 1) = Finsupp.single 0 1 + (Finsupp.single 1 1 + mv3 a b (c + 1)) := by
    rw [single1_add_mv3, single0_add_mv3]
  have e2 : mv3 (a + 1) (b + 1) (c + 1) = Finsupp.single 0 1 + (Finsupp.single 2 1 + mv3 a (b + 1) c) := by
    rw [single2_add_mv3, single0_add_mv3]
  have e3 : mv3 (a + 1) (b + 1) (c + 1) = Finsupp.single 1 1 + (Finsupp.single 2 1 + mv3 (a + 1) b c) := by
    rw [single2_add_mv3, single1_add_mv3]
  have e4 : mv3 (a + 1) (b + 1) (c + 1) =
      Finsupp.single 0 1 + (Finsupp.single 1 1 + (Finsupp.single 2 1 + mv3 a b c)) := by
    rw [single2_add_mv3, single1_add_mv3, single0_add_mv3]
  congr 1
  · congr 1
    · congr 1
      · rw [e1, MvPolynomial.coeff_X_mul, MvPolynomial.coeff_X_mul]
      · rw [e2, MvPolynomial.coeff_X_mul, MvPolynomial.coeff_X_mul]
    · rw [e3, MvPolynomial.coeff_X_mul, MvPolynomial.coeff_X_mul]
  · rw [e4, MvPolynomial.coeff_X_mul, MvPolynomial.coeff_X_mul, MvPolynomial.coeff_X_mul]

private lemma dA_eq_cA : ∀ s a b c : ℕ, a + b + c = s → (dA a b c : Eisen) = cA a b c := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
      intro a b c habc
      cases a with
      | zero =>
          cases b with
          | zero =>
              cases c with
              | zero =>
                  have hd0 : dA 0 0 0 = 1 := by
                    unfold dA; simp [mv3_zero, MvPolynomial.coeff_one]
                  rw [hd0, cA_zero_1, if_pos rfl, Int.cast_one]
              | succ c =>
                  rw [dA_rec 0 0 (c + 1) (by omega), cA_zero_1]; simp
          | succ b =>
              cases c with
              | zero =>
                  rw [dA_rec 0 (b + 1) 0 (by omega), cA_zero_1]; simp
              | succ c =>
                  have hstep : dA 0 (b + 1) (c + 1) = dA 0 b c := by
                    rw [dA_rec 0 (b + 1) (c + 1) (by omega)]; simp
                  rw [hstep, ih (b + c) (by omega) 0 b c (by omega), cA_zero_1, cA_zero_1]
                  simp
      | succ a =>
          cases b with
          | zero =>
              cases c with
              | zero =>
                  rw [dA_rec (a + 1) 0 0 (by omega), cA_zero_2]; simp
              | succ c =>
                  have hstep : dA (a + 1) 0 (c + 1) = dA a 0 c := by
                    rw [dA_rec (a + 1) 0 (c + 1) (by omega)]; simp
                  rw [hstep, ih (a + c) (by omega) a 0 c (by omega), cA_zero_2, cA_zero_2]
                  simp
          | succ b =>
              cases c with
              | zero =>
                  have hstep : dA (a + 1) (b + 1) 0 = dA a b 0 := by
                    rw [dA_rec (a + 1) (b + 1) 0 (by omega)]; simp
                  rw [hstep, ih (a + b) (by omega) a b 0 (by omega), cA_zero_3, cA_zero_3]
                  simp
              | succ c =>
                  have hstep : dA (a + 1) (b + 1) (c + 1) =
                      dA a b (c + 1) + dA a (b + 1) c + dA (a + 1) b c + dA a b c := by
                    rw [dA_rec (a + 1) (b + 1) (c + 1) (by omega)]; simp
                  rw [hstep]
                  push_cast
                  rw [ih (a + b + (c + 1)) (by omega) a b (c + 1) (by omega),
                    ih (a + (b + 1) + c) (by omega) a (b + 1) c (by omega),
                    ih ((a + 1) + b + c) (by omega) (a + 1) b c (by omega),
                    ih (a + b + c) (by omega) a b c (by omega),
                    cA_succ_rec]

private lemma eisen_monomial_rearr (m k i j : ℕ) :
    MvPolynomial.X (1 : Fin 3) ^ k * MvPolynomial.X 2 ^ (m - k) * (m.choose k : MvPolynomial (Fin 3) Eisen) *
      (MvPolynomial.X 0 ^ i * (MvPolynomial.C eLam * MvPolynomial.X 2) ^ (m - i) *
        (m.choose i : MvPolynomial (Fin 3) Eisen)) *
      (MvPolynomial.X 0 ^ j * (MvPolynomial.C eLamInv * MvPolynomial.X 1) ^ (m - j) *
        (m.choose j : MvPolynomial (Fin 3) Eisen)) =
    MvPolynomial.monomial (mv3 (i + j) (k + (m - j)) ((m - k) + (m - i)))
      (((m.choose k * m.choose i * m.choose j : ℕ) : Eisen) * (eLam ^ (m - i) * eLamInv ^ (m - j))) := by
  rw [mul_pow, mul_pow, ← map_pow, ← map_pow]
  have hC : MvPolynomial.C (((m.choose k * m.choose i * m.choose j : ℕ) : Eisen) *
      (eLam ^ (m - i) * eLamInv ^ (m - j))) *
      MvPolynomial.monomial (mv3 (i + j) (k + (m - j)) ((m - k) + (m - i))) (1 : Eisen) =
      MvPolynomial.monomial (mv3 (i + j) (k + (m - j)) ((m - k) + (m - i)))
        (((m.choose k * m.choose i * m.choose j : ℕ) : Eisen) * (eLam ^ (m - i) * eLamInv ^ (m - j))) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [← hC, ← X_pow_mul_three (R := Eisen), map_mul, map_mul, map_natCast]
  push_cast
  rw [pow_add, pow_add, pow_add]
  ring

private lemma L123_pow_expand (m : ℕ) :
    L1 ^ m * L2 ^ m * L3 ^ m =
      ∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        MvPolynomial.monomial (mv3 (i + j) (k + (m - j)) ((m - k) + (m - i)))
          (((m.choose k * m.choose i * m.choose j : ℕ) : Eisen) * (eLam ^ (m - i) * eLamInv ^ (m - j))) := by
  have h12 : L1 ^ m * L2 ^ m =
      ∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m + 1),
        (MvPolynomial.X 1 ^ k * MvPolynomial.X 2 ^ (m - k) * (m.choose k : MvPolynomial (Fin 3) Eisen)) *
        (MvPolynomial.X 0 ^ i * (MvPolynomial.C eLam * MvPolynomial.X 2) ^ (m - i) *
          (m.choose i : MvPolynomial (Fin 3) Eisen)) := by
    unfold L1 L2
    rw [add_pow, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  rw [h12, L3, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact eisen_monomial_rearr m k i j

private lemma two_mul_dA_diag (m : ℕ) :
    2 * dA m m m =
      ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℤ) ^ 3) * eTr (eLam ^ k * eLamInv ^ (m - k)) := by
  have heq := congrArg eTr (dA_eq_cA (3 * m) m m m (by omega))
  rw [eTr_intCast] at heq
  rw [heq]
  unfold cA
  rw [L123_pow_expand]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [Finset.sum_eq_single (m - k)]
  · rw [Finset.sum_eq_single k]
    · have hcond : mv3 ((m - k) + k) (k + (m - k)) ((m - k) + (m - (m - k))) = mv3 m m m := by
        ext t; fin_cases t <;> simp [mv3] <;> omega
      rw [if_pos hcond, show m - (m - k) = k by omega, eTr_natCast_mul,
        Nat.choose_symm (by omega : k ≤ m)]
      push_cast; ring
    · intro j hj hjk
      rw [Finset.mem_range] at hj
      rw [if_neg, map_zero]
      intro h
      have h0 := congrArg (fun f => f 0) h
      simp only [mv3_apply_0] at h0; omega
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · intro i hi hik
    rw [Finset.mem_range] at hi
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [if_neg, map_zero]
    intro h
    have h2 := congrArg (fun f => f 2) h
    simp only [mv3_apply_2] at h2; omega
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-! ### Part 6: Evaluation of Second Factor B(n) and 6-Variable Splitting -/

private lemma coeff_Q3_sum_diag (n : ℕ) :
    MvPolynomial.coeff (mv3 (2 * n) (2 * n) (2 * n)) (∑ k ∈ Finset.range (6 * n + 1), Q3 ^ k) =
      ((3 * n).choose n : ℤ) * ((2 * n).choose n : ℤ) := by
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ k : ℕ, MvPolynomial.coeff (mv3 (2 * n) (2 * n) (2 * n)) (Q3 ^ k) =
      if k = 3 * n then ((3 * n).choose n : ℤ) * ((2 * n).choose n : ℤ) else 0 := by
    intro k
    unfold Q3
    rw [add_pow, MvPolynomial.coeff_sum]
    have hinner : ∀ r ∈ Finset.range (k + 1),
        MvPolynomial.coeff (mv3 (2 * n) (2 * n) (2 * n))
          ((MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2) ^ r *
            (MvPolynomial.X 1 * MvPolynomial.X 2) ^ (k - r) * (k.choose r : MvPolynomial (Fin 3) ℤ)) =
        if k = 3 * n ∧ r = 2 * n then ((3 * n).choose n : ℤ) * ((2 * n).choose n : ℤ) else 0 := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [add_pow, Finset.sum_mul, Finset.sum_mul, MvPolynomial.coeff_sum]
      have hmon : ∀ i ∈ Finset.range (r + 1),
          MvPolynomial.coeff (mv3 (2 * n) (2 * n) (2 * n))
            ((MvPolynomial.X 0 * MvPolynomial.X 1) ^ i * (MvPolynomial.X 0 * MvPolynomial.X 2) ^ (r - i) *
              (r.choose i : MvPolynomial (Fin 3) ℤ) * (MvPolynomial.X 1 * MvPolynomial.X 2) ^ (k - r) *
              (k.choose r : MvPolynomial (Fin 3) ℤ)) =
          if mv3 (i + (r - i)) (i + (k - r)) ((r - i) + (k - r)) = mv3 (2 * n) (2 * n) (2 * n) then
            ((k.choose r * r.choose i : ℕ) : ℤ)
          else 0 := by
        intro i _
        have hrearr : (MvPolynomial.X 0 * MvPolynomial.X 1) ^ i * (MvPolynomial.X 0 * MvPolynomial.X 2) ^ (r - i) *
            (r.choose i : MvPolynomial (Fin 3) ℤ) * (MvPolynomial.X 1 * MvPolynomial.X 2) ^ (k - r) *
            (k.choose r : MvPolynomial (Fin 3) ℤ) =
            MvPolynomial.monomial (mv3 (i + (r - i)) (i + (k - r)) ((r - i) + (k - r)))
              ((k.choose r * r.choose i : ℕ) : ℤ) := by
          have hC : MvPolynomial.C ((k.choose r * r.choose i : ℕ) : ℤ) *
              MvPolynomial.monomial (mv3 (i + (r - i)) (i + (k - r)) ((r - i) + (k - r))) (1 : ℤ) =
              MvPolynomial.monomial (mv3 (i + (r - i)) (i + (k - r)) ((r - i) + (k - r)))
                ((k.choose r * r.choose i : ℕ) : ℤ) := by
            rw [MvPolynomial.C_mul_monomial, mul_one]
          rw [← hC, ← X_pow_mul_three (R := ℤ), map_natCast]
          push_cast; rw [mul_pow, mul_pow, mul_pow, pow_add, pow_add, pow_add]; ring
        rw [hrearr, MvPolynomial.coeff_monomial]
      by_cases hkr : k = 3 * n ∧ r = 2 * n
      · rw [if_pos hkr]
        rcases hkr with ⟨rfl, rfl⟩
        rw [Finset.sum_eq_single n]
        · rw [hmon n (Finset.mem_range.mpr (by omega))]
          have hcond : mv3 (n + (2 * n - n)) (n + (3 * n - 2 * n)) ((2 * n - n) + (3 * n - 2 * n)) =
              mv3 (2 * n) (2 * n) (2 * n) := by
            ext t; fin_cases t <;> simp [mv3] <;> omega
          rw [if_pos hcond, ← Nat.choose_symm (by omega : n ≤ 3 * n), show 3 * n - n = 2 * n by omega]
          push_cast; ring
        · intro i hi hin
          rw [Finset.mem_range] at hi
          rw [hmon i (Finset.mem_range.mpr hi), if_neg]
          intro h
          have h1 := congrArg (fun f => f 1) h
          simp only [mv3_apply_1] at h1; omega
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [if_neg hkr]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [hmon i (Finset.mem_range.mpr hi), if_neg]
        intro h
        have h0 := congrArg (fun f => f 0) h
        have h1 := congrArg (fun f => f 1) h
        have h2 := congrArg (fun f => f 2) h
        simp only [mv3_apply_0, mv3_apply_1, mv3_apply_2] at h0 h1 h2
        omega
    by_cases hk : k = 3 * n
    · rw [if_pos hk, Finset.sum_eq_single (2 * n)]
      · rw [hinner (2 * n) (Finset.mem_range.mpr (by omega)), if_pos ⟨hk, rfl⟩]
      · intro r hr hrne
        rw [hinner r hr, if_neg (by tauto)]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [hinner r hr, if_neg (by tauto)]
  rw [Finset.sum_eq_single (3 * n)]
  · rw [hterm (3 * n), if_pos rfl]
  · intro k _ hk; rw [hterm k, if_neg hk]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private def embL : Fin 3 → Fin 6 := fun i => ⟨i.1, by omega⟩
private def embR : Fin 3 → Fin 6 := fun i => ⟨i.1 + 3, by omega⟩

private lemma embL_inj : Function.Injective embL := fun i j h => Fin.ext (by
  have := congrArg Fin.val h; exact this)

private lemma embR_inj : Function.Injective embR := fun i j h => Fin.ext (by
  have := congrArg Fin.val h; dsimp [embR] at this; omega)

private lemma coeff_rename_disjoint_mul (F G : MvPolynomial (Fin 3) ℤ) (dL dR : Fin 3 →₀ ℕ) :
    MvPolynomial.coeff (dL.mapDomain embL + dR.mapDomain embR)
      (MvPolynomial.rename embL F * MvPolynomial.rename embR G) =
      MvPolynomial.coeff dL F * MvPolynomial.coeff dR G := by
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (dL.mapDomain embL, dR.mapDomain embR)]
  · rw [MvPolynomial.coeff_rename_mapDomain embL embL_inj, MvPolynomial.coeff_rename_mapDomain embR embR_inj]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hL : ∀ i : Fin 3, x.1 (embR i) = 0
    · by_cases hR : ∀ i : Fin 3, x.2 (embL i) = 0
      · exfalso
        apply hne
        have h1 : x.1 = dL.mapDomain embL := by
          ext j
          have hsum := congrArg (fun f => f j) hx
          simp only [Finsupp.add_apply] at hsum
          by_cases hj : j.1 < 3
          · have hjL : j = embL ⟨j.1, hj⟩ := Fin.ext rfl
            have hx2 : x.2 j = 0 := by rw [hjL]; exact hR ⟨j.1, hj⟩
            have hdR0 : dR.mapDomain embR j = 0 :=
              Finsupp.mapDomain_of_notMem_range _ _ (by
                rintro ⟨i, hi⟩
                have := congrArg Fin.val hi
                dsimp [embR] at this; omega)
            omega
          · have hjR : j = embR ⟨j.1 - 3, by omega⟩ := Fin.ext (by dsimp [embR]; omega)
            have hx1 : x.1 j = 0 := by rw [hjR]; exact hL ⟨j.1 - 3, by omega⟩
            have hdL0 : dL.mapDomain embL j = 0 :=
              Finsupp.mapDomain_of_notMem_range _ _ (by
                rintro ⟨i, hi⟩
                have := congrArg Fin.val hi
                dsimp [embL] at this; omega)
            rw [hx1, hdL0]
        have h2 : x.2 = dR.mapDomain embR := by
          rw [h1] at hx; exact add_left_cancel hx
        exact Prod.ext h1 h2
      · push Not at hR
        rcases hR with ⟨i, hi⟩
        have hzero : MvPolynomial.coeff x.2 (MvPolynomial.rename embR G) = 0 := by
          refine MvPolynomial.coeff_rename_eq_zero embR G x.2 fun u hu => ?_
          exfalso
          have hval := congrArg (fun f => f (embL i)) hu
          have hnr : u.mapDomain embR (embL i) = 0 := Finsupp.mapDomain_of_notMem_range _ _ (by
            rintro ⟨j, hj⟩
            have := congrArg Fin.val hj
            dsimp [embL, embR] at this; omega)
          rw [hnr] at hval; exact hi hval.symm
        rw [hzero, mul_zero]
    · push Not at hL
      rcases hL with ⟨i, hi⟩
      have hzero : MvPolynomial.coeff x.1 (MvPolynomial.rename embL F) = 0 := by
        refine MvPolynomial.coeff_rename_eq_zero embL F x.1 fun u hu => ?_
        exfalso
        have hval := congrArg (fun f => f (embR i)) hu
        have hnr : u.mapDomain embL (embR i) = 0 := Finsupp.mapDomain_of_notMem_range _ _ (by
          rintro ⟨j, hj⟩
          have := congrArg Fin.val hj
          dsimp [embL, embR] at this; omega)
        rw [hnr] at hval; exact hi hval.symm
      rw [hzero, zero_mul]
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal (a := (dL.mapDomain embL, dR.mapDomain embR)).mpr rfl) h

private lemma a_eq_factor_prod (n : ℕ) :
    a n = dA (2 * n) (2 * n) (2 * n) * (((3 * n).choose n : ℤ) * ((2 * n).choose n : ℤ)) := by
  unfold a
  have hP : P = MvPolynomial.rename embL P3 := by
    unfold P P3; simp [embL]
  have hQ : Q = MvPolynomial.rename embR Q3 := by
    unfold Q Q3; simp [embR]
  have hsumP : (∑ k ∈ Finset.range (6 * n + 1), P ^ k) =
      MvPolynomial.rename embL (∑ k ∈ Finset.range (6 * n + 1), P3 ^ k) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ => by rw [hP, map_pow]
  have hsumQ : (∑ k ∈ Finset.range (6 * n + 1), Q ^ k) =
      MvPolynomial.rename embR (∑ k ∈ Finset.range (6 * n + 1), Q3 ^ k) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ => by rw [hQ, map_pow]
  have hmv3_const : ∀ i : Fin 3, mv3 (2 * n) (2 * n) (2 * n) i = 2 * n := fun i => by
    fin_cases i <;> rfl
  have hdeg : (Finsupp.equivFunOnFinite.symm fun _ : Fin 6 => 2 * n) =
      (mv3 (2 * n) (2 * n) (2 * n)).mapDomain embL + (mv3 (2 * n) (2 * n) (2 * n)).mapDomain embR := by
    ext j
    simp only [Finsupp.add_apply]
    change 2 * n = _
    by_cases hj : j.1 < 3
    · have hjL : j = embL ⟨j.1, hj⟩ := Fin.ext rfl
      have hR0 : (mv3 (2 * n) (2 * n) (2 * n)).mapDomain embR j = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ (by
          rintro ⟨i, hi⟩
          have := congrArg Fin.val hi
          dsimp [embR] at this; omega)
      rw [hR0, add_zero, hjL, Finsupp.mapDomain_apply embL_inj, hmv3_const]
    · have hjR : j = embR ⟨j.1 - 3, by omega⟩ := Fin.ext (by dsimp [embR]; omega)
      have hL0 : (mv3 (2 * n) (2 * n) (2 * n)).mapDomain embL j = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ (by
          rintro ⟨i, hi⟩
          have := congrArg Fin.val hi
          dsimp [embL] at this; omega)
      rw [hL0, zero_add, hjR, Finsupp.mapDomain_apply embR_inj, hmv3_const]
  rw [hsumP, hsumQ, hdeg, coeff_rename_disjoint_mul, dA_eq_sum_of_le (by omega), coeff_Q3_sum_diag]

/-! ### Part 7: Kazandzidis Supercongruences for A(n) and B(n) -/

private lemma choose_mul_succ_left (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  by_cases hkn : k ≤ n
  · have h1 := Nat.choose_mul_factorial_mul_factorial hkn
    have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ n + 1)
    rw [show n + 1 - (k + 1) = n - k by omega] at h2
    have hfac1 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
    have hfac2 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    have heq : ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial) =
        ((n + 1).choose (k + 1) * (k + 1)) * (k.factorial * (n - k).factorial) := by
      calc ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial)
          = (n + 1) * (n.choose k * k.factorial * (n - k).factorial) := by ring
        _ = (n + 1) * n.factorial := by rw [h1]
        _ = (n + 1).factorial := hfac1.symm
        _ = (n + 1).choose (k + 1) * (k + 1).factorial * (n - k).factorial := h2.symm
        _ = (n + 1).choose (k + 1) * ((k + 1) * k.factorial) * (n - k).factorial := by rw [hfac2]
        _ = ((n + 1).choose (k + 1) * (k + 1)) * (k.factorial * (n - k).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k))) heq
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp

private lemma choose_not_dvd_divP {p e N j : ℕ} (hp : p.Prime) (hdiv : p ^ e ∣ N)
    (hj : ¬ p ∣ j) : DivP p e (N.choose j : ℚ) := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · exact absurd (dvd_zero p) hj
  · rcases lt_or_ge N j with hlt | hge
    · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]; exact DivP.zero p e hp
    · have hNpos : 0 < N := by omega
      have hmul : j * N.choose j = N * (N - 1).choose (j - 1) := by
        have h1 := choose_mul_succ_left (N - 1) (j - 1)
        rw [Nat.sub_add_cancel hNpos, Nat.sub_add_cancel hjpos] at h1
        linarith
      have hq : (N.choose j : ℚ) = (N : ℚ) * ((N - 1).choose (j - 1) : ℚ) * ((j : ℚ)⁻¹) := by
        have h1 : (j : ℚ) * (N.choose j : ℚ) = (N : ℚ) * ((N - 1).choose (j - 1) : ℚ) := by
          exact_mod_cast hmul
        have hjne : (j : ℚ) ≠ 0 := by exact_mod_cast hjpos.ne'
        field_simp; linarith
      rw [hq]
      simpa [add_zero] using ((DivP.of_nat_dvd hp hdiv).mul hp (DivP.nat_zero p hp _)).mul hp
        (DivP.inv_nat hj hjpos)

private lemma padicValNat_choose_ge {p M j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    padicValNat p M - padicValNat p j ≤ padicValNat p (M.choose j) := by
  have : Fact p.Prime := ⟨hp⟩
  have hMpos : 0 < M := by omega
  have hmul : j * M.choose j = M * (M - 1).choose (j - 1) := by
    have h1 := choose_mul_succ_left (M - 1) (j - 1)
    rw [Nat.sub_add_cancel hMpos, Nat.sub_add_cancel hj1] at h1
    linarith
  have hc1 : M.choose j ≠ 0 := (Nat.choose_pos hjM).ne'
  have hc2 : (M - 1).choose (j - 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hv := congrArg (padicValNat p) hmul
  rw [padicValNat.mul (by omega) hc1, padicValNat.mul hMpos.ne' hc2] at hv
  omega

private lemma choose_cube_mul_p_diff {p r M j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (hM : p ^ (r - 1) ∣ M) (hjM : j ≤ M) :
    DivP p (3 * r) (((M * p).choose (j * p) : ℚ) ^ 3 - (M.choose j : ℚ) ^ 3) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp; exact DivP.zero p _ hp
  · rcases eq_or_lt_of_le hjM with rfl | hjlt
    · simp; exact DivP.zero p _ hp
    · have hk := kazandzidis hp hp5 hj0 hjlt
      have hmul : padicValNat p (M * j * (M - j)) =
          padicValNat p M + padicValNat p j + padicValNat p (M - j) := by
        rw [padicValNat.mul (Nat.mul_pos (by omega) hj0).ne' (by omega),
          padicValNat.mul (by omega) (by omega)]
      rw [hmul] at hk
      have hvM : r - 1 ≤ padicValNat p M := (padicValNat_dvd_iff_le (by omega)).mp hM
      have hvc := padicValNat_choose_ge hp hj0 hjM
      set e := r - 1 - min (r - 1) (padicValNat p j)
      have hmin_sub : min (r - 1) (padicValNat p j) ≤ padicValNat p (M - j) := by
        have hd1 : p ^ min (r - 1) (padicValNat p j) ∣ M :=
          (Nat.pow_dvd_pow p (min_le_left _ _)).trans hM
        have hd2 : p ^ min (r - 1) (padicValNat p j) ∣ j :=
          (padicValNat_dvd_iff_le hj0.ne').mpr (min_le_right _ _)
        exact (padicValNat_dvd_iff_le (by omega : M - j ≠ 0)).mp (Nat.dvd_sub hd1 hd2)
      have hdiff : DivP p (3 * r - e) (((M * p).choose (j * p) : ℚ) - (M.choose j : ℚ)) :=
        hk.mono (by omega)
      have hcM : DivP p e (M.choose j : ℚ) :=
        DivP.of_nat_dvd hp ((padicValNat_dvd_iff_le (Nat.choose_pos hjM).ne').mpr (by omega))
      have hcN : DivP p e ((M * p).choose (j * p) : ℚ) := by
        have : ((M * p).choose (j * p) : ℚ) =
            (((M * p).choose (j * p) : ℚ) - (M.choose j : ℚ)) + (M.choose j : ℚ) := by ring
        rw [this]; exact (hdiff.mono (by omega : e ≤ 3 * r - e)).add hp hcM
      have hquad : DivP p (2 * e)
          (((M * p).choose (j * p) : ℚ) ^ 2 +
            ((M * p).choose (j * p) : ℚ) * (M.choose j : ℚ) + (M.choose j : ℚ) ^ 2) := by
        have t1 : DivP p (2 * e) (((M * p).choose (j * p) : ℚ) ^ 2) := by
          simpa [sq, two_mul] using hcN.mul hp hcN
        have t2 : DivP p (2 * e) (((M * p).choose (j * p) : ℚ) * (M.choose j : ℚ)) := by
          simpa [two_mul] using hcN.mul hp hcM
        have t3 : DivP p (2 * e) ((M.choose j : ℚ) ^ 2) := by
          simpa [sq, two_mul] using hcM.mul hp hcM
        exact (t1.add hp t2).add hp t3
      have hcube : ((M * p).choose (j * p) : ℚ) ^ 3 - (M.choose j : ℚ) ^ 3 =
          (((M * p).choose (j * p) : ℚ) - (M.choose j : ℚ)) *
            (((M * p).choose (j * p) : ℚ) ^ 2 +
              ((M * p).choose (j * p) : ℚ) * (M.choose j : ℚ) + (M.choose j : ℚ) ^ 2) := by
        ring
      rw [hcube]
      exact (hdiff.mul hp hquad).mono (by omega : 3 * r ≤ (3 * r - e) + 2 * e)

private lemma sum_range_p_split (p K : ℕ) (hp : p.Prime) (F : ℕ → ℚ) :
    (∑ i ∈ Finset.range (K * p + 1), F i) =
      (∑ a ∈ Finset.range (K + 1), F (a * p)) +
        (∑ i ∈ (Finset.range (K * p)).filter (fun i => ¬ p ∣ i), F i) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (K * p + 1)) (fun i => p ∣ i)]
  congr 1
  · symm
    refine Finset.sum_nbij (fun a => a * p) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_range, Finset.mem_filter] at ha ⊢
      exact ⟨by nlinarith [hp.pos], dvd_mul_left p a⟩
    · intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_right hp.pos hab
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
      rcases hi.2 with ⟨a, rfl⟩
      refine ⟨a, ?_, by ring⟩
      simp only [Finset.mem_coe, Finset.mem_range]
      have : p * a < K * p + 1 := hi.1
      nlinarith [hp.pos]
    · intro _ _; rfl
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hnd⟩
      refine ⟨?_, hnd⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact absurd (dvd_mul_left p K) hnd
      · exact hlt
    · rintro ⟨hi, hnd⟩; exact ⟨by omega, hnd⟩

private lemma dA_supercong {p n r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (_hn : 0 < n) (hr : 0 < r) :
    DivP p (3 * r) ((dA (2 * (n * p ^ r)) (2 * (n * p ^ r)) (2 * (n * p ^ r)) : ℚ) -
      (dA (2 * (n * p ^ (r - 1))) (2 * (n * p ^ (r - 1))) (2 * (n * p ^ (r - 1))) : ℚ)) := by
  set M := n * p ^ (r - 1)
  set N := n * p ^ r
  have hN_eq : N = M * p := by
    dsimp only [N, M]
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    ring
  have hM_dvd : p ^ (r - 1) ∣ 2 * M := dvd_mul_of_dvd_right (dvd_mul_left _ n) 2
  have hN_dvd : p ^ r ∣ 2 * N := dvd_mul_of_dvd_right (dvd_mul_left _ n) 2
  have h2N : (2 * dA (2 * N) (2 * N) (2 * N) : ℚ) =
      ∑ k ∈ Finset.range (2 * N + 1),
        ((2 * N).choose k : ℚ) ^ 3 * (eTr (eLam ^ k * eLamInv ^ (2 * N - k)) : ℚ) := by
    have h := two_mul_dA_diag (2 * N)
    have hq : ((2 * dA (2 * N) (2 * N) (2 * N) : ℤ) : ℚ) =
        ((∑ k ∈ Finset.range (2 * N + 1),
          ((2 * N).choose k : ℤ) ^ 3 * eTr (eLam ^ k * eLamInv ^ (2 * N - k)) : ℤ) : ℚ) := by
      exact_mod_cast h
    push_cast at hq; exact hq
  have h2M : (2 * dA (2 * M) (2 * M) (2 * M) : ℚ) =
      ∑ k ∈ Finset.range (2 * M + 1),
        ((2 * M).choose k : ℚ) ^ 3 * (eTr (eLam ^ k * eLamInv ^ (2 * M - k)) : ℚ) := by
    have h := two_mul_dA_diag (2 * M)
    have hq : ((2 * dA (2 * M) (2 * M) (2 * M) : ℤ) : ℚ) =
        ((∑ k ∈ Finset.range (2 * M + 1),
          ((2 * M).choose k : ℤ) ^ 3 * eTr (eLam ^ k * eLamInv ^ (2 * M - k)) : ℤ) : ℚ) := by
      exact_mod_cast h
    push_cast at hq; exact hq
  have h2diff : DivP p (3 * r)
      (2 * ((dA (2 * N) (2 * N) (2 * N) : ℚ) - (dA (2 * M) (2 * M) (2 * M) : ℚ))) := by
    rw [mul_sub, h2N, h2M, show 2 * N = (2 * M) * p by rw [hN_eq]; ring,
      sum_range_p_split p (2 * M) hp]
    have hdiv_part : DivP p (3 * r)
        ((∑ j ∈ Finset.range (2 * M + 1),
            (((2 * M) * p).choose (j * p) : ℚ) ^ 3 *
              (eTr (eLam ^ (j * p) * eLamInv ^ ((2 * M) * p - j * p)) : ℚ)) -
          ∑ j ∈ Finset.range (2 * M + 1),
            ((2 * M).choose j : ℚ) ^ 3 * (eTr (eLam ^ j * eLamInv ^ (2 * M - j)) : ℚ)) := by
      rw [← Finset.sum_sub_distrib]
      refine DivP.sum hp _ _ fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hjM : j ≤ 2 * M := by omega
      have hwt : eTr (eLam ^ (j * p) * eLamInv ^ ((2 * M) * p - j * p)) =
          eTr (eLam ^ j * eLamInv ^ (2 * M - j)) := by
        rw [show (2 * M) * p = 2 * (M * p) by ring]
        exact eTr_weight_mul_p hp hp5 hjM
      rw [hwt, ← sub_mul]
      have hcube := choose_cube_mul_p_diff hp hp5 hr hM_dvd hjM
      simpa [add_zero] using hcube.mul hp (DivP.int_zero p hp _)
    have hndiv_part : DivP p (3 * r)
        (∑ k ∈ (Finset.range ((2 * M) * p)).filter (fun k => ¬ p ∣ k),
          (((2 * M) * p).choose k : ℚ) ^ 3 *
            (eTr (eLam ^ k * eLamInv ^ ((2 * M) * p - k)) : ℚ)) := by
      refine DivP.sum hp _ _ fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hN_dvd' : p ^ r ∣ (2 * M) * p := by
        rw [show (2 * M) * p = 2 * N by rw [hN_eq]; ring]; exact hN_dvd
      have hc := choose_not_dvd_divP hp hN_dvd' hk.2
      have hcube : DivP p (3 * r) ((((2 * M) * p).choose k : ℚ) ^ 3) := hc.pow hp 3
      simpa [add_zero] using hcube.mul hp (DivP.int_zero p hp _)
    have hrew : ((∑ j ∈ Finset.range (2 * M + 1),
          (((2 * M) * p).choose (j * p) : ℚ) ^ 3 *
            (eTr (eLam ^ (j * p) * eLamInv ^ ((2 * M) * p - j * p)) : ℚ)) +
        (∑ k ∈ (Finset.range ((2 * M) * p)).filter (fun k => ¬ p ∣ k),
          (((2 * M) * p).choose k : ℚ) ^ 3 *
            (eTr (eLam ^ k * eLamInv ^ ((2 * M) * p - k)) : ℚ))) -
        (∑ j ∈ Finset.range (2 * M + 1),
          ((2 * M).choose j : ℚ) ^ 3 * (eTr (eLam ^ j * eLamInv ^ (2 * M - j)) : ℚ)) =
        ((∑ j ∈ Finset.range (2 * M + 1),
            (((2 * M) * p).choose (j * p) : ℚ) ^ 3 *
              (eTr (eLam ^ (j * p) * eLamInv ^ ((2 * M) * p - j * p)) : ℚ)) -
          (∑ j ∈ Finset.range (2 * M + 1),
            ((2 * M).choose j : ℚ) ^ 3 * (eTr (eLam ^ j * eLamInv ^ (2 * M - j)) : ℚ))) +
        (∑ k ∈ (Finset.range ((2 * M) * p)).filter (fun k => ¬ p ∣ k),
          (((2 * M) * p).choose k : ℚ) ^ 3 *
            (eTr (eLam ^ k * eLamInv ^ ((2 * M) * p - k)) : ℚ)) := by ring
    rw [hrew]; exact hdiv_part.add hp hndiv_part
  have h2nd : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hinv2 : DivP p 0 ((2 : ℚ)⁻¹) := by simpa using DivP.inv_nat h2nd (by omega : 0 < 2)
  have hres := hinv2.mul hp h2diff
  rw [zero_add, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), one_mul] at hres
  exact hres

private theorem main_proved :
    ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n : ℕ, 0 < n → ∀ r : ℕ, 0 < r →
      a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r)] := by
  intro p hp hp5 n hn r hr
  have : Fact p.Prime := ⟨hp⟩
  set M := n * p ^ (r - 1)
  set N := n * p ^ r
  have hN_eq : N = M * p := by
    dsimp only [N, M]
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    ring
  have hMpos : 0 < M := Nat.mul_pos hn (Nat.pow_pos hp.pos)
  have hM_dvd : p ^ (r - 1) ∣ M := dvd_mul_left _ n
  have hvM : r - 1 ≤ padicValNat p M := (padicValNat_dvd_iff_le hMpos.ne').mp hM_dvd
  have hA : DivP p (3 * r) ((dA (2 * N) (2 * N) (2 * N) : ℚ) - (dA (2 * M) (2 * M) (2 * M) : ℚ)) :=
    dA_supercong hp hp5 hn hr
  have hB1 : DivP p (3 * r) (((3 * N).choose N : ℚ) - ((3 * M).choose M : ℚ)) := by
    have hk := kazandzidis hp hp5 hMpos (by omega : M < 3 * M)
    rw [show 3 * M - M = 2 * M by omega, show (3 * M) * p = 3 * N by rw [hN_eq]; ring, ← hN_eq] at hk
    have hmul : padicValNat p ((3 * M) * M * (2 * M)) =
        padicValNat p (3 * M) + padicValNat p M + padicValNat p (2 * M) := by
      rw [padicValNat.mul (Nat.mul_pos (by omega) hMpos).ne' (by omega),
        padicValNat.mul (by omega) hMpos.ne']
    have hv3M : r - 1 ≤ padicValNat p (3 * M) :=
      (padicValNat_dvd_iff_le (by omega)).mp (dvd_mul_of_dvd_right hM_dvd 3)
    have hv2M : r - 1 ≤ padicValNat p (2 * M) :=
      (padicValNat_dvd_iff_le (by omega)).mp (dvd_mul_of_dvd_right hM_dvd 2)
    rw [hmul] at hk
    exact hk.mono (by omega)
  have hB2 : DivP p (3 * r) (((2 * N).choose N : ℚ) - ((2 * M).choose M : ℚ)) := by
    have hk := kazandzidis hp hp5 hMpos (by omega : M < 2 * M)
    rw [show 2 * M - M = M by omega, show (2 * M) * p = 2 * N by rw [hN_eq]; ring, ← hN_eq] at hk
    have hmul : padicValNat p ((2 * M) * M * M) =
        padicValNat p (2 * M) + padicValNat p M + padicValNat p M := by
      rw [padicValNat.mul (Nat.mul_pos (by omega) hMpos).ne' hMpos.ne',
        padicValNat.mul (by omega) hMpos.ne']
    have hv2M : r - 1 ≤ padicValNat p (2 * M) :=
      (padicValNat_dvd_iff_le (by omega)).mp (dvd_mul_of_dvd_right hM_dvd 2)
    rw [hmul] at hk
    exact hk.mono (by omega)
  have hB : DivP p (3 * r)
      (((3 * N).choose N : ℚ) * ((2 * N).choose N : ℚ) -
        ((3 * M).choose M : ℚ) * ((2 * M).choose M : ℚ)) := by
    have hrew : ((3 * N).choose N : ℚ) * ((2 * N).choose N : ℚ) -
        ((3 * M).choose M : ℚ) * ((2 * M).choose M : ℚ) =
        ((3 * N).choose N : ℚ) * (((2 * N).choose N : ℚ) - ((2 * M).choose M : ℚ)) +
        (((3 * N).choose N : ℚ) - ((3 * M).choose M : ℚ)) * ((2 * M).choose M : ℚ) := by ring
    rw [hrew]
    exact DivP.add hp
      (by simpa [zero_add] using (DivP.nat_zero p hp _).mul hp hB2)
      (by simpa [add_zero] using hB1.mul hp (DivP.nat_zero p hp _))
  have ha_div : DivP p (3 * r) ((a N : ℚ) - (a M : ℚ)) := by
    rw [a_eq_factor_prod N, a_eq_factor_prod M]; push_cast
    have hrew : (dA (2 * N) (2 * N) (2 * N) : ℚ) * (((3 * N).choose N : ℚ) * ((2 * N).choose N : ℚ)) -
        (dA (2 * M) (2 * M) (2 * M) : ℚ) * (((3 * M).choose M : ℚ) * ((2 * M).choose M : ℚ)) =
        (dA (2 * N) (2 * N) (2 * N) : ℚ) *
          (((3 * N).choose N : ℚ) * ((2 * N).choose N : ℚ) -
            ((3 * M).choose M : ℚ) * ((2 * M).choose M : ℚ)) +
        ((dA (2 * N) (2 * N) (2 * N) : ℚ) - (dA (2 * M) (2 * M) (2 * M) : ℚ)) *
          (((3 * M).choose M : ℚ) * ((2 * M).choose M : ℚ)) := by ring
    rw [hrew]
    have hBM_int : DivP p 0 (((3 * M).choose M : ℚ) * ((2 * M).choose M : ℚ)) := by
      simpa [zero_add] using (DivP.nat_zero p hp _).mul hp (DivP.nat_zero p hp _)
    exact DivP.add hp
      (by simpa [zero_add] using (DivP.int_zero p hp _).mul hp hB)
      (by simpa [add_zero] using hA.mul hp hBM_int)
  have hdvd : ((p : ℤ) ^ (3 * r)) ∣ (a N - a M) := DivP.to_int_dvd hp (by push_cast; exact ha_div)
  rw [Int.modEq_iff_dvd]
  have : a M - a N = -(a N - a M) := by ring
  rw [this]; exact dvd_neg.mpr hdvd

end Proof

end OMA.S_oeis_a268552

theorem OMA.solution : type_of% @OMA.S_oeis_a268552.main :=
  OMA.S_oeis_a268552.Proof.main_proved
