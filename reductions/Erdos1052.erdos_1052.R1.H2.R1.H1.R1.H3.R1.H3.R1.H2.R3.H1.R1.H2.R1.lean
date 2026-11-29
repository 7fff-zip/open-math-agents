import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R3_H1_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R3.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R3.H1.R1.H2
-- Credit: @archittyagi06 (Codex, GPT-6)
-- The path contraction is from the earlier #1052 reduction.
-- The product-defect bound follows the three-repeat certificate, PR #66193.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R3_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (path_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem actual_no_five : ∀ {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : 64 ≤ padicValNat 2 n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hc : S.card=2)
    (hthree : n.factorization 3=1)
    (hqF : q ∈ n.primeFactors) (q2 : q ≠ 2) (hq3 : q%3=2) (hq9 : q%9 ≠ 8)
    (hqe : 5 ≤ n.factorization q)
    (honly : ∀ p ∈ n.primeFactors, p%3=2 → n.factorization p%2=1 → p=q)
    (h5 : 5 ∉ S), False := by
  classical

  let F (p : ℕ) : ℚ := (p + 1 : ℚ) / p

  let B (p : ℕ) : ℚ := (p + 1 : ℚ) / (p - 1 : ℚ)

  have child_mod_bound {p q : ℕ} (hp : 5 ≤ p) (hp6 : p % 6 = 1)
      (hq6 : q % 6 = 1) (h : p ∣ q+1) :
      q = 2*p-1 ∨ 8*p-1 ≤ q := by
    obtain ⟨m, hm⟩ := h
    have hmod := congrArg (· % 6) hm
    rw [Nat.add_mod, hq6, Nat.mul_mod, hp6, one_mul, Nat.mod_mod] at hmod
    norm_num at hmod
    by_cases e : m = 2
    · left
      simp only [e, mul_comm p 2] at hm
      omega
    · right
      have h8 : 8 ≤ m := by omega
      have hh := Nat.mul_le_mul_left p h8
      omega

  have B_anti {p q : ℕ} (hp : 2 ≤ p) (h : p ≤ q) : B q ≤ B p := by
    have hpQ : (2 : ℚ) ≤ p := by exact_mod_cast hp
    have hQ : (p : ℚ) ≤ q := by exact_mod_cast h
    unfold B
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

  have F_nonneg (p : ℕ) : 0 ≤ F p := by unfold F; positivity

  let potential (p : ℕ) : ℚ :=
    if p = 7 then (8/7)*(14/13)*(104/102)
    else if p = 13 then (14/13)*(104/102)
    else if p = 31 then (32/31)*(62/61)*(488/486)
    else if p = 61 then (62/61)*(488/486)
    else if p = 127 then (128/127)*(1016/1014)
    else if p = 37 then (38/37)*(74/73)*(584/582)
    else if p = 73 then (74/73)*(584/582)
    else if p = 43 then (44/43)*(344/342)
    else B p

  have potential_le_B (p : ℕ) : potential p ≤ B p := by
    unfold potential
    split_ifs with h7 h13 h31 h61 h127 h37 h73 h43
    · subst p; norm_num [B]
    · subst p; norm_num [B]
    · subst p; norm_num [B]
    · subst p; norm_num [B]
    · subst p; norm_num [B]
    · subst p; norm_num [B]
    · subst p; norm_num [B]
    · subst p; norm_num [B]
    · exact le_rfl

  have F_le_potential {p : ℕ} (hp : 5 ≤ p) : F p ≤ potential p := by
    unfold potential
    split_ifs with h7 h13 h31 h61 h127 h37 h73 h43
    · subst p; norm_num [F]
    · subst p; norm_num [F]
    · subst p; norm_num [F]
    · subst p; norm_num [F]
    · subst p; norm_num [F]
    · subst p; norm_num [F]
    · subst p; norm_num [F]
    · subst p; norm_num [F]
    · have hpQ : (5 : ℚ) ≤ p := by exact_mod_cast hp
      unfold F B
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith

  have F_mul_B {p : ℕ} (hp : 5 ≤ p) : F p * B (2*p-1) = B p := by
    have hpQ : (5 : ℚ) ≤ p := by exact_mod_cast hp
    unfold F B
    rw [Nat.cast_sub (by omega : 1 ≤ 2*p)]
    push_cast
    have h0 : (p : ℚ) ≠ 0 := by linarith
    have h1 : (p : ℚ) - 1 ≠ 0 := by linarith
    rw [show 2 * (p : ℚ) - 1 - 1 = 2 * ((p : ℚ) - 1) by ring]
    field_simp [h0, h1]
    <;> ring

  have potential_step {p q : ℕ} (hp : 5 ≤ p) (hp6 : p % 6 = 1)
      (hq : q.Prime) (hq6 : q % 6 = 1) (hd : p ∣ q+1) :
      F p * potential q ≤ potential p := by
    have hs := child_mod_bound hp hp6 hq6 hd
    have hB {u : ℕ} (hu : 2 ≤ u) (hle : u ≤ q) : potential q ≤ B u :=
      (potential_le_B q).trans (B_anti hu hle)
    have hF := F_nonneg p
    generalize hP : potential q = v
    unfold potential
    have hBV {u : ℕ} (hu : 2 ≤ u) (hle : u ≤ q) : v ≤ B u := by
      rw [← hP]
      exact hB hu hle
    split_ifs with h7 h13 h31 h61 h127 h37 h73 h43
    · subst p
      rcases hs with he | hlarge
      · have : q = 13 := by omega
        subst q
        rw [← hP]
        norm_num [F, potential]
      · have h := hBV (by decide : 2 ≤ 55) (by omega)
        norm_num [B,F] at h ⊢
        linarith
    · subst p
      have hlarge := hs.resolve_left (fun he => (by norm_num : ¬ Nat.Prime 25) (by simpa [he] using hq))
      have h := hBV (by decide : 2 ≤ 103) (by omega)
      norm_num [B,F] at h ⊢
      linarith
    · subst p
      rcases hs with he | hlarge
      · have : q = 61 := by omega
        subst q
        rw [← hP]
        norm_num [F, potential]
      · have h := hBV (by decide : 2 ≤ 247) (by omega)
        norm_num [B,F] at h ⊢
        linarith
    · subst p
      have hlarge := hs.resolve_left (fun he => (by norm_num : ¬ Nat.Prime 121) (by simpa [he] using hq))
      have h := hBV (by decide : 2 ≤ 487) (by omega)
      norm_num [B,F] at h ⊢
      linarith
    · subst p
      have hlarge := hs.resolve_left (fun he => (by norm_num : ¬ Nat.Prime 253) (by simpa [he] using hq))
      have h := hBV (by decide : 2 ≤ 1015) (by omega)
      norm_num [B,F] at h ⊢
      linarith
    · subst p
      rcases hs with he | hlarge
      · have : q = 73 := by omega
        subst q
        rw [← hP]
        norm_num [F, potential]
      · have h := hBV (by decide : 2 ≤ 295) (by omega)
        norm_num [B,F] at h ⊢
        linarith
    · subst p
      have hlarge := hs.resolve_left (fun he => (by norm_num : ¬ Nat.Prime 145) (by simpa [he] using hq))
      have h := hBV (by decide : 2 ≤ 583) (by omega)
      norm_num [B,F] at h ⊢
      linarith
    · subst p
      have hlarge := hs.resolve_left (fun he => (by norm_num : ¬ Nat.Prime 85) (by simpa [he] using hq))
      have h := hBV (by decide : 2 ≤ 343) (by omega)
      norm_num [B,F] at h ⊢
      linarith
    · have h := hBV (by omega : 2 ≤ 2*p-1) (by omega)
      exact (mul_le_mul_of_nonneg_left h hF).trans_eq (F_mul_B hp)

  have geom_bound {x : ℚ} (hx : 0 ≤ x) (hy : x < 1) (n : ℕ) :
      ∑ i ∈ Finset.range n, x ^ i ≤ 1 / (1 - x) := by
    rw [geom_sum_eq hy.ne]
    have h : 0 < 1 - x := by linarith
    have hp : 0 ≤ x ^ n := pow_nonneg hx n
    have he : (x ^ n - 1) / (x - 1) = (1 - x ^ n) / (1 - x) := by
      have hne : x - 1 ≠ 0 := by linarith
      field_simp [hne, h.ne']
      ring
    rw [he, div_le_div_iff_of_pos_right h]
    linarith

  have mixed_geometric_sum (T : Finset (ℕ × ℕ × ℕ)) {a b c : ℚ}
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
      (ha' : a < 1) (hb' : b < 1) (hc' : c < 1)
      (hT : ∀ t ∈ T, 0 < t.1 + t.2.1) :
      (∑ t ∈ T, a ^ t.1 * (b ^ t.2.1 * c ^ t.2.2)) ≤ ((1 / (1 - a)) * (1 / (1 - b)) - 1) * (1 / (1 - c)) := by
    classical
    let n := T.sup (fun t => max t.1 (max t.2.1 t.2.2)) + 1
    let R := Finset.range n
    let Full := R ×ˢ (R ×ˢ R)
    let A := Full.filter (fun t => 0 < t.1 + t.2.1)
    let D := ({0} : Finset ℕ) ×ˢ (({0} : Finset ℕ) ×ˢ R)
    let W (t : ℕ × ℕ × ℕ) := a ^ t.1 * (b ^ t.2.1 * c ^ t.2.2)
    let X := ∑ i ∈ R, a ^ i
    let Y := ∑ j ∈ R, b ^ j
    let Z := ∑ k ∈ R, c ^ k
    have hn : 0 < n := by dsimp [n]; omega
    have hsub : T ⊆ A := by
      intro t ht
      have hl := Finset.le_sup (f := fun t : ℕ × ℕ × ℕ => max t.1 (max t.2.1 t.2.2)) ht
      have hlt : max t.1 (max t.2.1 t.2.2) < n := by
        dsimp [n]
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (lt_of_le_of_lt (le_max_left _ _) hlt),
          Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hlt),
              Finset.mem_range.mpr (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hlt)⟩⟩,
        hT t ht⟩
    have hcomp : Full.filter (fun t => ¬ 0 < t.1 + t.2.1) = D := by
      ext t
      rcases t with ⟨i,j,k⟩
      simp only [Full, D, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, _, hk⟩, h⟩
        exact ⟨by omega, by omega, hk⟩
      · rintro ⟨rfl,rfl,hk⟩
        exact ⟨⟨Finset.mem_range.mpr hn, Finset.mem_range.mpr hn, hk⟩, by decide⟩
    have hadd : (∑ t ∈ A, W t) + (∑ t ∈ D, W t) = ∑ t ∈ Full, W t := by
      rw [← hcomp]
      exact Finset.sum_filter_add_sum_filter_not Full _ W
    have hsum : (∑ t ∈ Full, W t) = X * Y * Z := by
      unfold Full W
      calc
        _ = ∑ i ∈ R, ∑ j ∈ R, ∑ k ∈ R, a^i*(b^j*c^k) := by
          simp only [Finset.sum_product]
        _ = ∑ i ∈ R, a^i*(Y*Z) := by
          apply Finset.sum_congr rfl
          intro i hi
          calc
            _ = ∑ j ∈ R, a^i*(b^j*Z) := by
              apply Finset.sum_congr rfl
              intro j hj
              unfold Z
              rw [Finset.mul_sum, Finset.mul_sum]
            _ = _ := by
              rw [← Finset.mul_sum]
              unfold Y
              rw [Finset.sum_mul]
        _ = _ := by
          unfold X
          rw [mul_assoc, ← Finset.sum_mul]
    have hd : (∑ t ∈ D, W t) = Z := by
      simp [D, W, Z]
    rw [hsum, hd] at hadd
    have hs : (∑ t ∈ A, W t) = (X * Y - 1) * Z := by rw [sub_mul, one_mul]; linarith
    have hX : X ≤ 1 / (1 - a) := geom_bound ha ha' n
    have hY : Y ≤ 1 / (1 - b) := geom_bound hb hb' n
    have hZ : Z ≤ 1 / (1 - c) := geom_bound hc hc' n
    have hYn : 0 ≤ Y := Finset.sum_nonneg fun _ _ => pow_nonneg hb _
    have hZn : 0 ≤ Z := Finset.sum_nonneg fun _ _ => pow_nonneg hc _
    have hA : (0 : ℚ) < 1 - a := by linarith
    have hB : (0 : ℚ) < 1 - b := by linarith
    have ha1 : 1 ≤ 1 / (1 - a) := by
      apply (le_div_iff₀ hA).mpr
      linarith
    have hb1 : 1 ≤ 1 / (1 - b) := by
      apply (le_div_iff₀ hB).mpr
      linarith
    have hxy := mul_le_mul hX hY hYn (div_nonneg (by norm_num) hA.le)
    have hnonneg : 0 ≤ (1 / (1-a)) * (1 / (1-b)) - 1 := by
      have hm := mul_le_mul ha1 hb1 (by norm_num : (0 : ℚ) ≤ 1) (div_nonneg (by norm_num) hA.le)
      linarith
    calc
      _ ≤ ∑ t ∈ A, W t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => by
          exact mul_nonneg (pow_nonneg ha _) (mul_nonneg (pow_nonneg hb _) (pow_nonneg hc _))
      _ = _ := hs
      _ ≤ _ := mul_le_mul (sub_le_sub_right hxy 1) hZ hZn hnonneg

  have subtract_window (T C : Finset (ℕ × ℕ × ℕ)) {a b c : ℚ}
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
      (ha' : a < 1) (hb' : b < 1) (hc' : c < 1)
      (hT : ∀ t ∈ T ∪ C, 0 < t.1 + t.2.1)
      (f h : (ℕ × ℕ × ℕ) → ℚ)
      (hf : ∀ t ∈ T, f t ≤ a^t.1 * (b^t.2.1 * c^t.2.2))
      (hh : ∀ t ∈ C, 0 ≤ h t)
      (hfC : ∀ t ∈ T, t ∈ C → f t ≤ h t) :
      (∑ t ∈ T, f t) ≤ ((1/(1-a))*(1/(1-b))-1)*(1/(1-c)) -
        ∑ t ∈ C, (a^t.1 * (b^t.2.1 * c^t.2.2) - h t) := by
    classical
    let g (t : ℕ × ℕ × ℕ) := a^t.1 * (b^t.2.1 * c^t.2.2)
    have hd : Disjoint (T \ C) C := Finset.disjoint_left.mpr fun p hp hc =>
      (Finset.mem_sdiff.mp hp).2 hc
    have hsplit : (T \ C) ∪ C = T ∪ C := Finset.sdiff_union_self_eq_union
    have hg := mixed_geometric_sum (T ∪ C) ha hb hc ha' hb' hc' hT
    have hsum : (∑ t ∈ T \ C, g t) + (∑ t ∈ C, g t) = ∑ t ∈ T ∪ C, g t := by
      rw [← hsplit, Finset.sum_union hd]
    have hfSum : (∑ t ∈ T, f t) ≤ (∑ t ∈ T \ C, g t) + (∑ t ∈ C, h t) := by
      have ha := Finset.sum_sdiff (f := f) (Finset.inter_subset_left : T ∩ C ⊆ T)
      have hsd : T \ (T ∩ C) = T \ C := by ext t; simp
      rw [hsd] at ha
      have hc1 : (∑ t ∈ T \ C, f t) ≤ ∑ t ∈ T \ C, g t := by
        apply Finset.sum_le_sum
        intro t ht
        exact hf t (Finset.mem_sdiff.mp ht).1
      have hc2 : (∑ t ∈ T ∩ C, f t) ≤ ∑ t ∈ C, h t := calc
        _ ≤ ∑ t ∈ T ∩ C, h t := by
          apply Finset.sum_le_sum
          intro t ht
          exact hfC t (Finset.mem_inter.mp ht).1 (Finset.mem_inter.mp ht).2
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun t ht _ => hh t ht)
      linarith
    rw [Finset.sum_sub_distrib]
    change _ ≤ _ - ((∑ t ∈ C, g t) - ∑ t ∈ C, h t)
    change (∑ t ∈ T ∪ C, g t) ≤ _ at hg
    linarith

  have exponent_parity {p q r i j k : ℕ} (hp3 : p%3=1) (hk : 1 ≤ k)
      (hq3 : q%3 ≠ 0) (hr3 : r%3 ≠ 0) (hprod : p+1=2^k*q^i*r^j) :
      k = 2*((k-1)/2) + 1 + (((if q%3=2 then i else 0) + (if r%3=2 then j else 0))%2) := by
    have factored (x t : ℕ) (h : x%3 ≠ 0) :
        (x : ZMod 3)^t = 2^(if x%3=2 then t else 0) := by
      have he : (x : ZMod 3) = ((x%3 : ℕ) : ZMod 3) := by
        simp only [ZMod.natCast_mod]
      by_cases h2 : x%3=2
      · simp only [he, h2, if_true, Nat.cast_ofNat]
      · have h1 : x%3=1 := by omega
        rw [he,h1] <;> norm_num
    let u := if q%3=2 then i else 0
    let v := if r%3=2 then j else 0
    have h : (2:ZMod 3)^(k+u+v)=2 := by
      have he := congrArg (fun n : ℕ => (n : ZMod 3)) hprod
      push_cast at he
      have hp : (p : ZMod 3)=1 := by
        rw [← ZMod.natCast_mod p 3, hp3]
        norm_num
      rw [hp, factored q i hq3, factored r j hr3] at he
      have hh : (1:ZMod 3) + 1 = 2 := by ring
      rw [hh] at he
      simpa only [u, v, pow_add, Nat.cast_ofNat] using he.symm
    have hmod : (k+u+v)%2=1 := by
      let z := k+u+v
      have he : z=2*(z/2)+z%2 := by omega
      have hsq : (2:ZMod 3)^(2:ℕ) = 1 := by decide
      have hres : (2:ZMod 3)^z = 2^(z%2) := calc
        (2:ZMod 3)^z = (2:ZMod 3)^(2*(z/2)+z%2) :=
          congrArg (fun k : ℕ => (2:ZMod 3)^k) he
        _ = _ := by rw [pow_add,pow_mul,hsq,one_pow,one_mul]
      change (2:ZMod 3)^z = 2 at h
      rw [hres] at h
      by_contra! hn
      have hz : z%2=0 := by omega
      rw [hz] at h
      exact (by decide : ¬ (2:ZMod 3)^0 = 2) h
    change k = 2*((k-1)/2) + 1 + ((u+v)%2)
    omega

  let lightPure : ℚ := (32/31)*(62/61)*(488/486)*(128/127)*(1016/1014)*(3072/3071)

  let fullPure : ℚ := (8/7)*(14/13)*(104/102)*lightPure

  let window (j : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    ((Finset.range 3) ×ˢ ((Finset.range j) ×ˢ (Finset.range 3))).filter
      (fun t => 0 < t.1+t.2.1)

  let oddIndex (q r i j : ℕ) : ℕ :=
    1 + (((if q%3=2 then i else 0) + (if r%3=2 then j else 0))%2)

  let candidate (q r : ℕ) (t : ℕ × ℕ × ℕ) : ℕ :=
    2^(2*t.2.2 + oddIndex q r t.1 t.2.1)*q^t.1*r^t.2.1 - 1

  let discarded (q r p : ℕ) : Bool :=
    (p == q) || (p == r) ||
      [3,5,7,11,13,17,19,23,29,31,37,41,43,47].any
        (fun z => decide (z < p) && (p%z == 0))

  let pointCap (q r : ℕ) (t : ℕ × ℕ × ℕ) : ℚ :=
    let p := candidate q r t
    if discarded q r p then 0
    else if p=37 then 1 - ((38/37 : ℚ)*(74/73)*(584/582))⁻¹
    else if p=43 then 1 - ((44/43 : ℚ)*(344/342))⁻¹
    else 2/((p:ℚ)+1)

  let geometricMass (q r : ℕ) (t : ℕ × ℕ × ℕ) : ℚ :=
    (1/(q:ℚ))^t.1 * ((1/(r:ℚ))^t.2.1 * (1/4:ℚ)^t.2.2)

  let upperDefect (q r j : ℕ) : ℚ :=
    (4/3 : ℚ)*(((q:ℚ)/(q-1))*((r:ℚ)/(r-1))-1) -
      ∑ t ∈ window j, (geometricMass q r t - pointCap q (if j=1 then 0 else r) t)

  let capRatio (q r j e : ℕ) : ℚ :=
    (4/3 : ℚ)*(1 + 1/2^64)*(1 + 1/(q:ℚ)^e)*(1 + 1/(r:ℚ)^2) *
      (if q=7 ∨ r=7 then lightPure else fullPure) / (1 - upperDefect q r j)

  have small_pairs :
      ∀ q ∈ ({11,23,29}:Finset ℕ), ∀ r ∈ ({7,11,13,17,19,23,29,31}:Finset ℕ),
        q ≠ r → q < 29 ∨ r < 29 →
          upperDefect q r 3 < 1 ∧ capRatio q r 3 5 < 2 := by
    dsimp only [capRatio, upperDefect, window, geometricMass, pointCap, discarded, candidate, oddIndex, fullPure, lightPure]
    decide +kernel

  have single_small :
      ∀ q ∈ ({7,11,13,17,19,23}:Finset ℕ),
        upperDefect q 37 1 < 1 ∧ capRatio q 37 1 2 < 2 := by
    dsimp only [capRatio, upperDefect, window, geometricMass, pointCap, discarded, candidate, oddIndex, fullPure, lightPure]
    decide +kernel

  have discarded_not_prime {q r p : ℕ} (hpq : p ≠ q) (hpr : p ≠ r) (hp : p.Prime) :
      discarded q r p = false := by
    by_contra! hbad
    have hh : discarded q r p = true := by
      cases he : discarded q r p
      · exact (hbad he).elim
      · rfl
    unfold discarded at hh
    simp only [Bool.or_eq_true, beq_iff_eq, hpq, hpr, false_or, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hh
    obtain ⟨z,hz,hlt,h0⟩ := hh
    have hz1 : 1 < z := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      omega
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

  let leaves (P : Finset ℕ) : Finset ℕ :=
    P.filter (fun p => ¬ ∃ q ∈ P, q ∣ p+1)

  have add_div_eq {p : ℕ} (hp : 0 < p) :
      (1:ℚ)+1/(p:ℚ) = F p := by
    unfold F
    have hpq : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    field_simp

  have forest_bound {P : Finset ℕ}
      (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ p%6=1)
      (uni : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, c ∣ a+1 → c ∣ b+1 → a = b) :
      (∏ p ∈ P, (1 + 1/(p:ℚ))) ≤ ∏ p ∈ leaves P, potential p := by
    classical
    let has (p : ℕ) := ∃ q ∈ P, q ∣ p+1
    let g (p : ℕ) := if h : has p then Classical.choose h else 0
    have gP {p : ℕ} (h : has p) : g p ∈ P := by
      dsimp only [g]
      rw [dif_pos h]
      exact (Classical.choose_spec h).1
    have gd {p : ℕ} (h : g p ∈ P) : g p ∣ p+1 := by
      by_cases e : has p
      · dsimp only [g]
        rw [dif_pos e]
        exact (Classical.choose_spec e).2
      · have h0 : g p = 0 := by dsimp only [g]; rw [dif_neg e]
        rw [h0] at h
        have := (hP 0 h).2.1
        omega
    have hEq : P.filter (fun p => g p ∉ P) = leaves P := by
      apply Finset.filter_congr
      intro p hp
      constructor
      · intro hg he
        exact hg (gP he)
      · intro hn hg
        exact hn ⟨g p,hg,gd hg⟩
    rw [← hEq]
    refine path_bound g potential P.card P rfl (fun p hp => by have := (hP p hp).2.1; omega) ?_ ?_ ?_ ?_
    · intro p hp hgp
      have hh := child_mod_bound (hP _ hgp).2.1 (hP _ hgp).2.2 (hP _ hp).2.2 (gd hgp)
      have := (hP _ hgp).2.1
      omega
    · intro p hp q hq hgp he
      have hqg : g q ∈ P := by rw [← he]; exact hgp
      have hqd : g p ∣ q+1 := by rw [he]; exact gd hqg
      exact uni p hp q hq (g p) hgp (gd hgp) hqd
    · intro p hp
      rw [add_div_eq (by have := (hP p hp).2.1; omega)]
      exact F_le_potential (hP _ hp).2.1
    · intro p hp hgp
      rw [add_div_eq (by have := (hP _ hgp).2.1; omega)]
      exact potential_step (hP _ hgp).2.1 (hP _ hgp).2.2 (hP _ hp).1 (hP _ hp).2.2 (gd hgp)

  have leaf_factorization {P : Finset ℕ} {p q r : ℕ}
      (hp : p ∈ leaves P) (hq : 7 ≤ q) (hr : 7 ≤ r) (hne : q ≠ r)
      (podd : Odd p)
      (support : ∀ s : ℕ, s.Prime → s ∣ p+1 → s=2 ∨ s=q ∨ s=r ∨ s ∈ P) :
      ∃ k i j : ℕ, 1 ≤ k ∧ p+1=2^k*q^i*r^j := by
    classical
    have hf : (p+1).primeFactors ⊆ ({2,q,r}:Finset ℕ) := by
      intro s hs
      obtain ⟨sp,sd,-⟩ := Nat.mem_primeFactors.mp hs
      rcases support s sp sd with rfl|rfl|rfl|ht
      · simp
      · simp
      · simp
      · exact False.elim ((Finset.mem_filter.mp hp).2 ⟨s,ht,sd⟩)
    have he : (∏ s ∈ ({2,q,r}:Finset ℕ), s^(p+1).factorization s) = p+1 := by
      rw [← Finset.prod_subset hf]
      · exact (Nat.prod_primeFactors_pow_factorization (n:=p+1) (Nat.succ_ne_zero p)).symm
      · intro s hs hn
        have h0 : (p+1).factorization s = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact hn
        simp [h0]
    have hp2 : 2 ∣ p+1 := by
      obtain ⟨v,hv⟩ := podd
      exact ⟨v+1,by omega⟩
    refine ⟨(p+1).factorization 2,(p+1).factorization q,(p+1).factorization r,
      Nat.prime_two.factorization_pos_of_dvd (by omega) hp2,?_⟩
    simpa [Finset.prod_insert, show 2 ≠ q by omega, show 2 ≠ r by omega, hne, mul_assoc]
      using he.symm

  have weierstrass {S : Finset ℕ} {f : ℕ → ℚ}
      (hf : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ 1) :
      1 - ∑ p ∈ S, f p ≤ ∏ p ∈ S, (1 - f p) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      rw [Finset.sum_insert hp, Finset.prod_insert hp]
      have hf0 := hf p (Finset.mem_insert_self p S)
      have hs0 : 0 ≤ ∑ q ∈ S, f q :=
        Finset.sum_nonneg fun q hq => (hf q (Finset.mem_insert_of_mem hq)).1
      have hi := ih fun q hq => hf q (Finset.mem_insert_of_mem hq)
      nlinarith

  have defect_product {S : Finset ℕ} {w : ℕ → ℚ} {D : ℚ}
      (hw : ∀ p ∈ S, 1 ≤ w p)
      (hs : (∑ p ∈ S, (1-(w p)⁻¹)) ≤ D) (hD : D < 1) :
      (∏ p ∈ S, w p) ≤ (1-D)⁻¹ := by
    have hf (p) (hp : p ∈ S) : 0 ≤ 1-(w p)⁻¹ ∧ 1-(w p)⁻¹ ≤ 1 := by
      have h := inv_anti₀ (by norm_num : (0:ℚ) < 1) (hw p hp)
      norm_num at h
      have hi : 0 ≤ (w p)⁻¹ := inv_nonneg.mpr ((zero_le_one : (0:ℚ) ≤ 1).trans (hw p hp))
      constructor <;> linarith
    have hprod := weierstrass hf
    simp only [sub_sub_cancel] at hprod
    have hF : 1-D ≤ ∏ p ∈ S,(w p)⁻¹ :=
      (sub_le_sub_left hs 1).trans hprod
    have h := inv_anti₀ (by linarith : 0 < 1-D) hF
    rw [← Finset.prod_inv_distrib] at h
    simpa only [inv_inv] using h

  have one_le_potential {p : ℕ} (hp : 5 ≤ p) : 1 ≤ potential p := by
    refine le_trans ?_ (F_le_potential hp)
    unfold F
    have hpq : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    exact (le_div_iff₀ hpq).2 (by linarith)

  have defect_le {p : ℕ} (hp : 5 ≤ p) :
      1 - (potential p)⁻¹ ≤ 2/((p:ℚ)+1) := by
    have h0 : (0:ℚ) < potential p := by linarith [one_le_potential hp]
    have h := inv_anti₀ h0 (potential_le_B p)
    have he : 1 - (B p)⁻¹ = 2/((p:ℚ)+1) := by
      have hpq : (5:ℚ) ≤ p := by exact_mod_cast hp
      have h1 : (p:ℚ)+1 ≠ 0 := by linarith
      unfold B
      rw [inv_div]
      field_simp [h1]
      ring
    linarith [h, he]

  have pure_tail {L : Finset ℕ}
      (hL : ∀ p ∈ L, 5 ≤ p ∧ p.Prime ∧
        ∃ j : ℕ, p+1=2^(13+2*j)) :
      ∏ p ∈ L, potential p ≤ (3072/3071 : ℚ) := by
    classical
    let j (p : ℕ) := if h : ∃ j : ℕ, p+1=2^(13+2*j) then Classical.choose h else 0
    have hj (p) (hp : p ∈ L) : p+1=2^(13+2*j p) := by
      have h := (hL p hp).2.2
      dsimp only [j]
      rw [dif_pos h]
      exact Classical.choose_spec h
    have hinj : Set.InjOn j ↑L := by
      intro p hp q hq he
      have h1 := hj p hp
      have h2 := hj q hq
      rw [he] at h1
      omega
    have hterm (p) (hp : p ∈ L) : 2/((p:ℚ)+1) = (1/4096:ℚ)*(1/4:ℚ)^j p := by
      have he : (p:ℚ)+1 = (2:ℚ)^(13+2*j p) := by exact_mod_cast hj p hp
      rw [he,pow_add,pow_mul,div_pow]
      norm_num <;> ring
    let V := L.image j
    let R := Finset.range (V.sup id+1)
    have hVR : V ⊆ R := fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    have hsum : ∑ i ∈ V, (1/4:ℚ)^i ≤ 4/3 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hVR
        (fun i hi _ => by positivity)).trans ?_
      change (∑ i ∈ Finset.range (V.sup id+1), (1/4:ℚ)^i) ≤ _
      have hh := geom_bound (x:=1/4) (by norm_num) (by norm_num) (V.sup id+1)
      norm_num at hh ⊢
      exact hh
    have hLBound : ∑ p ∈ L, (1-(potential p)⁻¹) ≤ 1/3072 := calc
      _ ≤ ∑ p ∈ L, 2/((p:ℚ)+1) :=
        Finset.sum_le_sum fun p hp => defect_le (hL p hp).1
      _ = ∑ p ∈ L, (1/4096:ℚ)*(1/4:ℚ)^j p := Finset.sum_congr rfl hterm
      _ = (1/4096:ℚ)*(∑ i ∈ V, (1/4:ℚ)^i) := by
        rw [Finset.mul_sum, show V = L.image j by rfl, Finset.sum_image hinj]
      _ ≤ _ := by linarith
    have hu := defect_product (fun p hp => one_le_potential (hL p hp).1) hLBound (by norm_num)
    norm_num at hu ⊢
    exact hu

  have pure_product {L : Finset ℕ}
      (hL : ∀ p ∈ L, 5 ≤ p ∧ p.Prime ∧ ∃ k : ℕ, p+1=2^k) :
      (∏ p ∈ L, potential p) ≤ fullPure ∧
        (7 ∉ L → (∏ p ∈ L, potential p) ≤ lightPure) := by
    classical
    let few : Finset ℕ := {7,31,127}
    let U := L ∩ few
    let V := L \ few
    have hpV (p) (hp : p ∈ V) : 5 ≤ p ∧ p.Prime ∧ ∃ j : ℕ, p+1=2^(13+2*j) := by
      have ⟨hpL,hpN⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hp5,hpp,k,hk⟩ := hL p hpL
      have kp : k.Prime := by
        apply Nat.Prime.of_mersenne
        simpa [mersenne, ← hk] using hpp
      have hpval : p=2^k-1 := by omega
      have kge : 13 ≤ k := by
        by_contra! hlt
        interval_cases k <;> norm_num at kp <;> norm_num [few,hpval] at hpN <;> norm_num [hpval] at hp5 <;> norm_num [hpval] at hpp
      have hko := Nat.odd_iff.mp (kp.odd_of_ne_two (by omega))
      exact ⟨hp5,hpp, (k-13)/2, by rw [show 13+2*((k-13)/2)=k by omega]; exact hk⟩
    have ht := pure_tail hpV
    have hdis : Disjoint V U := Finset.disjoint_left.mpr (by
      intro p hp hq
      exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp hq).2)
    have he : V∪U = L := by
      ext p
      simp [V,U]
      tauto
    have hLsplit : (∏ p ∈ L, potential p) =
        (∏ p ∈ V, potential p)*(∏ p ∈ U, potential p) := by
      rw [← he, Finset.prod_union hdis]
    have H {W : Finset ℕ} (hu : U ⊆ W) (hW : ∀ p ∈ W, 5 ≤ p) :
        (∏ p ∈ U,potential p) ≤ ∏ p ∈ W,potential p :=
      Finset.prod_le_prod_of_subset_of_one_le hu
        (fun p hp => le_trans (by norm_num) (one_le_potential (hW p (hu hp))))
        (fun p hp _ => one_le_potential (hW p hp))
    have hUn : 0 ≤ ∏ p ∈ U,potential p :=
      Finset.prod_nonneg (fun p hp => le_trans (by norm_num)
        (one_le_potential (hL p (Finset.mem_inter.mp hp).1).1))
    constructor
    · have hh := H (W := few) Finset.inter_subset_right (fun p hp => by
        simp [few] at hp; omega)
      rw [hLsplit]
      have H := mul_le_mul ht hh hUn (by norm_num : (0:ℚ) ≤ 3072/3071)
      exact H.trans (by norm_num [few, fullPure, lightPure, potential, Finset.prod_insert])
    · intro h7
      have hu : U ⊆ ({31,127}:Finset ℕ) := by
        intro p hp
        obtain ⟨hpL,hpF⟩ := Finset.mem_inter.mp hp
        have hp7 : p ≠ 7 := fun h => h7 (h ▸ hpL)
        simpa [few,hp7] using hpF
      have hh := H hu (fun p hp => by simp at hp; omega)
      rw [hLsplit]
      have H := mul_le_mul ht hh hUn (by norm_num : (0:ℚ) ≤ 3072/3071)
      exact H.trans (by norm_num [lightPure,potential,Finset.prod_insert])

  have cap_of_valid_candidate {q r p : ℕ} {t : ℕ×ℕ×ℕ}
      (hp : p.Prime) (p5 : 5 ≤ p) (h1 : p ≠ q) (h2 : p ≠ r)
      (he : candidate q r t=p) :
      1-(potential p)⁻¹ ≤ pointCap q r t := by
    unfold pointCap
    rw [he]
    dsimp only []
    rw [discarded_not_prime h1 h2 hp]
    simp only [Bool.false_eq_true, if_false]
    split_ifs with h37 h43
    · rw [h37]; norm_num [potential]
    · rw [h43]; norm_num [potential]
    · exact defect_le p5

  have mass_ge {q r p : ℕ} {t : ℕ×ℕ×ℕ}
      (hq : 7 ≤ q) (hr : 7 ≤ r) (he : candidate q r t=p) :
      2/((p:ℚ)+1) ≤ geometricMass q r t := by
    have hqQ : (0:ℚ) < q := by exact_mod_cast (show 0 < q by omega)
    have hrQ : (0:ℚ) < r := by exact_mod_cast (show 0 < r by omega)
    have hqN : 0 < q := by omega
    have hrN : 0 < r := by omega
    let u := oddIndex q r t.1 t.2.1
    have hu : 1 ≤ u := by simp [u,oddIndex]
    have he' : p+1 = 2^(2*t.2.2+u)*q^t.1*r^t.2.1 := by
      have h0 : 0 < 2^(2*t.2.2+u)*q^t.1*r^t.2.1 := by positivity
      change 2^(2*t.2.2+u)*q^t.1*r^t.2.1 - 1 = p at he
      omega
    have hpQ : (p:ℚ)+1 = (2:ℚ)^(2*t.2.2+u)*(q:ℚ)^t.1*(r:ℚ)^t.2.1 := by exact_mod_cast he'
    let A := (q:ℚ)^t.1*((r:ℚ)^t.2.1*(4:ℚ)^t.2.2)
    have hA : 0 < A := by dsimp [A]; positivity
    have hpA : (p:ℚ)+1 = 2^u*A := by
      rw [hpQ, pow_add, pow_mul]
      norm_num [A] <;> ring
    have hgm : geometricMass q r t = 1/A := by
      unfold geometricMass A
      rw [div_pow,div_pow,div_pow]
      simp only [one_pow]
      field_simp [hqQ.ne',hrQ.ne']
    have h2 : (2:ℚ) ≤ 2^u := by
      have hu2 : u ≤ 2 := by dsimp [u,oddIndex]; omega
      have hc : u=1 ∨ u=2 := by omega
      rcases hc with h|h <;> norm_num [h]
    rw [hpA,hgm]
    rw [div_le_div_iff₀ (by positivity) hA]
    simpa using mul_le_mul_of_nonneg_right h2 hA.le

  have mixed_defect {L : Finset ℕ} {q r : ℕ}
      (hq : 7 ≤ q) (hr : 7 ≤ r) (hq3 : q%3 ≠ 0) (hr3 : r%3 ≠ 0)
      (hL : ∀ p ∈ L, p.Prime ∧ 5 ≤ p ∧ p%3=1 ∧ p ≠ q ∧ p ≠ r ∧
        ∃ i j k : ℕ, 0 < i+j ∧ 1 ≤ k ∧ p+1=2^k*q^i*r^j) :
      ∀ b : ℕ, (∑ p ∈ L, (1-(potential p)⁻¹)) ≤ upperDefect q r b := by
    classical
    let ok (p : ℕ) (t : ℕ×ℕ×ℕ) :=
      0 < t.1+t.2.1 ∧ 1 ≤ t.2.2 ∧ p+1=2^t.2.2*q^t.1*r^t.2.1
    let raw (p : ℕ) := if h : ∃ t, ok p t then Classical.choose h else (0,0,0)
    let key (p : ℕ) := ((raw p).1, (raw p).2.1, ((raw p).2.2-1)/2)
    have hraw (p) (hp : p ∈ L) : ok p (raw p) := by
      obtain ⟨i,j,k,hij,hk,he⟩ := (hL p hp).2.2.2.2.2
      have H : ∃ t, ok p t := ⟨(i,j,k),hij,hk,he⟩
      dsimp only [raw]
      rw [dif_pos H]
      exact Classical.choose_spec H
    have hkey (p) (hp : p ∈ L) : candidate q r (key p)=p := by
      have H := hraw p hp
      obtain ⟨hi,hk,hfact⟩ := H
      have hpar := exponent_parity (hL p hp).2.2.1 hk hq3 hr3 hfact
      unfold candidate key oddIndex
      change 2^(2*(((raw p).2.2-1)/2) +
        (1 + (((if q%3=2 then (raw p).1 else 0) + (if r%3=2 then (raw p).2.1 else 0))%2))) *
        q^(raw p).1*r^(raw p).2.1-1=p
      have he : 2*(((raw p).2.2-1)/2) +
          (1 + (((if q%3=2 then (raw p).1 else 0) + (if r%3=2 then (raw p).2.1 else 0))%2)) =
        (raw p).2.2 := by omega
      rw [he, ← hfact]
      omega
    have hinj : Set.InjOn key ↑L := by
      intro p hp u hu he
      have h1 := hkey p hp
      have h2 := hkey u hu
      rw [he,h2] at h1
      exact h1.symm
    let T := L.image key
    let f (t : ℕ×ℕ×ℕ) := 1-(potential (candidate q r t))⁻¹
    intro b
    let C := window b
    let h (t : ℕ×ℕ×ℕ) := pointCap q (if b=1 then 0 else r) t
    have hST : ∀ t ∈ T∪C, 0 < t.1+t.2.1 := by
      intro t ht
      rcases Finset.mem_union.mp ht with ht|ht
      · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
        exact (hraw p hp).1
      · exact (Finset.mem_filter.mp ht).2
    have hf : ∀ t ∈ T, f t ≤ geometricMass q r t := by
      intro t ht
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
      unfold f
      rw [hkey p hp]
      exact (defect_le (hL p hp).2.1).trans (mass_ge hq hr (hkey p hp))
    have hh : ∀ t ∈ C, 0 ≤ h t := by
      intro t ht
      unfold h pointCap
      split_ifs <;> (norm_num <;> positivity)
    have hfc : ∀ t ∈ T, t ∈ C → f t ≤ h t := by
      intro t ht hc
      obtain ⟨p,hp,ht⟩ := Finset.mem_image.mp ht
      have hh := hL p hp
      have hcand : candidate q r t=p := by rw [← ht]; exact hkey p hp
      unfold f h
      rw [hcand]
      by_cases hb : b=1
      · simp only [hb, if_true]
        have ht0 : t.2.1=0 := by
          have hmem := (Finset.mem_filter.mp hc).1
          have hi := (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).1
          have hh := Finset.mem_range.mp hi
          omega
        have hrc : candidate q 0 t=p := by
          simpa [candidate, oddIndex, ht0] using hcand
        exact cap_of_valid_candidate hh.1 hh.2.1 hh.2.2.2.1 (by have := hh.2.1; omega) hrc
      · simp only [hb, if_false]
        exact cap_of_valid_candidate hh.1 hh.2.1 hh.2.2.2.1 hh.2.2.2.2.1 hcand
    have hqQ : (1:ℚ) < q := by exact_mod_cast (show 1 < q by omega)
    have hrQ : (1:ℚ) < r := by exact_mod_cast (show 1 < r by omega)
    have hnq : (1:ℚ)/(q:ℚ) < 1 := (div_lt_one (by linarith)).2 hqQ
    have hnr : (1:ℚ)/(r:ℚ) < 1 := (div_lt_one (by linarith)).2 hrQ
    have hborn := subtract_window T C (a:=1/(q:ℚ)) (b:=1/(r:ℚ)) (c:=1/4)
      (by positivity) (by positivity) (by norm_num) hnq hnr (by norm_num)
      hST f h hf hh hfc
    have e1 : 1 / (1-1/(q:ℚ)) = (q:ℚ)/(q-1) := by
      have hq0 : (q:ℚ) ≠ 0 := by linarith
      have hq1 : 1-1/(q:ℚ) ≠ 0 := by linarith
      have hq2 : (q:ℚ)-1 ≠ 0 := by linarith
      field_simp [hq0,hq1,hq2]
    have e2 : 1 / (1-1/(r:ℚ)) = (r:ℚ)/(r-1) := by
      have hr0 : (r:ℚ) ≠ 0 := by linarith
      have hr1 : 1-1/(r:ℚ) ≠ 0 := by linarith
      have hr2 : (r:ℚ)-1 ≠ 0 := by linarith
      field_simp [hr0,hr1,hr2]
    rw [e1,e2,show 1 / (1-(1/4:ℚ))=4/3 by norm_num, mul_comm _ (4/3:ℚ)] at hborn
    have hEq : (∑ t ∈ T, f t) = ∑ p ∈ L, (1-(potential p)⁻¹) := by
      rw [show T=L.image key by rfl, Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro p hp
      dsimp only [f]
      rw [hkey p hp]
    rw [hEq] at hborn
    exact hborn

  have odd_of_class {p : ℕ} (hp : p%6=1) : Odd p :=
    Nat.odd_iff.mpr (by omega)

  have neq_mod_three_zero {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) : p%3 ≠ 0 := by
    intro h
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega

  have ratio_anti {m r : ℕ} (hm : 2 ≤ m) (hr : m ≤ r) :
      (r:ℚ)/(r-1) ≤ (m:ℚ)/(m-1) := by
    have hmQ : (2:ℚ) ≤ m := by exact_mod_cast hm
    have hrQ : (m:ℚ) ≤ r := by exact_mod_cast hr
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

  have one_window_mono {q r : ℕ} (hq : 7 ≤ q) (hr : 37 ≤ r) :
      upperDefect q r 1 ≤ upperDefect q 37 1 := by
    have hs : (∑ t ∈ window 1, (geometricMass q r t - pointCap q 0 t)) =
        ∑ t ∈ window 1, (geometricMass q 37 t - pointCap q 0 t) := by
      apply Finset.sum_congr rfl
      intro t ht
      have hprod := (Finset.mem_filter.mp ht).1
      have h1 := (Finset.mem_product.mp (Finset.mem_product.mp hprod).2).1
      have hz : t.2.1=0 := by
        have := Finset.mem_range.mp h1
        omega
      simp [geometricMass,hz]
    have hqQ : (7:ℚ) ≤ q := by exact_mod_cast hq
    have hp : (0:ℚ) ≤ (q:ℚ)/(q-1) := div_nonneg (by linarith) (by linarith)
    have hh := mul_le_mul_of_nonneg_left (ratio_anti (by decide : 2 ≤ 37) hr) hp
    unfold upperDefect
    simp only [if_true]
    rw [hs]
    linarith

  have ordinary_cap {P : Finset ℕ} {q r b : ℕ} {D : ℚ}
      (hq : q.Prime) (hr : r.Prime) (hq7 : 7 ≤ q) (hr7 : 7 ≤ r) (hne : q ≠ r)
      (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ p%6=1)
      (hqP : q ∉ P) (hrP : r ∉ P)
      (uni : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, c ∣ a+1 → c ∣ b+1 → a = b)
      (support : ∀ p ∈ P, ∀ s : ℕ, s.Prime → s ∣ p+1 → s=2 ∨ s=q ∨ s=r ∨ s ∈ P)
      (hD : upperDefect q r b ≤ D) (hD' : D < 1) :
      (∏ p ∈ P, (1+1/(p:ℚ))) ≤ (if q=7 ∨ r=7 then lightPure else fullPure)/(1-D) := by
    classical
    let L := leaves P
    let test (p : ℕ) := ∃ k : ℕ, p+1=2^k
    let P₀ := L.filter test
    let P₁ := L.filter fun p => ¬test p
    have hPL (p) (hp : p ∈ L) : p ∈ P := (Finset.mem_filter.mp hp).1
    have hPL0 (p) (hp : p ∈ P₀) : p ∈ P := hPL p (Finset.mem_filter.mp hp).1
    have hPL1 (p) (hp : p ∈ P₁) : p ∈ P := hPL p (Finset.mem_filter.mp hp).1
    have h₀ := pure_product (L:=P₀) (fun p hp =>
      ⟨(hP p (hPL0 p hp)).2.1,(hP p (hPL0 p hp)).1,(Finset.mem_filter.mp hp).2⟩)
    have h₀cap : (∏ p ∈ P₀,potential p) ≤ if q=7 ∨ r=7 then lightPure else fullPure := by
      split_ifs with h7
      · apply h₀.2
        intro hp
        rcases h7 with h|h
        · apply hqP
          rw [h]
          exact hPL0 7 hp
        · apply hrP
          rw [h]
          exact hPL0 7 hp
      · exact h₀.1
    have h₁ := mixed_defect (L:=P₁) hq7 hr7 (neq_mod_three_zero hq hq7)
      (neq_mod_three_zero hr hr7) (fun p hp => by
        have hPP := hPL1 p hp
        have hh := hP p hPP
        obtain ⟨k,i,j,hk,he⟩ := leaf_factorization (Finset.mem_filter.mp hp).1 hq7 hr7
          hne (odd_of_class hh.2.2) (support p hPP)
        have hnon : 0 < i+j := by
          by_contra! h
          have hi : i=0 := by omega
          have hj : j=0 := by omega
          exact (Finset.mem_filter.mp hp).2 ⟨k,by simpa [hi,hj] using he⟩
        refine ⟨hh.1,hh.2.1,by have := hh.2.2; omega,?_,?_,i,j,k,hnon,hk,he⟩
        · intro h
          exact hqP (h ▸ hPP)
        · intro h
          exact hrP (h ▸ hPP)) b
    have h₁cap : (∏ p ∈ P₁,potential p) ≤ (1-D)⁻¹ :=
      defect_product (fun p hp => one_le_potential (hP p (hPL1 p hp)).2.1)
        (h₁.trans hD) hD'
    have h₁pos : 0 ≤ ∏ p ∈ P₁,potential p :=
      Finset.prod_nonneg (fun p hp => le_trans (by norm_num)
        (one_le_potential (hP p (hPL1 p hp)).2.1))
    have hCpos : 0 ≤ (if q=7 ∨ r=7 then lightPure else fullPure) := by
      split_ifs <;> norm_num [lightPure, fullPure]
    have hw := forest_bound hP uni
    have he : (∏ p ∈ L,potential p) = (∏ p ∈ P₀,potential p)*(∏ p ∈ P₁,potential p) :=
      (Finset.prod_filter_mul_prod_filter_not L test potential).symm
    rw [show leaves P = L by rfl, he] at hw
    apply hw.trans
    rw [div_eq_mul_inv]
    exact mul_le_mul h₀cap h₁cap h₁pos hCpos

  have power_weight_anti {a b i j : ℕ} (ha : 0 < a) (hb : a ≤ b) (hij : i ≤ j) :
      1+1/(b:ℚ)^j ≤ 1+1/(a:ℚ)^i := by
    have hp : (a:ℚ)^i ≤ (b:ℚ)^j := by
      exact_mod_cast (Nat.pow_le_pow_left hb i).trans
        (Nat.pow_le_pow_right (ha.trans_le hb) hij)
    have hpos : (0:ℚ) < (a:ℚ)^i := by
      have h : (0:ℚ) < a := by exact_mod_cast ha
      positivity
    exact add_le_add_right (one_div_le_one_div_of_le hpos hp) _

  have no_two_repeats_without_five {a e f q r : ℕ} {P : Finset ℕ}
      (ha : 64 ≤ a) (he : 5 ≤ e) (hf : 2 ≤ f)
      (hq : q.Prime) (hr : r.Prime) (hq7 : 7 ≤ q) (hr7 : 7 ≤ r) (hne : q ≠ r)
      (hq3 : q%3=2) (hq9 : q%9 ≠ 8)
      (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ p%6=1)
      (hqP : q ∉ P) (hrP : r ∉ P)
      (uni : ∀ x ∈ P, ∀ y ∈ P, ∀ c ∈ P, c ∣ x+1 → c ∣ y+1 → x = y)
      (support : ∀ p ∈ P, ∀ s : ℕ, s.Prime → s ∣ p+1 → s=2 ∨ s=q ∨ s=r ∨ s ∈ P)
      (bal : (4/3 : ℚ)*(1+1/(2:ℚ)^a)*(1+1/(q:ℚ)^e)*(1+1/(r:ℚ)^f) *
        (∏ p ∈ P, (1+1/(p:ℚ))) = 2) : False := by
    have htw := power_weight_anti (by decide : 0 < 2) (le_refl 2) ha
    have he2 : 2 ≤ e := by omega
    have compare {x y u v X Y E F : ℕ} {C : ℚ}
        (hx : 1+1/(x:ℚ)^u ≤ 1+1/(X:ℚ)^E)
        (hy : 1+1/(y:ℚ)^v ≤ 1+1/(Y:ℚ)^F)
        (hC : (∏ p ∈ P, (1+1/(p:ℚ))) ≤ C) :
        (4/3 : ℚ)*(1+1/(2:ℚ)^a)*(1+1/(x:ℚ)^u)*(1+1/(y:ℚ)^v) *
            (∏ p ∈ P, (1+1/(p:ℚ))) ≤
          (4/3 : ℚ)*(1+1/2^64)*(1+1/(X:ℚ)^E)*(1+1/(Y:ℚ)^F)*C := by
      have H0 := mul_le_mul_of_nonneg_left htw (by norm_num : (0:ℚ) ≤ 4/3)
      have H1 := mul_le_mul H0 hx (by positivity : (0:ℚ) ≤ 1+1/(x:ℚ)^u)
        (by positivity : (0:ℚ) ≤ (4/3)*(1+1/(2:ℚ)^64))
      have H2 := mul_le_mul H1 hy (by positivity : (0:ℚ) ≤ 1+1/(y:ℚ)^v)
        (by positivity : (0:ℚ) ≤ (4/3)*(1+1/(2:ℚ)^64)*(1+1/(X:ℚ)^E))
      exact mul_le_mul H2 hC (Finset.prod_nonneg (fun _ _ => by positivity)) (by positivity)

    have lopsided {x y u v : ℕ}
        (hx : x.Prime) (hy : y.Prime) (hx7 : 7 ≤ x) (hy37 : 37 ≤ y) (hx29 : x < 29)
        (hxy : x ≠ y) (hu : 2 ≤ u) (hv : 2 ≤ v)
        (hxP : x ∉ P) (hyP : y ∉ P)
        (hs : ∀ p ∈ P, ∀ s : ℕ, s.Prime → s ∣ p+1 → s=2 ∨ s=x ∨ s=y ∨ s ∈ P)
        (hb : (4/3 : ℚ)*(1+1/(2:ℚ)^a)*(1+1/(x:ℚ)^u)*(1+1/(y:ℚ)^v) *
          (∏ p ∈ P, (1+1/(p:ℚ))) = 2) : False := by
      have hxlist : x ∈ ({7,11,13,17,19,23}:Finset ℕ) := by
        interval_cases x <;> norm_num at hx <;> norm_num
      obtain ⟨hD,hcap⟩ := single_small x hxlist
      have hy7 : 7 ≤ y := by omega
      have hcap' := ordinary_cap hx hy hx7 hy7 hxy hP hxP hyP uni hs
        (one_window_mono hx7 hy37) hD
      have hxw := power_weight_anti (show 0 < x by omega) (le_refl x) hu
      have hyw := power_weight_anti (by decide : 0 < 37) hy37 hv
      have hEq : (if x=7 ∨ y=7 then lightPure else fullPure) =
          (if x=7 ∨ 37=7 then lightPure else fullPure) := by
        have hne : y ≠ 7 := by omega
        simp [hne]
      rw [hEq] at hcap'
      have hfinal : (4/3 : ℚ)*(1+1/(2:ℚ)^a)*(1+1/(x:ℚ)^u)*(1+1/(y:ℚ)^v) *
          (∏ p ∈ P, (1+1/(p:ℚ))) ≤ capRatio x 37 1 2 := by
        unfold capRatio
        calc
          _ ≤ (4/3 : ℚ)*(1+1/2^64)*(1+1/(x:ℚ)^2)*(1+1/37^2) *
                ((if x=7 ∨ (37:ℕ)=7 then lightPure else fullPure) /
                  (1-upperDefect x 37 1)) := compare hxw hyw hcap'
          _ = _ := by ring
      rw [hb] at hfinal
      exact (not_lt_of_ge hfinal hcap).elim
    by_cases hbig : 29 ≤ q ∧ 29 ≤ r
    · have D : upperDefect q r 0 ≤ 19/196 := by
        have hqr : (29:ℚ) ≤ q := by exact_mod_cast hbig.1
        have hrr : (29:ℚ) ≤ r := by exact_mod_cast hbig.2
        have hQ := ratio_anti (by decide : 2 ≤ 29) hbig.1
        have hR := ratio_anti (by decide : 2 ≤ 29) hbig.2
        have hh := mul_le_mul hQ hR (show (0:ℚ) ≤ (r:ℚ)/(r-1) from div_nonneg (by linarith) (by linarith)) (by norm_num : (0:ℚ) ≤ (29:ℚ)/((29:ℚ)-1))
        norm_num [upperDefect,window] at hh ⊢
        linarith
      have hc := ordinary_cap hq hr hq7 hr7 hne hP hqP hrP uni support D (by norm_num)
      have hqne : q ≠ 7 := by omega
      have hrne : r ≠ 7 := by omega
      rw [if_neg (by simp [hqne,hrne])] at hc
      have hqw := power_weight_anti (by decide : 0 < 29) hbig.1 he
      have hrw := power_weight_anti (by decide : 0 < 29) hbig.2 hf
      have hfinal : (4/3 : ℚ)*(1+1/(2:ℚ)^a)*(1+1/(q:ℚ)^e)*(1+1/(r:ℚ)^f) *
          (∏ p ∈ P, (1+1/(p:ℚ))) ≤ (4/3 : ℚ)*(1+1/2^64)*(1+1/29^5)*(1+1/29^2)*(fullPure/(1-19/196)) := by
        exact compare hqw hrw hc
      rw [bal] at hfinal
      norm_num [fullPure, lightPure] at hfinal
    by_cases hsmall : q < 37 ∧ r < 37
    · have hqL : q ∈ ({11,23,29}:Finset ℕ) := by
        have := hsmall.1
        interval_cases q <;> norm_num at hq <;> norm_num at hq3 <;> norm_num at hq9 <;> norm_num
      have hrL : r ∈ ({7,11,13,17,19,23,29,31}:Finset ℕ) := by
        have := hsmall.2
        interval_cases r <;> norm_num at hr <;> norm_num
      obtain ⟨hD,hc⟩ := small_pairs q hqL r hrL hne (by omega)
      have hs := ordinary_cap hq hr hq7 hr7 hne hP hqP hrP uni support le_rfl hD
      have hqw := power_weight_anti (show 0 < q by omega) (le_refl q) he
      have hrw := power_weight_anti (show 0 < r by omega) (le_rfl : r ≤ r) hf
      have hfinal : (4/3 : ℚ)*(1+1/(2:ℚ)^a)*(1+1/(q:ℚ)^e)*(1+1/(r:ℚ)^f) *
          (∏ p ∈ P, (1+1/(p:ℚ))) ≤ capRatio q r 3 5 := by
        unfold capRatio
        calc
          _ ≤ (4/3 : ℚ)*(1+1/2^64)*(1+1/(q:ℚ)^5)*(1+1/(r:ℚ)^2) *
              ((if q=7 ∨ r=7 then lightPure else fullPure)/(1-upperDefect q r 3)) := compare hqw hrw hs
          _ = _ := by ring
      rw [bal] at hfinal
      exact not_lt_of_ge hfinal hc
    by_cases hr37 : 37 ≤ r
    · exact lopsided hq hr hq7 hr37 (by omega) hne he2 hf hqP hrP support bal
    · have hbal' : (4/3 : ℚ)*(1+1/(2:ℚ)^a)*(1+1/(r:ℚ)^f)*(1+1/(q:ℚ)^e) *
          (∏ p ∈ P, (1+1/(p:ℚ))) = 2 := by
        linear_combination bal
      exact lopsided hr hq hr7 (by omega) (by omega) hne.symm hf he2 hrP hqP
        (fun p hp s hsp hd => by have := support p hp s hsp hd; tauto) hbal'

  have full_weight_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
      (∏ p ∈ n.primeFactors,(1+1/(p:ℚ)^n.factorization p)) = 2 := by
    have h0 := hn.2.ne'
    have hE : ((∏ p ∈ n.primeFactors,(1+p^n.factorization p) : ℕ):ℚ)=2*(n:ℚ) := by
      exact_mod_cast (prod_eq_two_mul hn)
    have hN : ((∏ p ∈ n.primeFactors,p^n.factorization p : ℕ):ℚ)=(n:ℚ) := by
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization h0).symm
    push_cast at hE hN
    have hP {p : ℕ} (hp : p ∈ n.primeFactors) : ((p:ℚ)^n.factorization p) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
    calc
      _ = ∏ p ∈ n.primeFactors, ((1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p) :=
        Finset.prod_congr rfl fun p hp => by rw [add_div,div_self (hP hp),add_comm]
      _ = (∏ p ∈ n.primeFactors,(1+(p:ℚ)^n.factorization p)) /
          ∏ p ∈ n.primeFactors,(p:ℚ)^n.factorization p := by rw [Finset.prod_div_distrib]
      _ = 2 := by rw [hE,hN,mul_div_assoc,div_self (Nat.cast_ne_zero.mpr h0),mul_one]

  intro n q S hn ha hS hc hthree hqF q2 hq3 hq9 hqe honly h5
  have h0 := hn.2.ne'
  have qp := Nat.prime_of_mem_primeFactors hqF
  have hfact2 : 64 ≤ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact ha
  have h2F : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (by omega),h0⟩
  have h3F : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),h0⟩
  have q3 : q ≠ 3 := by omega
  have qS : q ∈ S := (hS q).2 ⟨qp,q2,(qp.pow_dvd_iff_le_factorization h0).2 (by omega)⟩
  have hcard : (S.erase q).card=1 := by rw [Finset.card_erase_of_mem qS,hc]
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp hcard
  have rE : r ∈ S.erase q := by rw [hr]; simp
  have ⟨rq,rS⟩ := Finset.mem_erase.mp rE
  have hSr : S = {q,r} := by rw [← hr, Finset.insert_erase qS]
  have ⟨rp,r2,hrd⟩ := (hS r).1 rS
  have hre := (rp.pow_dvd_iff_le_factorization h0).1 hrd
  have r3 : r ≠ 3 := by intro h; rw [h] at hre; omega
  have rF : r ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨rp,Nat.dvd_of_factorization_pos (by omega),h0⟩
  have q5 : q ≠ 5 := fun h => h5 (h ▸ qS)
  have r5 : r ≠ 5 := fun h => h5 (h ▸ rS)
  have hq7 : 7 ≤ q := by by_contra! h; interval_cases q <;> norm_num at qp <;> norm_num at q2 <;> norm_num at q3 <;> norm_num at q5
  have hr7 : 7 ≤ r := by by_contra! h; interval_cases r <;> norm_num at rp <;> norm_num at r2 <;> norm_num at r3 <;> norm_num at r5
  let P := (((n.primeFactors.erase 2).erase 3).erase q).erase r
  have hP (p : ℕ) (hp : p ∈ P) :
      p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ q ∧ p ≠ r := by
    simp only [P,Finset.mem_erase] at hp
    tauto
  have hSimple (p : ℕ) (hp : p ∈ P) : n.factorization p=1 := by
    have hpF := (hP p hp).1
    have hpos := (Nat.prime_of_mem_primeFactors hpF).factorization_pos_of_dvd h0
      (Nat.dvd_of_mem_primeFactors hpF)
    by_contra! h
    have hpow : p^2 ∣ n :=
      ((Nat.prime_of_mem_primeFactors hpF).pow_dvd_iff_le_factorization h0).2 (by omega)
    have hpS := (hS p).2 ⟨Nat.prime_of_mem_primeFactors hpF,(hP p hp).2.1,hpow⟩
    rw [hSr] at hpS
    simp [(hP p hp).2.2.2.1,(hP p hp).2.2.2.2] at hpS
  have hPclass (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 5 ≤ p ∧ p%6=1 := by
    have hpF := (hP p hp).1
    have pp := Nat.prime_of_mem_primeFactors hpF
    have hp2 := (hP p hp).2.1
    have hp3 := (hP p hp).2.2.1
    have hpq := (hP p hp).2.2.2.1
    have hpl := pp.two_le
    have hp5 : 5 ≤ p := by by_contra! h; interval_cases p <;> norm_num at pp <;> norm_num at hp2 <;> norm_num at hp3
    have hn3 : p%3 ≠ 0 := by
      intro h
      exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).1 (Nat.dvd_of_mod_eq_zero h)).symm
    have hn2 : p%3 ≠ 2 := by
      intro h
      exact hpq (honly p hpF h (by rw [hSimple p hp]))
    have ho := Nat.odd_iff.mp (pp.odd_of_ne_two hp2)
    exact ⟨pp,hp5,by omega⟩
  have prime_dvd_n {p : ℕ} (pp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2*n) : p ∣ n :=
    (pp.dvd_mul.mp hd).resolve_left (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 h))
  have unicity (a) (ha : a ∈ P) (b) (hb : b ∈ P) (c) (hc : c ∈ P)
      (hca : c ∣ a+1) (hcb : c ∣ b+1) : a=b := by
    by_contra! hne
    have hsub : ({a,b}:Finset ℕ) ⊆ n.primeFactors := by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with he|he
      · rw [he]; exact (hP a ha).1
      · rw [he]; exact (hP b hb).1
    have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) hsub
    rw [Finset.prod_pair hne,hSimple a ha,hSimple b hb,pow_one,pow_one,prod_eq_two_mul hn] at hprod
    have hd : c^2 ∣ 2*n := by
      rw [pow_two]
      exact (mul_dvd_mul (by simpa only [Nat.add_comm] using hca)
        (by simpa only [Nat.add_comm] using hcb)).trans hprod
    have cop := ((Nat.coprime_primes (hPclass c hc).1 Nat.prime_two).2 (hP c hc).2.1).pow_left 2
    have hs := cop.dvd_of_dvd_mul_left hd
    have h := ((hPclass c hc).1.pow_dvd_iff_le_factorization h0).1 hs
    rw [hSimple c hc] at h
    omega
  have support (p) (hp : p ∈ P) (s : ℕ) (sp : s.Prime) (hd : s ∣ p+1) :
      s=2 ∨ s=q ∨ s=r ∨ s ∈ P := by
    by_cases h2 : s=2
    · exact Or.inl h2
    by_cases hq : s=q
    · exact Or.inr (Or.inl hq)
    by_cases hr : s=r
    · exact Or.inr (Or.inr (Or.inl hr))
    have h3 : s ≠ 3 := by
      intro e
      rw [e] at hd
      have := (hPclass p hp).2.2
      omega
    have hsrc : s ∣ 2*n := by
      rw [← prod_eq_two_mul hn]
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem (fun z => 1+z^n.factorization z) (hP p hp).1)
      simpa [hSimple p hp,Nat.add_comm] using hd
    have hs : s ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨sp,prime_dvd_n sp h2 hsrc,h0⟩
    exact Or.inr (Or.inr (Or.inr (by simp [P,hs,h2,h3,hq,hr])))
  have hpartition : n.primeFactors=insert 2 (insert 3 (insert q (insert r P))) := by
    ext p
    simp only [P,Finset.mem_insert,Finset.mem_erase]
    by_cases hp2 : p=2
    · subst p; simp [h2F]
    by_cases hp3 : p=3
    · subst p; simp [h3F]
    by_cases hpq : p=q
    · subst p; simp [hqF]
    by_cases hpr : p=r
    · subst p; simp [rF]
    simp [hp2,hp3,hpq,hpr]
  have hprod : (∏ p ∈ P,(1+1/(p:ℚ)^n.factorization p)) =
      ∏ p ∈ P,(1+1/(p:ℚ)) :=
    Finset.prod_congr rfl fun p hp => by rw [hSimple p hp,pow_one]
  have hbal := full_weight_eq hn
  rw [hpartition] at hbal
  have n2P : 2 ∉ P := fun hp => (hP 2 hp).2.1 rfl
  have n3P : 3 ∉ P := fun hp => (hP 3 hp).2.2.1 rfl
  have nqP : q ∉ P := fun hp => (hP q hp).2.2.2.1 rfl
  have nrP : r ∉ P := fun hp => (hP r hp).2.2.2.2 rfl
  have hp₂ : 2 ∉ insert 3 (insert q (insert r P)) := by simp [q2.symm,r2.symm,n2P]
  have hp₃ : 3 ∉ insert q (insert r P) := by simp [q3.symm,r3.symm,n3P]
  have hpq : q ∉ insert r P := by simp [rq.symm,nqP]
  rw [Finset.prod_insert hp₂, Finset.prod_insert hp₃, Finset.prod_insert hpq,
    Finset.prod_insert nrP,hthree,pow_one,hprod] at hbal
  apply no_two_repeats_without_five hfact2 hqe hre qp rp hq7 hr7 rq.symm hq3 hq9
    hPclass nqP nrP unicity support
  linear_combination hbal

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → S.card = 2 →
    64 ≤ padicValNat 2 n → 
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q = 5 ∧ q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧ 5 ≤ n.factorization q ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      (∀ d : ℕ, d.Prime → d ∣ n.factorization q → d % 3 = 2 →
        ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ d) ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∀ r ∈ S, r ≠ q → ∀ d j : ℕ, d.Prime → d % 3 = 2 →
        d ^ (j+1) ∣ n.factorization q →
        (r = d ∨ (orderOf (-(q : ZMod r)) = d ^ (j+1) ∧ d ^ (j+1) ∣ r-1)))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    ¬ (∃ k ∈ ({14, 26, 34, 50, 74} : Finset ℕ), padicValNat 2 n % (2*k) = k) →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → S.card = 2 →
    64 ≤ padicValNat 2 n → 5 ∈ S →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q ≠ 5 ∧ q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧ 5 ≤ n.factorization q ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      (∀ d : ℕ, d.Prime → d ∣ n.factorization q → d % 3 = 2 →
        ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ d) ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∀ r ∈ S, r ≠ q → ∀ d j : ℕ, d.Prime → d % 3 = 2 →
        d ^ (j+1) ∣ n.factorization q →
        (r = d ∨ (orderOf (-(q : ZMod r)) = d ^ (j+1) ∧ d ^ (j+1) ∣ r-1)))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    ¬ (∃ k ∈ ({14, 26, 34, 50, 74} : Finset ℕ), padicValNat 2 n % (2*k) = k) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R3_H1_R1.H2 := by
  rintro ⟨A₁, h₁⟩ ⟨A₂, h₂⟩
  refine ⟨max 64 (max A₁ A₂), ?_⟩
  intro n hn S hS hc hbad hthree hEven hw hsrc hclass
  by_cases h64 : 64 ≤ padicValNat 2 n
  · obtain ⟨q, hq, hq3, hOdd, hq9, hMod, hge, hP6, hD, hUnique, hRest⟩ := hw
    have h5 : 5 ∈ S := by
      by_contra hn5
      exact actual_no_five hn h64 hS hc hthree hq (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1.q_ne_two hEven hOdd)
        hq3 hq9 hge hUnique hn5
    by_cases hq5 : q = 5
    · have h := h₁ n hn S hS hc h64 hbad hthree hEven
        ⟨q,hq,hq5,hq3,hOdd,hq9,hMod,hge,hP6,hD,hUnique,hRest⟩ hsrc hclass
      exact h.trans ((le_max_left A₁ A₂).trans (le_max_right 64 _))
    · have h := h₂ n hn S hS hc h64 h5 hbad hthree hEven
        ⟨q,hq,hq5,hq3,hOdd,hq9,hMod,hge,hP6,hD,hUnique,hRest⟩ hsrc hclass
      exact h.trans ((le_max_right A₁ A₂).trans (le_max_right 64 _))
  · exact (show padicValNat 2 n ≤ 64 by omega).trans (le_max_left _ _)


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R3_H1_R1_H2_R1
