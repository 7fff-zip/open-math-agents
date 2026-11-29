import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3

-- Reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H3.R3.H3.R2 of step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H3.R3.H3
-- Credit: @Pixelstorm44

/-!
# Runs passing the simple-prime-factor digit test

The open distributional input asks for positive upper density of runs of
each fixed length. Every prime occurring exactly once in a member of the
run must see one large digit in its cofactor. The other input is a
single-integer, finite-prime density-zero estimate. For a fixed prime it
follows on paper by truncating the valuation, then counting base-p words
with fewer than that many large digits. The large-square tail is bounded
here by telescoping over integer square divisors.

A run of length (k!)^(k+1) + k + 1 contains a window ending immediately
before a multiple of (k!)^(k+1). Removing all translates of the rare
exceptions leaves such an endpoint with the required cofactor digit counts.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R2

open Finset

/-- For every fixed length, intervals passing the simple-factor test occur
with positive upper density. There is no prescribed residue class. -/
def H1 : Prop :=
  ∀ W : ℕ, 0 < W → ∃ D : ℕ, 0 < D ∧ ∀ B : ℕ, ∃ X ≥ B,
    ∃ s : Finset ℕ, s ⊆ Icc W X ∧ X ≤ D*s.card ∧
      ∀ e ∈ s, ∀ j < W, ∀ p : ℕ, p.Prime → p ∣ e-j → ¬p^2 ∣ e-j →
        0 < ((Ico 1 (Nat.log p ((e-j)/p) + 2)).filter
          fun t => p ≤ 2*((((e-j)/p)/p^(t-1))%p)).card

/-- Zero density of the repeated-factor digit exceptions for any fixed
finite range of primes. This estimate concerns a single integer at a time. -/
def H2 : Prop :=
  ∀ P A : ℕ, 0 < A → ∃ B : ℕ, ∀ X ≥ B,
    ∃ b : Finset ℕ, A*b.card ≤ X ∧
      ∀ m : ℕ, 0 < m → m ≤ X → ∀ p : ℕ, p.Prime → p ≤ P → p^2 ∣ m →
        ((Ico 1 (Nat.log p (m/p^padicValNat p m) + 2)).filter
          fun t => p ≤ 2*(((m/p^padicValNat p m)/p^(t-1))%p)).card < padicValNat p m → m ∈ b

/-- The quotient intervals telescope without a rounding error. -/
lemma square_step (X d : ℕ) (hd : 0 < d) :
    X/(d+1)^2 + X/(d+1) ≤ X/d := by
  let a := X/(d+1)
  let b := X/(d+1)^2
  have hb : b = a/(d+1) := by simp [a,b,pow_two,Nat.div_div_eq_div_mul]
  have hb' : b*(d+1) ≤ a := hb ▸ Nat.div_mul_le_self _ _
  have ha : a*(d+1) ≤ X := Nat.div_mul_le_self _ _
  apply (Nat.le_div_iff_mul_le hd).2
  change (b+a)*d ≤ X
  nlinarith

private lemma square_tail_aux (X P : ℕ) (hP : 0 < P) (j : ℕ) :
    ∃ b : Finset ℕ, b.card + X/(P+j) ≤ X/P ∧
      ∀ m : ℕ, 0 < m → m ≤ X → ∀ d : ℕ, P < d → d ≤ P+j → d^2 ∣ m → m ∈ b := by
  classical
  induction j with
  | zero => exact ⟨∅, by simp, by intro m hm hX d hd hq; omega⟩
  | succ j ih =>
    obtain ⟨b,hcard,hmem⟩ := ih
    let d := P+j+1
    let c := (Icc 1 (X/d^2)).image fun r => d^2*r
    have hc : c.card ≤ X/d^2 := card_image_le.trans (by simp [Nat.card_Icc])
    have hstep := square_step X (P+j) (by omega)
    refine ⟨b ∪ c, ?_, ?_⟩
    · have hu := card_union_le b c
      change _ + X/d ≤ _
      change X/d^2 + X/d ≤ X/(P+j) at hstep
      omega
    · intro m hm hX e he he' hdvd
      by_cases h : e ≤ P+j
      · exact mem_union_left _ (hmem m hm hX e he h hdvd)
      · have hed : e = d := by dsimp [d]; omega
        subst e
        obtain ⟨r,hr⟩ := hdvd
        apply mem_union_right
        apply mem_image.mpr
        refine ⟨r,mem_Icc.mpr ⟨?_,?_⟩,hr.symm⟩
        · by_contra! hz
          have : r = 0 := by omega
          simp [this] at hr
          omega
        · apply (Nat.le_div_iff_mul_le (by dsimp [d]; positivity : 0 < d^2)).2
          simpa [hr,Nat.mul_comm] using hX

private lemma square_tail (X P : ℕ) (hP : 0 < P) :
    ∃ b : Finset ℕ, P*b.card ≤ X ∧
      ∀ m : ℕ, 0 < m → m ≤ X → ∀ d : ℕ, P < d → d^2 ∣ m → m ∈ b := by
  obtain ⟨b,hb,hmem⟩ := square_tail_aux X P hP X
  refine ⟨b,?_,?_⟩
  · rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hP).1 ((Nat.le_add_right b.card _).trans hb)
  · intro m hm hX d hd hdvd
    have hdm := Nat.le_of_dvd hm ((dvd_pow_self d (by decide : 2 ≠ 0)).trans hdvd)
    exact hmem m hm hX d hd (by omega) hdvd

/-- Adding an offset smaller than the prime leaves the shifted cofactor
digits intact above the valuation of the multiple. -/
lemma shift_high {p m i : ℕ} (hp : p.Prime) (hm : 0 < m) (hd : p ∣ m)
    (hi : i < p) : ((Ico 1 (Nat.log p (m/p^padicValNat p m) + 2)).filter
          fun t => p ≤ 2*(((m/p^padicValNat p m)/p^(t-1))%p)).card ≤ ((Ico 1 (Nat.log p (m+i) + 2)).filter
          fun t => p ≤ 2*(((m+i)/p^(t-1))%p)).card := by
  let a := padicValNat p m
  let : Fact p.Prime := ⟨hp⟩
  have ha : 1 ≤ a := Nat.pos_of_ne_zero ((dvd_iff_padicValNat_ne_zero hm.ne').mp hd)
  have hi' : i < p^a :=
    hi.trans_le (by simpa using Nat.pow_le_pow_right hp.pos ha)
  have hm' : p^a * (m/p^a) = m := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hdiv : (m+i)/p^a = m/p^a := by
    conv_lhs => rw [← hm']
    rw [Nat.mul_add_div (pow_pos hp.pos _), Nat.div_eq_of_lt hi', Nat.add_zero]
  apply card_le_card_of_injOn (fun j : ℕ => j+a)
  · intro j hj
    obtain ⟨hr,hh⟩ := mem_filter.mp hj
    have hj1 := (mem_Ico.mp hr).1
    have hexp : j+a-1 = a+(j-1) := by omega
    have hshift : (m+i)/p^(j+a-1) = (m/p^a)/p^(j-1) := by
      rw [hexp,pow_add,← Nat.div_div_eq_div_mul,hdiv]
    have hhigh : p ≤ 2*(((m+i)/p^(j+a-1))%p) := by
      rw [hshift]
      exact hh
    have hle : p^(j+a-1) ≤ m+i := by
      by_contra! h
      rw [Nat.div_eq_of_lt h] at hhigh
      simp at hhigh
      have := hp.pos
      omega
    have hlog := Nat.le_log_of_pow_le hp.one_lt hle
    have hrange : j+a ∈ Ico 1 (Nat.log p (m+i)+2) :=
      mem_Ico.mpr ⟨by omega,by omega⟩
    exact mem_filter.mpr ⟨hrange,hhigh⟩
  · intro x _ y _ h
    exact Nat.add_right_cancel h

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3.H3 := by
  classical
  intro h1 h2 k hk
  let M := k.factorial^(k+1)
  have hM : 0 < M := pow_pos (Nat.factorial_pos _) _
  let W := M+k+1
  have hW : 0 < W := by dsimp [W]; omega
  obtain ⟨D,hD,hfreq⟩ := h1 W hW
  let P := 3*(D*W)
  have hP : 0 < P := by dsimp [P]; positivity
  obtain ⟨B,hrare⟩ := h2 P P hP
  obtain ⟨X,hX,s,hs,hsize,hpass⟩ := hfreq (B+1)
  obtain ⟨b,hb,hbad⟩ := hrare X (by omega)
  obtain ⟨c,hc,hsq⟩ := square_tail X P hP
  let bad := ((range W) ×ˢ (b ∪ c)).image fun z : ℕ × ℕ => z.1+z.2
  have hcard : bad.card ≤ W*(b ∪ c).card :=
    card_image_le.trans (by rw [card_product, card_range])
  have hnsub : ¬ s ⊆ bad := by
    intro h
    have hcount := Nat.mul_le_mul_left D ((card_le_card h).trans hcard)
    have hu := Nat.mul_le_mul_left P (card_union_le b c)
    rw [Nat.mul_add] at hu
    rw [← Nat.mul_assoc] at hcount
    have hmul := Nat.mul_le_mul_left 3 (hsize.trans hcount)
    dsimp [P] at hb hc hu
    rw [← Nat.mul_assoc] at hmul
    omega
  obtain ⟨e,hes,hegood⟩ := not_subset.mp hnsub
  obtain ⟨heW,heX⟩ := mem_Icc.mp (hs hes)
  let r := (e+1)%M
  let n := e-r
  have hr : r < M := Nat.mod_lt _ hM
  have hkn : k < n := by dsimp [W] at heW; dsimp [n]; omega
  have hmod : M ∣ n+1 := by
    have hrec := Nat.mod_add_div (e+1) M
    refine ⟨(e+1)/M,?_⟩
    change e-r+1 = _
    change r + M*((e+1)/M) = e+1 at hrec
    omega
  have full (i p : ℕ) (hi : i ≤ k) (hp : p.Prime) (hd : p ∣ n-i) :
      padicValNat p (n-i) ≤ ((Ico 1 (Nat.log p ((n-i)/p^padicValNat p (n-i)) + 2)).filter
          fun t => p ≤ 2*((((n-i)/p^padicValNat p (n-i))/p^(t-1))%p)).card := by
    have hj : r+i < W := by dsimp [W]; omega
    have heq : e-(r+i) = n-i := by dsimp [n]; omega
    have hm : 0 < n-i := by omega
    have hmX : n-i ≤ X := by dsimp [n]; omega
    let : Fact p.Prime := ⟨hp⟩
    by_cases hsq' : p^2 ∣ n-i
    · by_contra! h
      have hmem : n-i ∈ b ∪ c := by
        by_cases hpP : p ≤ P
        · exact mem_union_left _ (hbad _ hm hmX p hp hpP hsq' h)
        · exact mem_union_right _ (hsq _ hm hmX p (by omega) hsq')
      apply hegood
      exact mem_image.mpr ⟨(r+i,n-i),mem_product.mpr ⟨mem_range.mpr hj,hmem⟩, by dsimp [n]; omega⟩
    · have hv := mt (padicValNat_dvd_iff_le (p := p) hm.ne').2 hsq'
      have hpos := (dvd_iff_padicValNat_ne_zero hm.ne').mp hd
      have ha : padicValNat p (n-i) = 1 := by omega
      have hsimp := hpass e hes (r+i) hj
      rw [heq] at hsimp
      simpa [ha] using hsimp p hp hd hsq'
  refine ⟨n,hkn,?_,?_,?_⟩
  · intro p hp hpk
    exact (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpk) _).trans hmod
  · intro p hp hkp _ i hi hd
    have hh := shift_high (m := n-i) hp (by omega) hd (show i < p by omega)
    rw [Nat.sub_add_cancel (by omega : i ≤ n)] at hh
    exact (full i p hi hp hd).trans hh
  · intro p hp _ i hi hd
    exact full i p hi hp hd

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R2
