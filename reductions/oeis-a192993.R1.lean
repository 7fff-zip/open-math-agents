import OMAStatements.S_oeis_a192993

/-!
# A length bound for three square concatenations
Strip common trailing pairs of zeros from a hypothetical triple. H1 bounds
the overlap of the three remaining square suffixes using roots modulo powers
of two and five. H2 is the search for a primitive triple within that bound.
-/
namespace OMA.R_oeis_a192993_R1
open OMA.S_oeis_a192993

/-- A triple of primitive suffixes must satisfy the two-prime overlap bound. -/
def H1 : Prop := ∀ N x y z : ℕ,
  (0<x ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (x^2)).length)+x^2=N) →
  (0<y ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (y^2)).length)+y^2=N) →
  (0<z ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (z^2)).length)+z^2=N) →
  x<y → y<z → ¬10 ∣ x → (∀ k : ℕ, 2*k+2 ≤ (Nat.digits 10 (x^2)).length →
    if 5 ∣ x then 2^(2*k+1)*5^(k+1) ≤ 2*z else 5^(2*k+2) ≤ 2*z)

/-- Exclude triples in the remaining range after normalization and the overlap bound. -/
def H2 : Prop := ∀ N x y z : ℕ,
  (0<x ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (x^2)).length)+x^2=N) →
  (0<y ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (y^2)).length)+y^2=N) →
  (0<z ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (z^2)).length)+z^2=N) →
  x<y → y<z → ¬10 ∣ x → (∀ k : ℕ, 2*k+2 ≤ (Nat.digits 10 (x^2)).length →
    if 5 ∣ x then 2^(2*k+1)*5^(k+1) ≤ 2*z else 5^(2*k+2) ≤ 2*z) → False

lemma scaleWidth (x : ℕ) (hx : 0<x) : (Nat.digits 10 ((10*x)^2)).length = 2+(Nat.digits 10 (x^2)).length := by
  rw [mul_pow,Nat.digits_base_pow_mul (by decide) (by positivity : 0<x^2)]
  simp; omega

private lemma sameSuffix (N x y : ℕ) (sx : (0<x ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (x^2)).length)+x^2=N)) (sy : (0<y ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (y^2)).length)+y^2=N))
    (hxy : x≤y) (hx : 10 ∣ x) : 10 ∣ y := by
  obtain ⟨hxpos,a,_,ha⟩ := sx
  obtain ⟨_,b,_,hb⟩ := sy
  obtain ⟨u,rfl⟩ := hx
  have hu : 0<u := by omega
  have hw : 2≤(Nat.digits 10 (y^2)).length := calc
    2 ≤ (Nat.digits 10 ((10*u)^2)).length := by rw [scaleWidth _ hu]; omega
    _ ≤ (Nat.digits 10 (y^2)).length := Nat.le_length_digits_le _ _ _ (Nat.pow_le_pow_left hxy _)
  have hd : 100 ∣ 10^((Nat.digits 10 (y^2)).length) := Nat.pow_dvd_pow 10 hw
  have hd' : 100 ∣ 10^((Nat.digits 10 ((10*u)^2)).length) := Nat.pow_dvd_pow 10 (by rw [scaleWidth _ hu]; omega : 2≤_)
  have hn : 100 ∣ N := by
    rw [← ha]
    apply dvd_add (dvd_mul_of_dvd_right hd' _)
    rw [mul_pow]
    exact dvd_mul_right _ _
  have hs : 100 ∣ y^2 := by
    rw [← hb] at hn
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hd _)).mp hn
  have hmod : (y%10)^2 % 10=0 := by
    rw [Nat.pow_mod (y%10),Nat.mod_mod,← Nat.pow_mod]
    exact Nat.mod_eq_zero_of_dvd ((by decide : 10 ∣ 100).trans hs)
  have small := Nat.mod_lt y (by decide : 0<10)
  apply Nat.dvd_of_mod_eq_zero
  generalize y%10=v at hmod small ⊢
  interval_cases v <;> norm_num at *
private lemma descend (N x : ℕ) (s : (0<(10*x) ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 ((10*x)^2)).length)+(10*x)^2=N)) :
    (0<x ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (x^2)).length)+x^2=(N/100)) := by
  obtain ⟨hp,a,ha,h⟩ := s
  have hx : 0<x := by omega
  refine ⟨hx,a,ha,?_⟩
  rw [scaleWidth _ hx,pow_add,mul_pow] at h
  have h' : (a^2*10^(Nat.digits 10 (x^2)).length+x^2)*100=N := by rw [← h]; ring
  rw [← h',Nat.mul_div_left _ (by decide)]

private lemma noTriple (g : H1) (s : H2) (N : ℕ) : ∀ x y z, (0<x ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (x^2)).length)+x^2=N) →
  (0<y ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (y^2)).length)+y^2=N) →
    (0<z ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (z^2)).length)+z^2=N) → x<y → y<z → False := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro x y z sx sy sz hxy hyz
    by_cases hx : 10 ∣ x
    · have hy := sameSuffix _ _ _ sx sy hxy.le hx
      have hz := sameSuffix _ _ _ sx sz (by omega) hx
      obtain ⟨x,rfl⟩ := hx
      obtain ⟨y,rfl⟩ := hy
      obtain ⟨z,rfl⟩ := hz
      obtain ⟨_,a,_,ha⟩ := sx
      have hp : 0<N := by have := sy.1; obtain ⟨_,b,_,hb⟩ := sy; rw [← hb]; positivity
      exact ih (N/100) (Nat.div_lt_self hp (by decide)) _ _ _
        (descend _ _ ⟨by omega,a,by assumption,ha⟩) (descend _ _ sy) (descend _ _ sz)
        (by omega) (by omega)
    · exact s _ _ _ _ sx sy sz hxy hyz hx (g _ _ _ _ sx sy sz hxy hyz hx)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a192993.main := by
  intro h1 h2
  have bound (N : ℕ) : ways N ≤ 2 := by
    by_contra! big
    unfold ways at big
    rcases (Set.two_lt_ncard_iff (Set.finite_of_ncard_pos (by omega))).mp big with
      ⟨⟨a,x⟩,⟨b,y⟩,⟨c,z⟩,ha,hb,hc,hab,hac,hbc⟩
    change 0<a ∧ 0<x ∧ a^2*10^(Nat.digits 10 (x^2)).length+x^2=N at ha
    change 0<b ∧ 0<y ∧ b^2*10^(Nat.digits 10 (y^2)).length+y^2=N at hb
    change 0<c ∧ 0<z ∧ c^2*10^(Nat.digits 10 (z^2)).length+z^2=N at hc
    have uniq (a b x : ℕ) (h : a^2*10^(Nat.digits 10 (x^2)).length+x^2=b^2*10^(Nat.digits 10 (x^2)).length+x^2) : a=b := by
      have hh := Nat.eq_of_mul_eq_mul_right (by positivity : 0<10^(Nat.digits 10 (x^2)).length) (Nat.add_right_cancel h)
      nlinarith
    have xy : x≠y := by rintro rfl; exact hab (by rw [uniq _ _ _ (ha.2.2.trans hb.2.2.symm)])
    have xz : x≠z := by rintro rfl; exact hac (by rw [uniq _ _ _ (ha.2.2.trans hc.2.2.symm)])
    have yz : y≠z := by rintro rfl; exact hbc (by rw [uniq _ _ _ (hb.2.2.trans hc.2.2.symm)])
    have sx : (0<x ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (x^2)).length)+x^2=N) := ⟨ha.2.1,a,ha.1,ha.2.2⟩
    have sy : (0<y ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (y^2)).length)+y^2=N) := ⟨hb.2.1,b,hb.1,hb.2.2⟩
    have sz : (0<z ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (z^2)).length)+z^2=N) := ⟨hc.2.1,c,hc.1,hc.2.2⟩
    have f := noTriple h1 h2 N
    rcases lt_or_gt_of_ne xy with h|h <;> rcases lt_or_gt_of_ne xz with i|i <;>
      rcases lt_or_gt_of_ne yz with j|j <;> first
        | exact f _ _ _ sx sy sz (by omega) (by omega)
        | exact f _ _ _ sx sz sy (by omega) (by omega)
        | exact f _ _ _ sy sx sz (by omega) (by omega)
        | exact f _ _ _ sy sz sx (by omega) (by omega)
        | exact f _ _ _ sz sx sy (by omega) (by omega)
        | exact f _ _ _ sz sy sx (by omega) (by omega)
  have eq : (fun N => 1 < ways N) = (fun N => ways N=2) := by
    funext N; apply propext; have := bound N; omega
  intro n _; rw [eq]
end OMA.R_oeis_a192993_R1
