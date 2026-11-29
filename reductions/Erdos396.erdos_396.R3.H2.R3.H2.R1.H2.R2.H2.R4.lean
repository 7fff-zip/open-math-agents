import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2

-- Reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R4 of step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2
-- Credit: @Pixelstorm44

/-!
# Runs of integers dividing their own central binomial coefficient up to radical

The large-prime shift identity is the one in the proof of Theorem 4 of Carl
Pomerance, *Divisors of the Middle Binomial Coefficient* (2015). We use it
with an aligned subblock and remove repeated-prime exceptions by counting.

H1 is the open correlation estimate. The power of the logarithm may depend
on the length of the run. For H2, fix the desired saving e and split the primes
at P = (log Y)^(e+2). The number of positive multiples of larger prime squares
is at most Y/P. For p at most P, let J be the integer part of log Y / log p.
Among residues modulo p^J the number S of digits at least p/2 has binomial
distribution with success probability at least 1/3. Each gives a carry. The
proportion with S below J/8 is at most (2^(1/8) * 5/6)^J by applying Markov
to 2^(-S). The prefix proportion is at most twice the residue proportion.
The remaining bad integers must be positive multiples of p^ceil(J/8), costing
at most Y*(p/Y)^(1/8). Summing over p at most P gives the desired logarithmic
saving. This counting argument for H2 is informal.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4

open Finset

/-- On arbitrarily long prefixes, a fixed power of log bounds the loss in the count
of ordinary starting points of runs on which
every prime factor of an integer divides its own central binomial coefficient. -/
def H1 : Prop :=
  ∀ w : ℕ, ∃ e D : ℕ, 0 < D ∧ ∀ B : ℕ, ∃ X ≥ B, ∃ s : Finset ℕ,
    s ⊆ range X ∧ X < (D * (Nat.log 2 (X+2))^e) * s.card ∧
    ∀ a ∈ s, ∀ m : ℕ, a ≤ m → m < a+w → ∀ p : ℕ, p.Prime → p ∣ m → p ∣ m.centralBinom

/-- Integers whose repeated prime factors demand more copies than their own
central binomial coefficient supplies have arbitrarily large logarithmic savings. -/
def H2 : Prop :=
  ∀ e A : ℕ, ∃ B : ℕ, ∀ Y ≥ B, ∃ b : Finset ℕ, (A * (Nat.log 2 (Y+2))^e) * b.card ≤ Y ∧
    ∀ m < Y, ∀ p : ℕ, p.Prime → 2 ≤ m.factorization p →
      m.centralBinom.factorization p < m.factorization p → m ∈ b

lemma aligned_of_runs (h : H1) :
  ∀ L : ℕ, 0 < L → ∃ e D : ℕ, 0 < D ∧ ∀ B : ℕ, ∃ X ≥ B, ∃ s : Finset ℕ,
    s ⊆ range X ∧ X < (D * (Nat.log 2 (X+2))^e) * s.card ∧
    ∀ t ∈ s, ∀ m : ℕ, m / L = t → ∀ p : ℕ, p.Prime → p ∣ m → p ∣ m.centralBinom := by
  classical
  intro L hL
  obtain ⟨e,D,hD,hruns⟩ := h (2*L)
  refine ⟨e,2*D*L,by positivity,?_⟩
  intro B
  obtain ⟨X,hBX,s,hsub,hcard,hgood⟩ := hruns (B+2)
  let f := fun a : ℕ => a/L+1
  let u := s.image f
  have hcount : s.card ≤ u.card * L := by
    rw [← Finset.card_range L, ← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun a : ℕ => (f a,a%L))
    · intro a ha
      exact mem_product.mpr ⟨mem_image_of_mem _ ha,mem_range.mpr (Nat.mod_lt a hL)⟩
    · intro a _ b _ hab
      have hq : a/L = b/L := by have := congrArg Prod.fst hab; simpa [f] using this
      have he : a%L = b%L := congrArg Prod.snd hab
      have ha := Nat.mod_add_div a L
      rw [he, hq] at ha
      exact ha.symm.trans (Nat.mod_add_div b L)
  refine ⟨X+1,by omega,u,?_,?_,?_⟩
  · intro t ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    have := mem_range.mp (hsub ha)
    have := Nat.div_le_self a L
    exact mem_range.mpr (by dsimp [f]; omega)
  · have he := Nat.mul_le_mul_left (D*(Nat.log 2 (X+2))^e) hcount
    have hg : (Nat.log 2 (X+2))^e ≤ (Nat.log 2 (X+1+2))^e :=
      Nat.pow_le_pow_left (Nat.log_mono_right (by omega)) e
    calc
      X+1 < 2 * ((D*(Nat.log 2 (X+2))^e)*(u.card*L)) := by omega
      _ = (2*D*L) * (Nat.log 2 (X+2))^e * u.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg)
  · intro t ht m hm p hp hpm
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    change m/L = a/L+1 at hm
    have ha' := Nat.mod_add_div a L
    have hm' := Nat.mod_add_div m L
    have hmL := Nat.mod_lt m hL
    have haL := Nat.mod_lt a hL
    rw [hm, Nat.mul_succ] at hm'
    exact hgood a ha m (by omega) (by omega) p hp hpm

private lemma no_small_shift {p m r : ℕ} (hd : p ∣ m) (hr : 0 < r) (hlt : r < p) :
    ¬ p ∣ m + r := by
  intro h
  exact (Nat.not_dvd_of_pos_of_lt hr hlt) ((Nat.dvd_add_iff_right hd).mpr h)

/-- The central-binomial valuation stays constant from a multiple of p
through each shift i with 2i < p. -/
private lemma shift_val {m p : ℕ} (hp : p.Prime) (hd : p ∣ m) (i : ℕ) (hi : 2*i < p) :
    (m+i).centralBinom.factorization p = m.centralBinom.factorization p := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hden : ¬ p ∣ m+i+1 := by
      rw [Nat.add_assoc]
      exact no_small_shift hd (by omega) (by omega)
    have hodd : ¬ p ∣ 2*(m+i)+1 := by
      rw [show 2*(m+i)+1 = 2*m + (2*i+1) by ring]
      exact no_small_shift (dvd_mul_of_dvd_right hd 2) (by omega) (by omega)
    have htwo : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have hnum : ¬ p ∣ 2 * (2*(m+i)+1) := fun h => (hp.dvd_mul.mp h).elim htwo hodd
    have he := congrArg (fun z : ℕ => z.factorization p) (Nat.succ_mul_centralBinom_succ (m+i))
    simp only [Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.centralBinom_pos _).ne',
      Nat.factorization_mul (show 2 * (2 * (m+i)+1) ≠ 0 by positivity) (Nat.centralBinom_pos _).ne',
      Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hden,
      Nat.factorization_eq_zero_of_not_dvd hnum, zero_add] at he
    exact he.trans (ih (by omega))

lemma val_factorial_sum (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ∑ i ∈ range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _), add_comm]

lemma block_val_le {p y n i : ℕ} (hp : p.Prime) (hpy : p ≤ y) (hi : i + 1 ≤ y)
    (hin : i ≤ n) (hm : y.factorial ^ 2 ∣ n + 1) :
    padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
  let : Fact p.Prime := ⟨hp⟩
  have ha : p ^ padicValNat p (i + 1) ∣ i + 1 :=
    (padicValNat_dvd_iff_le (by omega : i + 1 ≠ 0)).2 le_rfl
  have hb : p ^ (padicValNat p (i + 1) + 1) ∣ n + 1 := by
    apply dvd_trans _ hm
    rw [pow_succ, pow_two]
    exact Nat.mul_dvd_mul (ha.trans (Nat.dvd_factorial (by omega) hi))
      (Nat.dvd_factorial hp.pos hpy)
  by_contra! h
  have hz : n - i ≠ 0 := by
    intro he
    simp [he] at h
  have hd := (padicValNat_dvd_iff_le (p := p) hz).2 (show padicValNat p (i + 1) + 1 ≤ _ by omega)
  have hd' := Nat.dvd_sub hb hd
  rw [show n + 1 - (n - i) = i + 1 by omega] at hd'
  exact pow_succ_padicValNat_not_dvd (Nat.succ_ne_zero i) hd'

private lemma unique_offset {k n p i j : ℕ} (hkn : k < n) (hkp : k < p)
    (hi : i ≤ k) (hj : j ≤ k) (hne : j ≠ i) (hi' : p ∣ n-i) : ¬ p ∣ n-j := by
  intro hj'
  rcases lt_or_gt_of_ne hne with h | h
  · have he : (n-j) - (n-i) = i-j := by omega
    exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < i-j) (by omega : i-j < p))
      (he ▸ Nat.dvd_sub hj' hi')
  · have he : (n-i) - (n-j) = j-i := by omega
    exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < j-i) (by omega : j-i < p))
      (he ▸ Nat.dvd_sub hi' hj')

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2.H2 := by
  classical
  intro h1 h2 k
  let y := 2*k+3
  let L := y.factorial ^ 2
  have hy : 2*k+3 ≤ y := le_rfl
  have hf := Nat.self_le_factorial y
  have hL : y ≤ L := by dsimp [L]; nlinarith
  have hpos : 0 < L := by omega
  obtain ⟨e,D,hD,hs⟩ := aligned_of_runs h1 L hpos
  obtain ⟨B,hb⟩ := h2 e (L*D)
  obtain ⟨X,hBX,s,hsX,hcard,hweak⟩ := hs B
  have hXL : X ≤ L*X := by simpa using Nat.mul_le_mul_right X (show 1 ≤ L by omega)
  obtain ⟨b,hbc,hbad⟩ := hb (L*X) (by omega)
  have hbc' : (D*(Nat.log 2 (X+2))^e)*b.card ≤ X := by
    have hg : (Nat.log 2 (X+2))^e ≤ (Nat.log 2 (L*X+2))^e :=
      Nat.pow_le_pow_left (Nat.log_mono_right (by omega)) e
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc
      L * ((D*(Nat.log 2 (X+2))^e)*b.card) =
          ((L*D)*(Nat.log 2 (X+2))^e)*b.card := by ring
      _ ≤ ((L*D)*(Nat.log 2 (L*X+2))^e)*b.card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg)
      _ ≤ L*X := hbc
  have hnot : ¬ s ⊆ b.image (fun m => m/L) := by
    intro hs'
    have hc := (card_le_card hs').trans card_image_le
    have := Nat.mul_le_mul_left (D*(Nat.log 2 (X+2))^e) hc
    omega
  obtain ⟨t,ht,htb⟩ := not_subset.mp hnot
  have htX := mem_range.mp (hsX ht)
  let n := L*(t+1)-1
  have hlen : L*(t+1) = L*t+L := Nat.mul_succ _ _
  have hn : n+1 = L*(t+1) := by dsimp [n]; omega
  have hkn : k < n := by omega
  have hmod : y.factorial ^ 2 ∣ n+1 := by rw [hn]; exact dvd_mul_right _ _
  have htL := Nat.mul_le_mul_left L (show t+1 ≤ X by omega)
  have hfull (i : ℕ) (hi : i ≤ k) (p : ℕ) (hp : p.Prime) (hd : p ∣ n-i) :
      (n-i).factorization p ≤ (n-i).centralBinom.factorization p := by
    have hquot : (n-i)/L = t := by
      apply Nat.le_antisymm
      · have : (n-i)/L < t+1 := (Nat.div_lt_iff_lt_mul hpos).2 (by rw [Nat.mul_comm]; omega)
        omega
      · exact (Nat.le_div_iff_mul_le hpos).2 (by rw [Nat.mul_comm]; omega)
    have hone := hp.factorization_pos_of_dvd (Nat.centralBinom_pos _).ne'
      (hweak t ht (n-i) hquot p hp hd)
    by_contra! h
    have hm := hbad (n-i) (by omega) p hp (by omega) h
    exact htb (mem_image.mpr ⟨n-i,hm,hquot⟩)
  refine ⟨n,hkn,fun p hp _ => ?_⟩
  by_cases hpy : p ≤ y
  · have hsum : ∑ i ∈ range (k+1), padicValNat p (n-i) ≤ padicValNat p (k+1).factorial := by
      let : Fact p.Prime := ⟨hp⟩
      rw [← val_factorial_sum p]
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      exact block_val_le hp hpy (by omega) (by omega) hmod
    have hfac : (k+1).factorial ∣ n.centralBinom :=
      (Nat.factorial_dvd_factorial (by omega : k+1 ≤ y)).trans
        ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (hmod.trans (Nat.succ_dvd_centralBinom n)))
    exact hsum.trans ((Nat.factorization_def _ hp) ▸
      (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.centralBinom_pos _).ne').2 hfac p)
  · by_cases hex : ∃ i ∈ range (k+1), p ∣ n-i
    · obtain ⟨i,hi,hd⟩ := hex
      have hik : i ≤ k := by have := mem_range.mp hi; omega
      rw [sum_eq_single_of_mem i hi (fun j hj hne => padicValNat.eq_zero_of_not_dvd
        (unique_offset hkn (by omega) hik (by have := mem_range.mp hj; omega) hne hd))]
      rw [← Nat.factorization_def _ hp]
      have he := shift_val hp hd i (by omega)
      rw [Nat.sub_add_cancel (by omega : i ≤ n)] at he
      exact (hfull i hik p hp hd).trans he.ge
    · rw [sum_eq_zero (fun i hi => padicValNat.eq_zero_of_not_dvd (fun hd => hex ⟨i,hi,hd⟩))]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4
