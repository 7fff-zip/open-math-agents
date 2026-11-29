import OMAStatements.S_oeis_a011965
import Mathlib

/-!
# Kurkov’s two A011965 identities

Summing the binary recurrence over a dyadic block gives the first difference of the
r-Bell table after taking prefix sums along each row. Along the alternating-bit
indices, a factorial convolution instead yields a binomial coefficient times a factorial.
-/
namespace OMA.P_oeis_a011965
open OMA.S_oeis_a011965

-- The following two valuation identities also appear in proofs/oeis-a090365.lean.
private lemma a025480_mul_pow_sub_one (r q : ℕ) :
    a025480 (2 ^ r * (2 * q + 1) - 1) = q := by
  induction r with
  | zero =>
    have h1 : 2 ^ 0 * (2 * q + 1) - 1 = 2 * q := by omega
    rw [h1]
    unfold a025480
    rw [dif_pos (by omega)]
    omega
  | succ r ih =>
    have hpos : 0 < 2 ^ r * (2 * q + 1) := by positivity
    have h1 : 2 ^ (r + 1) * (2 * q + 1) - 1 = 2 * (2 ^ r * (2 * q + 1) - 1) + 1 := by
      have hmul : 2 ^ (r + 1) * (2 * q + 1) = 2 * (2 ^ r * (2 * q + 1)) := by rw [pow_succ]; ring
      omega
    rw [h1]
    unfold a025480
    rw [dif_neg (by omega)]
    have hdiv : (2 * (2 ^ r * (2 * q + 1) - 1) + 1) / 2 = 2 ^ r * (2 * q + 1) - 1 := by omega
    rw [hdiv, ih]

private lemma padicValNat_two_mul_odd (r q : ℕ) :
    padicValNat 2 (2 ^ r * (2 * q + 1)) = r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega), add_zero]


private def F (m r : ℕ) : ℤ := b (2^r*m)

private def G (m : ℕ) : ℤ := if m = 0 then 0 else (b (a025480 (m-1)) : ℤ)

private lemma b0 : b 0 = 1 := by rw [b]; simp
private lemma b1 : b 1 = 1 := by rw [b]; simp
private lemma Fzero (m : ℕ) : F m 0 = b m := by simp [F]
private lemma Fbase (r : ℕ) : F 0 r = 1 := by simp [F, b0]
private lemma Feven (m r : ℕ) : F (2*m) r = F m (r+1) := by
  unfold F
  rw [pow_succ, Nat.mul_assoc]

private lemma Geven (m : ℕ) : G (2*m) = G m := by
  cases m with
  | zero => rfl
  | succ m =>
    have he : 2*(m+1)-1 = 2*m+1 := by omega
    have ha : a025480 (2*m+1) = a025480 m := by
      rw [a025480, dif_neg (by omega)]
      congr 1; omega
    simp [G, he, ha]

private lemma Godd (m : ℕ) : G (2*m+1) = F m 0 := by
  have ha := a025480_mul_pow_sub_one 0 m
  simpa [G, F] using congrArg (fun x => (b x : ℤ)) ha

private lemma Fodd (m r : ℕ) : F (2*m+1) r =
    (r+1:ℤ)*F m r + (∑ j ∈ Finset.range r, F m j) + G m := by
  induction r generalizing m with
  | zero =>
    simp only [Fzero, Nat.cast_zero, zero_add, one_mul, Finset.range_zero,
      Finset.sum_empty, add_zero]
    by_cases hm : m = 0
    · subst m; simp [G,b1,b0]
    · have h : b (2*m+1) = b m + b (a025480 (m-1)) := by
        rw [b, dif_neg (by omega), dif_pos (by omega)]
        rw [show (2*m+1)/2 = m by omega]
      simp [G, hm, h]
  | succ r ih =>
    let t := 2^r*(2*m+1)
    have ht : 0 < t := by dsimp [t]; positivity
    have hb : b (2*t) = b (t-2^r) + b (2*t-2^r) + b m := by
      rw [b, dif_neg (by omega), dif_neg (by omega), show 2*t/2 = t by omega]
      dsimp [t]
      rw [padicValNat_two_mul_odd, a025480_mul_pow_sub_one]
    have h₁ : t-2^r = 2^(r+1)*m := by dsimp [t]; rw [pow_succ]; ring_nf; omega
    have h₂ : 2*t-2^r = 2^r*(2*(2*m)+1) := by dsimp [t]; ring_nf; omega
    have h₃ : 2*t = 2^(r+1)*(2*m+1) := by dsimp [t]; rw [pow_succ]; ring
    rw [h₁, h₂, h₃] at hb
    have hz : F (2*m+1) (r+1) = F m (r+1) + F (2*(2*m)+1) r + F m 0 := by
      rw [Fzero]; unfold F; exact_mod_cast hb
    rw [hz, ih, Feven, Geven, Finset.sum_range_succ' (f := F m)]
    simp_rw [Feven]
    push_cast
    ring

private lemma block (f : ℕ → ℤ) (N : ℕ) :
    ∑ i ∈ Finset.range (2*N), f i = ∑ i ∈ Finset.range N, (f (2*i)+f (2*i+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1)=2*N+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

private def X (n r : ℕ) := ∑ i ∈ Finset.range (2^n), F i r
private def Y (n : ℕ) := ∑ i ∈ Finset.range (2^n), G i
private def P (n r : ℕ) := Y n + ∑ j ∈ Finset.range r, X n j
private lemma Xs (n r : ℕ) : X (n+1) r = X n (r+1) + (r+1:ℤ)*X n r + P n r := by
  unfold X P Y X
  rw [pow_succ', block]
  simp_rw [Feven, Fodd, Finset.sum_add_distrib]
  rw [Finset.mul_sum, Finset.sum_comm (s := Finset.range r)]
  ring

private lemma Ys (n : ℕ) : Y (n+1) = Y n + X n 0 := by
  unfold Y X
  rw [pow_succ', block]
  simp_rw [Geven, Godd, Finset.sum_add_distrib]

private lemma Ps (n r : ℕ) : P n (r+1) = P n r + X n r := by simp [P, Finset.sum_range_succ, add_assoc]

private lemma Pn (n r : ℕ) : P (n+1) r = P n (r+1) + r*P n r := by
  induction r with
  | zero => simp [P,Ys]
  | succ r ih =>
    rw [Ps (n+1), ih, Xs, Ps n (r+1), Ps n r]
    push_cast; ring

private def R : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n+1, r => R n (r+1) + r*R n r

private lemma Rs (n r : ℕ) : R (n+1) r = R n (r+1) + r*R n r := rfl

private lemma PR (n r : ℕ) : P n r + R n r = R (n+1) r := by
  induction n generalizing r with
  | zero => simp [P,X,Y,G,Fbase,R,add_comm]
  | succ n ih =>
    rw [Pn, Rs (n+1)]
    nth_rw 1 [Rs n r]
    linear_combination ih (r+1) + (r:ℤ)*ih r

private def Bin (f : ℕ → ℤ) (n : ℕ) := ∑ k ∈ Finset.range (n+1), (n.choose k : ℤ)*f k

private lemma Bins (f : ℕ → ℤ) (n : ℕ) :
    Bin f (n+1) = Bin (fun k => f (k+1) + f k) n := by
  unfold Bin
  rw [Finset.sum_range_succ' (n := n+1)]
  simp_rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib, mul_add,
    Finset.sum_add_distrib]
  have h : (∑ k ∈ Finset.range (n+1), (n.choose (k+1):ℤ)*f (k+1)) + f 0 =
      ∑ k ∈ Finset.range (n+1), (n.choose k:ℤ)*f k := by
    rw [Finset.sum_range_succ (n := n), Finset.sum_range_succ' (n := n)]
    simp
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  linarith

private lemma BinR (n r : ℕ) : Bin (fun k => R k r) n = R n (r+1) := by
  induction n generalizing r with
  | zero => simp [Bin,R]
  | succ n ih =>
    rw [Bins, Rs n]
    simp only [R]
    have hf (k : ℕ) : R k (r+1) + r*R k r + R k r = R k (r+1) + ((r:ℤ)+1)*R k r := by ring
    simp_rw [hf]
    unfold Bin
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hm (k : ℕ) : (n.choose k:ℤ)*(((r:ℤ)+1)*R k r) = ((r:ℤ)+1)*((n.choose k:ℤ)*R k r) := by ring
    simp_rw [hm, ← Finset.mul_sum]
    change Bin _ n + _ * Bin _ n = _
    rw [ih (r+1), ih r]
    push_cast; ring

private lemma Rbell (n : ℕ) : R n 0 = Nat.bell n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [R]
    | succ n =>
      rw [R, Nat.cast_zero, zero_mul, add_zero, ← BinR n 0, Nat.bell_succ, ← Nat.range_succ_eq_Iic]
      unfold Bin
      push_cast
      rw [← Finset.sum_range_reflect (fun k => (n.choose k:ℤ)*R k 0) (n+1)]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      simp only [Nat.add_sub_cancel]
      rw [Nat.choose_symm (by omega), ih _ (by omega)]

private lemma first (n : ℕ) : (∑ k ∈ Finset.range (2^n), (b k:ℤ)) = a n := by
  suffices hx : X n 0 = a n by simpa [X,Fzero] using hx
  unfold a
  rw [← Rbell, ← Rbell, ← Rbell]
  have e (k : ℕ) : R (k+1) 0 = R k 1 := by simp [R]
  have h₀ := PR n 0
  have h₁ := PR n 1
  have hp := Ps n 0
  simp only [zero_add] at hp
  rw [e n, e (n+1)]
  rw [e n] at h₀
  linarith
private def h : ℕ → ℕ
  | 0 => 0
  | n+1 => 4*h n+1

private lemma hpow (n : ℕ) : 4^n = 3*h n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, h]; ring

private def U (n r : ℕ) := F (h n) r
private def V (n : ℕ) := G (h n)
private lemma Us (n r : ℕ) : U (n+1) r =
    (r+1:ℤ)*U n (r+1) + (∑ j ∈ Finset.range r, U n (j+1)) + V n := by
  unfold U V; rw [h, show 4*h n=2*(2*h n) by ring, Fodd, Geven]
  simp_rw [Feven]
private lemma Vs (n : ℕ) : V (n+1) = U n 1 := by
  unfold V U; rw [h, show 4*h n=2*(2*h n) by ring, Godd, Feven]

-- Multiplication of the ordinary generating series by 1 + x + x² + 2! x³ + ...
private def T (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  f n + ∑ j ∈ Finset.range n, (j.factorial:ℤ)*f (n-1-j)

private lemma Ts (f : ℕ → ℤ) (n : ℕ) :
    T f (n+1) = T (fun k => f (k+1)) n + (n.factorial:ℤ)*f 0 := by
  unfold T; rw [Finset.sum_range_succ]; simp only [Nat.add_sub_cancel, Nat.sub_self]
  rw [← add_assoc]
  congr 1
  apply congrArg (f (n+1) + ·)
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [show n-1-j+1 = n-j by omega]

private lemma Tadd (f g : ℕ → ℤ) (n : ℕ) :
    T (fun k => f k + g k) n = T f n + T g n := by
  simp [T, mul_add, Finset.sum_add_distrib]; ring

private lemma Tmul (c : ℤ) (f : ℕ → ℤ) (n : ℕ) :
    T (fun k => c*f k) n = c*T f n := by
  simp only [T, mul_add, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private lemma Tsum (f : ℕ → ℕ → ℤ) (n r : ℕ) :
    T (fun k => ∑ j ∈ Finset.range r, f j k) n = ∑ j ∈ Finset.range r, T (f j) n := by
  induction r with
  | zero => simp [T]
  | succ r ih => simp_rw [Finset.sum_range_succ, Tadd, ih]

private def W (n r : ℕ) := T (fun k => U k r) n
private def Z (n : ℕ) := T V n

private lemma Ws (n r : ℕ) : W (n+1) r =
    (r+1:ℤ)*W n (r+1) + (∑ j ∈ Finset.range r, W n (j+1)) + Z n + n.factorial := by
  unfold W Z
  rw [Ts]
  simp_rw [Us, Tadd, Tmul, Tsum]
  simp [U,h,Fbase]

private lemma Zs (n : ℕ) : Z (n+1) = W n 1 := by
  unfold Z W
  rw [Ts]
  simp_rw [Vs]
  simp [V,h,G]

private lemma hockey (n r : ℕ) :
    (∑ j ∈ Finset.range r, (n+j+1).choose n) + 1 = (n+r+1).choose (n+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Nat.choose_succ_succ]
    change _ = (n+r+1).choose n + (n+r+1).choose (n+1)
    omega

private lemma WZ (n : ℕ) : (∀ r, W n r = ((n+1).factorial:ℤ)*(n+r).choose n) ∧
    Z n = (n:ℤ)*n.factorial := by
  induction n with
  | zero => simp [W,Z,T,U,V,h,G,Fbase]
  | succ n ih =>
    constructor
    · intro r
      rw [Ws, ih.2]
      simp_rw [ih.1, ← Finset.mul_sum]
      have hh : (∑ j ∈ Finset.range r, ((n+(j+1)).choose n:ℤ))+1 =
          (n+r+1).choose (n+1) := by
        simpa [Nat.add_assoc] using (show (↑((∑ j ∈ Finset.range r, (n+j+1).choose n)+1):ℤ) =
          ↑((n+r+1).choose (n+1)) by exact_mod_cast hockey n r)
      have hm := Nat.choose_succ_right_eq (n+r+1) n
      rw [show n+r+1-n=r+1 by omega] at hm
      have hm' : ((n+r+1).choose (n+1):ℤ)*((n:ℤ)+1) = ((n+r+1).choose n:ℤ)*((r:ℤ)+1) := by
        exact_mod_cast hm
      rw [show n+(r+1)=n+r+1 by omega, show n+1+r=n+r+1 by omega, Nat.factorial_succ (n+1)]
      push_cast
      have hf : ((n+1).factorial:ℤ) = ((n:ℤ)+1)*n.factorial := by rw [Nat.factorial_succ]; push_cast; ring
      linear_combination ((n+1).factorial:ℤ)*hh - ((n+1).factorial:ℤ)*hm' - hf
    · rw [Zs, ih.1]
      simp; ring

private lemma second (n : ℕ) : (b ((4^n-1)/3):ℤ) = a141154 (n+1) := by
  have idx (k : ℕ) : (4^k-1)/3 = h k := by rw [hpow]; omega
  have s (k : ℕ) : U k 0 = a141154 (k+1) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have hw := (WZ k).1 0
      simp only [Nat.add_zero, Nat.choose_self, Nat.cast_one, mul_one, W, T] at hw
      rw [a141154, dif_neg (by omega)]
      simp only [Nat.add_sub_cancel]
      have eq : (∑ j ∈ Finset.range k, (j.factorial:ℤ)*U (k-1-j) 0) =
          ∑ j ∈ Finset.range k, (j.factorial:ℤ)*a141154 (k-j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have := Finset.mem_range.mp hj
        rw [ih _ (by omega), show k-1-j+1=k-j by omega]
      linarith
  simpa [idx,U,F] using s n

theorem proof_main : type_of% @OMA.S_oeis_a011965.main := ⟨first, second⟩

end OMA.P_oeis_a011965

theorem OMA.solution : type_of% @OMA.S_oeis_a011965.main :=
  OMA.P_oeis_a011965.proof_main
