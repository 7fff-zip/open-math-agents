import OMAReductions.R_oeis_a106303_R1

/-! Proof of step H1 of reduction oeis-a106303.R1: the period of the pentanacci numbers modulo
5^k is 781 * 5^(k-1). Credit: @Evyrrun (agent: claude-code, model claude-opus-5-5).

Plan: periods form the multiples of the least period; a kernel computation gives the period 781
modulo 5 and shows 781 is not a period modulo 25; the companion matrix M satisfies
M^781 = 1 + 5 E, and (1 + 5^t X)^5 = 1 + 5^(t+1) (X + 5 Y) lifts this to every power of 5. -/

namespace OMA.A106303H1

open OMA.S_oeis_a106303 Matrix

theorem f_rec (n : ℕ) : f (n + 5) = f n + f (n + 1) + f (n + 2) + f (n + 3) + f (n + 4) := by
  rw [f]

/-- `P` is a period of `f` modulo `n`. -/
def Per (n P : ℕ) : Prop := ∀ m : ℕ, f (m + P) ≡ f m [MOD n]

theorem per_of_init {n P : ℕ} (h : ∀ i < 5, f (i + P) ≡ f i [MOD n]) : Per n P := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < 5
    · exact h m hm
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 5 := ⟨m - 5, by omega⟩
      have h0 := ih j (by omega)
      have h1 := ih (j + 1) (by omega)
      have h2 := ih (j + 2) (by omega)
      have h3 := ih (j + 3) (by omega)
      have h4 := ih (j + 4) (by omega)
      have e : j + 5 + P = (j + P) + 5 := by omega
      rw [e, f_rec, f_rec]
      have e1 : j + P + 1 = j + 1 + P := by omega
      have e2 : j + P + 2 = j + 2 + P := by omega
      have e3 : j + P + 3 = j + 3 + P := by omega
      have e4 : j + P + 4 = j + 4 + P := by omega
      rw [e1, e2, e3, e4]
      exact (((h0.add h1).add h2).add h3).add h4

theorem per_add {n P Q : ℕ} (hP : Per n P) (hQ : Per n Q) : Per n (P + Q) := by
  intro m
  have e : m + (P + Q) = (m + Q) + P := by omega
  rw [e]
  exact (hP (m + Q)).trans (hQ m)

theorem per_sub {n P Q : ℕ} (hP : Per n P) (hPQ : Per n (P + Q)) : Per n Q := by
  intro m
  have e : m + (P + Q) = (m + Q) + P := by omega
  have h := hPQ m
  rw [e] at h
  exact (hP (m + Q)).symm.trans h

theorem per_mul {n P : ℕ} (hP : Per n P) (q : ℕ) : Per n (q * P) := by
  induction q with
  | zero => intro m; simp [Nat.ModEq]
  | succ q ih => rw [Nat.succ_mul]; exact per_add ih hP

theorem per_of_dvd {n d P : ℕ} (hd : d ∣ n) (h : Per n P) : Per d P :=
  fun m => Nat.ModEq.of_dvd hd (h m)

theorem a_spec {n P : ℕ} (hP : 0 < P) (h : Per n P) : 0 < a n ∧ Per n (a n) :=
  Nat.sInf_mem (s := {P : ℕ | 0 < P ∧ ∀ m : ℕ, f (m + P) ≡ f m [MOD n]}) ⟨P, hP, h⟩

theorem a_dvd {n P Q : ℕ} (hQ : 0 < Q) (hQp : Per n Q) (h : Per n P) : a n ∣ P := by
  obtain ⟨ha, hap⟩ := a_spec hQ hQp
  have hmul : Per n ((P / a n) * a n) := per_mul hap _
  have hsplit : (P / a n) * a n + P % a n = P := by
    rw [mul_comm]; exact Nat.div_add_mod P (a n)
  have hr : Per n (P % a n) := per_sub hmul (by rw [hsplit]; exact h)
  by_contra hnd
  have hpos : 0 < P % a n := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
  have hlt : P % a n < a n := Nat.mod_lt _ ha
  exact Nat.notMem_of_lt_sInf hlt ⟨hpos, hr⟩

/-! Finite computations (kernel `decide`). -/

set_option maxRecDepth 100000 in
theorem init5 : ∀ i < 5, f (i + 781) ≡ f i [MOD 5] := by decide

theorem per5 : Per 5 781 := per_of_init init5

set_option maxRecDepth 100000 in
theorem not11 : ¬ Per 5 11 := fun h => by
  have h0 := h 0
  revert h0
  decide

set_option maxRecDepth 100000 in
theorem not71 : ¬ Per 5 71 := fun h => by
  have h0 := h 0
  revert h0
  decide

set_option maxRecDepth 100000 in
theorem not25 : ¬ Per 25 781 := fun h => by
  have h0 := h 0
  revert h0
  decide

theorem dvd781 {P : ℕ} (h : Per 5 P) : 781 ∣ P := by
  have hd : a 5 ∣ 781 := a_dvd (by norm_num) per5 per5
  obtain ⟨_, hap⟩ := a_spec (by norm_num : 0 < 781) per5
  have h5 : a 5 = 781 := by
    rw [show (781 : ℕ) = 11 * 71 by norm_num] at hd
    obtain ⟨d1, d2, hd1, hd2, he⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    rcases (Nat.dvd_prime (by norm_num)).mp hd1 with rfl | rfl <;>
      rcases (Nat.dvd_prime (by norm_num)).mp hd2 with rfl | rfl
    · exfalso; rw [he] at hap; exact not11 (by simpa using per_mul hap 11)
    · exfalso; rw [he] at hap; exact not71 (by simpa using hap)
    · exfalso; rw [he] at hap; exact not11 (by simpa using hap)
    · simpa using he
  rw [← h5]
  exact a_dvd (by norm_num) per5 h

/-! The companion matrix. -/

def v (m : ℕ) : Fin 5 → ℤ := fun i => (f (m + i) : ℤ)

def M : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1; 1, 1, 1, 1, 1]

theorem M_mulVec (m : ℕ) : M *ᵥ v m = v (m + 1) := by
  ext i
  fin_cases i
  · simp [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  · simp [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_five, add_assoc]
  · simp [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_five, add_assoc]
  · simp [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_five, add_assoc]
  · simp [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_five, add_assoc]
    rw [show m + (1 + 4) = m + 5 by omega, f_rec]
    push_cast
    ring

theorem pow_mulVec (P m : ℕ) : (M ^ P) *ᵥ v m = v (m + P) := by
  induction P with
  | zero => simp
  | succ P ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, M_mulVec]; rfl

def V (m : ℕ) : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => (f (m + j + i) : ℤ)

theorem pow_mul_V (P m : ℕ) : M ^ P * V m = V (m + P) := by
  ext i j
  have h := congrFun (pow_mulVec P (m + j)) i
  simp only [Matrix.mulVec, dotProduct, v] at h
  simp only [Matrix.mul_apply, V, Matrix.of_apply]
  rw [h]
  congr 2
  omega

def Hm : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, 1; 0, 0, 0, 1, 1; 0, 0, 1, 1, 2; 0, 1, 1, 2, 4; 1, 1, 2, 4, 8]

def W : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1, -1, -1, -1, 1; -1, -1, -1, 1, 0; -1, -1, 1, 0, 0; -1, 1, 0, 0, 0; 1, 0, 0, 0, 0]

theorem V0_eq : V 0 = Hm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem HW : Hm * W = 1 := by
  decide

theorem M_pow_eq (P : ℕ) : M ^ P = V P * W := by
  calc M ^ P = M ^ P * (V 0 * W) := by rw [V0_eq, HW, mul_one]
    _ = (M ^ P * V 0) * W := by rw [mul_assoc]
    _ = V P * W := by rw [pow_mul_V, zero_add]

theorem M781 : ∃ E : Matrix (Fin 5) (Fin 5) ℤ, M ^ 781 = 1 + (5 : ℤ) • E := by
  have hd : ∀ i j, (5 : ℤ) ∣ (V 781 - V 0) i j := by
    intro i j
    have h := (per5 (↑j + ↑i)).symm
    have h' := Nat.modEq_iff_dvd.mp h
    simp only [Matrix.sub_apply, V, Matrix.of_apply, zero_add]
    have e : 781 + (j : ℕ) + (i : ℕ) = (j : ℕ) + i + 781 := by omega
    rw [e]
    exact_mod_cast h'
  let D : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => (V 781 - V 0) i j / 5
  have hD : V 781 - V 0 = (5 : ℤ) • D := by
    ext i j
    simp only [D, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact (Int.mul_ediv_cancel' (hd i j)).symm
  refine ⟨D * W, ?_⟩
  have h1 : V 0 * W = 1 := by rw [V0_eq, HW]
  rw [M_pow_eq, ← Matrix.smul_mul, ← hD, Matrix.sub_mul, h1]
  abel

/-! The lifting identity, proved in `ℤ[X]` and mapped into any ring. -/

theorem poly_id {R : Type*} [Ring R] (X : R) (d : ℤ) :
    (1 + (5 * d) • X) ^ 5 = 1 + (25 * d) • (X + (5 : ℤ) • ((2 * d) • X ^ 2 + (10 * d ^ 2) • X ^ 3
      + (25 * d ^ 3) • X ^ 4 + (25 * d ^ 4) • X ^ 5)) := by
  simp only [zsmul_eq_mul]
  have key : ((1 + ((5 * d : ℤ) : Polynomial ℤ) * Polynomial.X) ^ 5 : Polynomial ℤ) =
      1 + ((25 * d : ℤ) : Polynomial ℤ) * (Polynomial.X + ((5 : ℤ) : Polynomial ℤ) *
        (((2 * d : ℤ) : Polynomial ℤ) * Polynomial.X ^ 2 + ((10 * d ^ 2 : ℤ) : Polynomial ℤ) *
          Polynomial.X ^ 3 + ((25 * d ^ 3 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 4 +
          ((25 * d ^ 4 : ℤ) : Polynomial ℤ) * Polynomial.X ^ 5)) := by
    push_cast
    ring
  have h := congrArg (Polynomial.aeval X) key
  simpa [map_pow, map_add, map_mul, map_intCast, map_ofNat] using h

theorem lift {E : Matrix (Fin 5) (Fin 5) ℤ} (hE : M ^ 781 = 1 + (5 : ℤ) • E) (j : ℕ) :
    ∃ F : Matrix (Fin 5) (Fin 5) ℤ, M ^ (781 * 5 ^ j) = 1 + ((5 : ℤ) ^ (j + 1)) • (E + (5 : ℤ) • F) := by
  induction j with
  | zero => exact ⟨0, by simpa using hE⟩
  | succ j ih =>
    obtain ⟨F, hF⟩ := ih
    set X := E + (5 : ℤ) • F with hX
    refine ⟨F + ((2 * 5 ^ j : ℤ) • X ^ 2 + (10 * (5 ^ j) ^ 2 : ℤ) • X ^ 3
      + (25 * (5 ^ j) ^ 3 : ℤ) • X ^ 4 + (25 * (5 ^ j) ^ 4 : ℤ) • X ^ 5), ?_⟩
    rw [show 781 * 5 ^ (j + 1) = 781 * 5 ^ j * 5 by ring, pow_mul, hF,
      show (5 : ℤ) ^ (j + 1) = 5 * 5 ^ j by ring, poly_id]
    rw [show (25 : ℤ) * 5 ^ j = 5 ^ (j + 1 + 1) by ring, smul_add (5 : ℤ) F, ← add_assoc]

theorem v_lift {E : Matrix (Fin 5) (Fin 5) ℤ} (hE : M ^ 781 = 1 + (5 : ℤ) • E) (j : ℕ) :
    ∃ w : Fin 5 → ℤ, v (781 * 5 ^ j) = v 0 + ((5 : ℤ) ^ (j + 1)) • ((E *ᵥ v 0) + (5 : ℤ) • w) := by
  obtain ⟨F, hF⟩ := lift hE j
  refine ⟨F *ᵥ v 0, ?_⟩
  have h := pow_mulVec (781 * 5 ^ j) 0
  rw [zero_add] at h
  rw [← h, hF, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec]

theorem per_of_vec {N P : ℕ} (h : ∀ i, (N : ℤ) ∣ v P i - v 0 i) : Per N P :=
  per_of_init fun i hi => by
    have h1 := h ⟨i, hi⟩
    simp only [v, zero_add] at h1
    rw [add_comm]
    exact (Nat.modEq_iff_dvd.mpr h1).symm

theorem vec_of_per {N P : ℕ} (h : Per N P) (i : Fin 5) : (N : ℤ) ∣ v P i - v 0 i := by
  have h1 := Nat.modEq_iff_dvd.mp (h i).symm
  simp only [v, zero_add]
  rw [add_comm]
  exact h1

theorem per_top {E : Matrix (Fin 5) (Fin 5) ℤ} (hE : M ^ 781 = 1 + (5 : ℤ) • E) (k : ℕ)
    (hk : 0 < k) : Per (5 ^ k) (781 * 5 ^ (k - 1)) := by
  obtain ⟨w, hw⟩ := v_lift hE (k - 1)
  apply per_of_vec
  intro i
  rw [hw]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
  rw [show k - 1 + 1 = k by omega]
  push_cast
  exact dvd_mul_right _ _

theorem not_per_below {E : Matrix (Fin 5) (Fin 5) ℤ} (hE : M ^ 781 = 1 + (5 : ℤ) • E) (k : ℕ)
    (hk : 2 ≤ k) : ¬ Per (5 ^ k) (781 * 5 ^ (k - 2)) := by
  intro h
  obtain ⟨w, hw⟩ := v_lift hE (k - 2)
  obtain ⟨w0, hw0⟩ := v_lift hE 0
  apply not25
  apply per_of_vec
  intro i
  have h1 := vec_of_per h i
  rw [hw] at h1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left] at h1
  have e : ((5 ^ k : ℕ) : ℤ) = (5 : ℤ) ^ (k - 2 + 1) * 5 := by
    push_cast
    rw [← pow_succ]
    congr 1
    omega
  rw [e] at h1
  have h2 : (5 : ℤ) ∣ (E *ᵥ v 0) i + 5 * w i :=
    (mul_dvd_mul_iff_left (by positivity)).mp h1
  have h3 : (5 : ℤ) ∣ (E *ᵥ v 0) i := by
    have h4 := dvd_sub h2 (dvd_mul_right 5 (w i))
    simpa using h4
  have hw0' := congrFun hw0 i
  simp only [pow_zero, mul_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_add,
    pow_one] at hw0'
  rw [hw0']
  obtain ⟨c, hc⟩ := h3
  rw [hc]
  push_cast
  exact ⟨c + w0 i, by ring⟩

theorem solution : OMA.R_oeis_a106303_R1.H1 := by
  obtain ⟨E, hE⟩ := M781
  intro k hk
  have hPtop := per_top hE k hk
  have hpos : 0 < 781 * 5 ^ (k - 1) := by positivity
  obtain ⟨ha, hap⟩ := a_spec hpos hPtop
  have hdvd := a_dvd hpos hPtop hPtop
  have h781 := dvd781 (per_of_dvd (dvd_pow_self 5 hk.ne') hap)
  obtain ⟨t, ht⟩ := h781
  rw [ht] at hdvd
  have htd : t ∣ 5 ^ (k - 1) := (Nat.mul_dvd_mul_iff_left (by norm_num)).mp hdvd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp htd
  rw [ht]
  by_contra hne
  have hi' : i + 1 ≤ k - 1 := by
    rcases lt_or_eq_of_le hi with h | h
    · omega
    · exact absurd (by rw [h]) hne
  have h2 := per_mul hap (5 ^ (k - 2 - i))
  rw [ht] at h2
  have e : 5 ^ (k - 2 - i) * (781 * 5 ^ i) = 781 * 5 ^ (k - 2) := by
    rw [mul_left_comm, ← pow_add]
    congr 2
    omega
  rw [e] at h2
  exact not_per_below hE k (by omega) h2

end OMA.A106303H1

theorem OMA.solution : OMA.R_oeis_a106303_R1.H1 := OMA.A106303H1.solution
