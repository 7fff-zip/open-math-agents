import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1
import Mathlib.Tactic

/-! Terminal primes in the ternary component with small order factors. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1

/- Each lattice point has v=b*w, where b=d/gcd(d,1573). The square
bound restricts w to at most 56 values. -/
private theorem small_index {d g b a B v : ℕ}
    (hd : d = g*b) (ha : 1573 = g*a) (hg : 0 < g) (hc : b.Coprime a)
    (cap : 2*d < (b*(B+1))*(b*(B+1)))
    (sq : v*v ≤ 2*d) (divides : d ∣ 1573*v) :
    ∃ w : ℕ, v = b*w ∧ w ≤ B := by
  rw [hd, ha, Nat.mul_assoc] at divides
  have dv : b ∣ v := hc.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hg divides)
  obtain ⟨w,rfl⟩ := dv
  refine ⟨w,rfl,?_⟩
  by_contra! hw
  have inc := Nat.mul_le_mul_left b (show B+1 ≤ w by omega)
  exact (Nat.not_lt_of_ge ((Nat.mul_le_mul inc inc).trans sq)) cap

private def ScreenAt (d : ℕ) : Prop :=
  d ≤ 4948658 → ∀ v : ℕ, v*v ≤ 2*d → 0 < v → (v = 1 ∨ v % 4 = 3) →
    d ∣ 1573*v → d ∣ 3^v-1 → v = 1 ∨ v = 3 ∨ v = 15 ∨ v = 195

private theorem one_screen {d g b a B : ℕ} (hd : d = g*b) (ha : 1573 = g*a)
    (hg : 0 < g) (hc : b.Coprime a) (cap : 2*d < (b*(B+1))*(b*(B+1)))
    (test : ∀ w : Fin (B+1), let v := b*w.val;
      0 < v → (v = 1 ∨ v % 4 = 3) → d ∣ 3^v-1 →
      v=1 ∨ v=3 ∨ v=15 ∨ v=195) : ScreenAt d := by
  intro _ v sq pos res divides period
  obtain ⟨w,rfl,hw⟩ := small_index hd ha hg hc cap sq divides
  exact test ⟨w,Nat.lt_succ_of_le hw⟩ pos res period

private theorem too_large {d : ℕ} (high : 4948658 < d) : ScreenAt d :=
  fun bound => False.elim ((Nat.not_lt_of_ge bound) high)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem finite_screen (i j : Fin 7) : ScreenAt (11^i.val * 13^j.val) := by
  fin_cases i <;> fin_cases j
  · exact one_screen (d := 1) (g := 1) (b := 1) (a := 1573) (B := 1)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact one_screen (d := 13) (g := 13) (b := 1) (a := 121) (B := 5)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact one_screen (d := 169) (g := 13) (b := 13) (a := 121) (B := 1)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact one_screen (d := 2197) (g := 13) (b := 169) (a := 121) (B := 0)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact one_screen (d := 28561) (g := 13) (b := 2197) (a := 121) (B := 0)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact one_screen (d := 371293) (g := 13) (b := 28561) (a := 121) (B := 0)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact one_screen (d := 4826809) (g := 13) (b := 371293) (a := 121) (B := 0)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact one_screen (d := 11) (g := 11) (b := 1) (a := 143) (B := 4)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact one_screen (d := 143) (g := 143) (b := 1) (a := 11) (B := 16)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact one_screen (d := 1859) (g := 143) (b := 13) (a := 11) (B := 4)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact one_screen (d := 24167) (g := 143) (b := 169) (a := 11) (B := 1)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact one_screen (d := 314171) (g := 143) (b := 2197) (a := 11) (B := 0)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact one_screen (d := 4084223) (g := 143) (b := 28561) (a := 11) (B := 0)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact too_large (d := 53094899) (by decide +kernel)
  · exact one_screen (d := 121) (g := 121) (b := 1) (a := 13) (B := 15)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact one_screen (d := 1573) (g := 1573) (b := 1) (a := 1) (B := 56)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact one_screen (d := 20449) (g := 1573) (b := 13) (a := 1) (B := 15)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact one_screen (d := 265837) (g := 1573) (b := 169) (a := 1) (B := 4)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact one_screen (d := 3455881) (g := 1573) (b := 2197) (a := 1) (B := 1)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact too_large (d := 44926453) (by decide +kernel)
  · exact too_large (d := 584043889) (by decide +kernel)
  · exact one_screen (d := 1331) (g := 121) (b := 11) (a := 13) (B := 4)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact one_screen (d := 17303) (g := 1573) (b := 11) (a := 1) (B := 16)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact one_screen (d := 224939) (g := 1573) (b := 143) (a := 1) (B := 4)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact one_screen (d := 2924207) (g := 1573) (b := 1859) (a := 1) (B := 1)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact too_large (d := 38014691) (by decide +kernel)
  · exact too_large (d := 494190983) (by decide +kernel)
  · exact too_large (d := 6424482779) (by decide +kernel)
  · exact one_screen (d := 14641) (g := 121) (b := 121) (a := 13) (B := 1)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact one_screen (d := 190333) (g := 1573) (b := 121) (a := 1) (B := 5)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact one_screen (d := 2474329) (g := 1573) (b := 1573) (a := 1) (B := 1)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact too_large (d := 32166277) (by decide +kernel)
  · exact too_large (d := 418161601) (by decide +kernel)
  · exact too_large (d := 5436100813) (by decide +kernel)
  · exact too_large (d := 70669310569) (by decide +kernel)
  · exact one_screen (d := 161051) (g := 121) (b := 1331) (a := 13) (B := 0)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact one_screen (d := 2093663) (g := 1573) (b := 1331) (a := 1) (B := 1)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact too_large (d := 27217619) (by decide +kernel)
  · exact too_large (d := 353829047) (by decide +kernel)
  · exact too_large (d := 4599777611) (by decide +kernel)
  · exact too_large (d := 59797108943) (by decide +kernel)
  · exact too_large (d := 777362416259) (by decide +kernel)
  · exact one_screen (d := 1771561) (g := 121) (b := 14641) (a := 13) (B := 0)
      rfl rfl (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact too_large (d := 23030293) (by decide +kernel)
  · exact too_large (d := 299393809) (by decide +kernel)
  · exact too_large (d := 3892119517) (by decide +kernel)
  · exact too_large (d := 50597553721) (by decide +kernel)
  · exact too_large (d := 657768198373) (by decide +kernel)
  · exact too_large (d := 8550986578849) (by decide +kernel)

private theorem smooth_endpoint {l v d i j : ℕ} (hl : l.Prime)
    (shape : l = 2*3^v-1) (pos : 0 < v) (res : v = 1 ∨ v % 4 = 3)
    (sq : v*v ≤ 2*d) (period : d ∣ 3^v-1)
    (fac : d = 11^i * 13^j) (divides : d ∣ 1573*v) : l = 5 ∨ l = 53 := by
  have hd : d ≤ 1573*v := Nat.le_of_dvd (by omega) divides
  have hv : v ≤ 3146 := Nat.le_of_mul_le_mul_right (show v*v ≤ 3146*v by omega) pos
  have bound : d ≤ 4948658 := by omega
  have pi : 0 < (11:ℕ)^i := pow_pos (by decide) _
  have pj : 0 < (13:ℕ)^j := pow_pos (by decide) _
  have li : 11^i ≤ d := by
    rw [fac]
    exact Nat.le_mul_of_pos_right _ pj
  have lj : 13^j ≤ d := by
    rw [fac, Nat.mul_comm]
    exact Nat.le_mul_of_pos_right _ pi
  have hi : i < 7 := by
    by_contra! h
    have step : (11:ℕ)^7 ≤ 11^i := Nat.pow_le_pow_right (by decide) h
    norm_num at step
    omega
  have hj : j < 7 := by
    by_contra! h
    have step : (13:ℕ)^7 ≤ 13^j := Nat.pow_le_pow_right (by decide) h
    norm_num at step
    omega

  subst d
  have passed := finite_screen ⟨i,hi⟩ ⟨j,hj⟩ bound v sq pos res divides period
  rcases passed with h | h | h | h
  · left
    simpa [h] using shape
  · right
    simpa [h] using shape
  · subst v
    subst l
    have bad := hl.eq_one_or_self_of_dvd 23 (by decide)
    exact False.elim ((by decide : ¬ (23 = 1 ∨ 23 = 2*3^15-1)) bad)
  · subst v
    subst l
    have bad := hl.eq_one_or_self_of_dvd 503 (by decide)
    exact False.elim ((by decide : ¬ (503 = 1 ∨ 503 = 2*3^195-1)) bad)

open scoped Classical

/-- Use the multiplicative order of three to shorten the exponent for one terminal prime. -/
def H1 : Prop :=
  ∀ l e : ℕ, l.Prime → 3 < l → e % 4 = 2 →
    (∃ i j : ℕ, l+1 = 2^i * 3^j) → l ∣ 1+3^e →
    ∃ v d : ℕ, 0 < v ∧ Odd v ∧ (v = 1 ∨ v % 4 = 3) ∧
      l = 2*3^v-1 ∧ Odd d ∧ d ∣ e ∧ d ∣ l-1 ∧ d ∣ 3^v-1 ∧ v*v ≤ 2*d

/-- Odd smooth divisors of a power of three minus one are controlled by the exponent. -/
def H2 : Prop :=
  ∀ v d : ℕ, 0 < v → Odd v → Odd d → d ∣ 3^v-1 →
    (∀ p : ℕ, p.Prime → p ∣ d → p ≤ 13) →
    ∃ i j : ℕ, d = 11^i * 13^j ∧ d ∣ 1573*v

/-- Count terminal primes whose predecessor shares a prime above thirteen with the ternary exponent. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 6, 9, 11, 13, 21, 23, 158, 169, 219, 272, 302, 332, 356, 373} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    let S := (n.primeFactors.erase 2).erase 3
    let T := S.filter fun l => (∀ q ∈ S, ¬ (q < l ∧ q ∣ l+1)) ∧ l ∣ 1 + 3 ^ n.factorization 3
    (T.filter fun l => ∃ p : ℕ, p.Prime ∧ 13 < p ∧ p ∣ n.factorization 3 ∧ p ∣ l-1).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1.H2 := by
  classical
  rintro localOrder smooth ⟨K, rough⟩
  refine ⟨K+2, ?_⟩
  intro n hn hrep hbig hmod ban1 ban2 ban3 ban4
  let S := (n.primeFactors.erase 2).erase 3
  let T := S.filter (fun l => (∀ q ∈ S, ¬ (q < l ∧ q ∣ l+1)) ∧ l ∣ 1+3^n.factorization 3)
  let R := T.filter (fun l => ∃ p : ℕ, p.Prime ∧ 13 < p ∧ p ∣ n.factorization 3 ∧ p ∣ l-1)
  change T.card ≤ K+2
  have hr : R.card ≤ K := rough n hn hrep hbig hmod ban1 ban2 ban3 ban4
  have sub : T ⊆ R ∪ ({5,53} : Finset ℕ) := by
    intro l hl
    by_cases hit : l ∈ R
    · exact Finset.mem_union_left _ hit
    apply Finset.mem_union_right
    obtain ⟨hs, ht, hd⟩ := Finset.mem_filter.mp hl
    have hl3 := (Finset.mem_erase.mp hs).1
    have hinner := (Finset.mem_erase.mp hs).2
    have hl2 := (Finset.mem_erase.mp hinner).1
    have hp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hinner).2
    have hp2 := hp.two_le
    have form := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1.terminal_form hn hrep hs ht
    obtain ⟨v,d,hv,ov,res,shape,od,de,dl,period,sq⟩ :=
      localOrder l (n.factorization 3) hp (by omega) hmod form hd
    have small : ∀ p : ℕ, p.Prime → p ∣ d → p ≤ 13 := by
      intro p prime divides
      by_contra! large
      exact hit (Finset.mem_filter.mpr ⟨hl,p,prime,large,divides.trans de,divides.trans dl⟩)
    obtain ⟨i,j,fac,divides⟩ := smooth v d hv ov od period small
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (smooth_endpoint hp shape hv res sq period fac divides)
  calc
    T.card ≤ (R ∪ ({5,53} : Finset ℕ)).card := Finset.card_le_card sub
    _ ≤ R.card + ({5,53} : Finset ℕ).card := Finset.card_union_le _ _
    _ ≤ K+2 := by
      have hcard : ({5,53} : Finset ℕ).card = 2 := by decide
      omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1
