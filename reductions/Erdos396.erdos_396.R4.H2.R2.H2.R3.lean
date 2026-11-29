import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2

/-!
Write d(m) for the reduced denominator of C(2m,m)/m. We count individual
denominators in translated intervals. The cutoff B can depend on the
desired error, and the interval origin is completely free.

For a fixed prime p, the indices with p dividing d(m) have uniform
density zero. Indeed, discard multiples of p^h, and inspect disjoint
blocks of h base-p digits. One all-maximal block forces h carries.
Among complete periods the proportion missing every one of s blocks
is (1 - p^(-h))^s. First choose h, then s, then the interval length.
Summing over the finitely many primes up to B gives H1.

H2 concerns only the largest prime in a reduced denominator. It allows
exceptional indices and imposes neither congruences nor simultaneous
conditions at the offsets of a window.
-/

-- Credit: @bennybuoy
namespace OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R3

open Finset

/-- Outside a uniformly sparse exceptional set the denominators are
coprime to the product of the bounded primes. -/
def H1 : Prop := ∀ B L : ℕ, 0 < L → ∃ N : ℕ, ∀ a T : ℕ, N ≤ T →
    ∃ E : Finset ℕ, 2 * E.card ≤ T ∧ ∀ z < L*T, z ∉ E →
      let m := a + z + 1
      (m / Nat.gcd m m.centralBinom).Coprime B.factorial

/-- For each error tolerance, some smoothness bound works on arbitrarily
long translated intervals, apart from fewer than one in 2L indices. -/
def H2 : Prop := ∀ L : ℕ, 0 < L → ∃ B : ℕ, ∀ N : ℕ, ∃ a T : ℕ, N ≤ T ∧
    ∃ F : Finset ℕ, 2 * F.card < T ∧ ∀ z < L*T, z ∉ F →
      let m := a + z + 1
      ∀ p : ℕ, p.Prime → p ∣ m / Nat.gcd m m.centralBinom → p ≤ B

private lemma self_dvd {m B : ℕ}
    (hsmall : (m / Nat.gcd m m.centralBinom).Coprime B.factorial)
    (hlarge : ∀ p : ℕ, p.Prime → p ∣ m / Nat.gcd m m.centralBinom → p ≤ B) :
    m ∣ m.centralBinom := by
  have hone : m / Nat.gcd m m.centralBinom = 1 := by
    by_contra h
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hp, hd, hp.dvd_factorial.mpr (hlarge p hp hd)⟩) hsmall
  have he := Nat.div_mul_cancel (Nat.gcd_dvd_left m m.centralBinom)
  rw [hone, one_mul] at he
  calc
    m = Nat.gcd m m.centralBinom := he.symm
    _ ∣ m.centralBinom := Nat.gcd_dvd_right _ _

/-- A carry at a multiple of p persists after adding fewer than p units.
At modulus p^j the old residue is a multiple of p, so the shift cannot
wrap it past the modulus. -/
private lemma transport {m p i : ℕ} (hp : p.Prime) (hd : p ∣ m) (hi : i < p) :
    m.centralBinom.factorization p ≤
      ((Icc 1 (Nat.log p (2*(m+i)))).filter fun j => p^j ≤ 2*((m+i) % p^j)).card := by
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.factorization_choose hp
    (by omega : m ≤ 2*m) (Nat.lt_succ_self _)]
  apply card_le_card
  intro j hj
  obtain ⟨hr, hc⟩ := mem_filter.mp hj
  have hjpos := (mem_Ico.mp hr).1
  have hpow : p ∣ p^j := dvd_pow_self _ (by omega)
  have hrem : p ∣ m % p^j := (Nat.dvd_mod_iff hpow).mpr hd
  have hlt := Nat.mod_lt m (pow_pos hp.pos j)
  have hgap := Nat.le_of_dvd (by omega : 0 < p^j - m % p^j)
    (Nat.dvd_sub hpow hrem)
  have he : (m+i) % p^j = m % p^j + i := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (hi.trans_le (Nat.le_of_dvd (pow_pos hp.pos _) hpow)),
      Nat.mod_eq_of_lt (by omega : m % p^j + i < p^j)]
  have hcarry : p^j ≤ 2*(m % p^j) := by simpa [two_mul] using hc
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hjpos, ?_⟩, by rw [he]; omega⟩
  apply Nat.le_log_of_pow_le hp.one_lt
  have := Nat.mod_le m (p^j)
  omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R2.H2 := by
  intro bounded tail k
  let D := (k+1).factorial^(k+1)
  have hD : 0 < D := pow_pos (Nat.factorial_pos _) _
  let L := k+D+1
  have hL : 0 < L := by dsimp [L]; omega
  obtain ⟨B, hB⟩ := tail L hL
  obtain ⟨N, hN⟩ := bounded B L hL
  obtain ⟨a, T, hT, F, hF, goodF⟩ := hB N
  obtain ⟨E, hE, goodE⟩ := hN a T hT
  let struck := (E ∪ F).image (fun z => z/L)
  have hcount : struck.card < (range T).card := by
    have h₁ : struck.card ≤ (E ∪ F).card := card_image_le
    have h₂ := card_union_le E F
    rw [card_range]
    omega
  obtain ⟨r, hr, hfree⟩ := exists_mem_notMem_of_card_lt_card hcount
  have hrT := mem_range.mp hr
  let b := a + r*L + 1
  let n := D*((b+k)/D+1)-1
  have hdiv := Nat.mod_add_div (b+k) D
  have hmod := Nat.mod_lt (b+k) hD
  have halign : n+1 = D*((b+k)/D+1) := by dsimp [n]; rw [Nat.mul_add]; omega
  have hnlo : b+k ≤ n := by dsimp [n]; rw [Nat.mul_add]; omega
  have hnhi : n < b+L := by dsimp [n,L]; rw [Nat.mul_add]; omega
  have hkn : k < n := by dsimp [b] at hnlo; omega
  refine ⟨n,hkn,?_,?_⟩
  · intro p hp hpk
    rw [halign]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr hpk) _) _
  · intro p hp hpk i hi
    by_cases hd : p ∣ n-i
    · let z := n-i-(a+1)
      have hl : r*L ≤ z := by dsimp [z]; dsimp [b] at hnlo; omega
      have hu : z < (r+1)*L := by dsimp [z]; dsimp [b] at hnhi; rw [Nat.add_mul]; omega
      have hzt : z < L*T := hu.trans_le (by
        rw [Nat.mul_comm L T]
        exact Nat.mul_le_mul_right L (by omega))
      have hzr : z/L = r := Nat.div_eq_of_lt_le hl hu
      have hclean : z ∉ E ∪ F := fun hz => hfree (mem_image.mpr ⟨z,hz,hzr⟩)
      have hz : a + z + 1 = n-i := by dsimp [z]; dsimp [b] at hnlo; omega
      have hs := self_dvd (goodE z hzt (fun h => hclean (mem_union_left _ h)))
        (goodF z hzt (fun h => hclean (mem_union_right _ h)))
      rw [hz] at hs
      have hv := (Nat.factorization_le_iff_dvd (by omega : n-i ≠ 0)
        (Nat.centralBinom_ne_zero _)).mpr hs p
      have hc := transport hp hd (show i < p by omega)
      rw [Nat.sub_add_cancel (by omega : i ≤ n)] at hc
      exact hv.trans hc
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]

end OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R3
