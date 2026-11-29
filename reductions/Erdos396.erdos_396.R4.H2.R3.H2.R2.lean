import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3

/-! A uniform local density bound and a lower density bound on large-prime
obstructions suffice to produce consecutive self-dividing indices. -/

-- Credit: @bennybuoy
namespace OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R2

open Finset
open scoped Classical

/-- For each error tolerance one can discard an initial segment of primes
and make the remaining obstructions sparse on some translate of any interval. -/
def H1 : Prop := ∀ D : ℕ, ∃ T : ℕ, ∀ N : ℕ, ∃ a : ℕ, ∃ E : Finset ℕ,
    D * E.card ≤ N ∧ ∀ i < N, i ∉ E → ∀ p : ℕ, p.Prime → T < p →
      (a+i+1).factorization p ≤ (a+i+1).centralBinom.factorization p

/-- For each fixed prime the failures have upper Banach density zero.
The threshold for the interval length is uniform in its starting point. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → ∀ D : ℕ, ∃ M : ℕ, ∀ N ≥ M,
    ∀ a : ℕ, ∃ E : Finset ℕ, D * E.card ≤ N ∧ ∀ i < N, i ∉ E →
      (a+i+1).factorization p ≤ (a+i+1).centralBinom.factorization p

/- The complete digit-block count and maximal-digit carry lemmas are adapted
from the sibling reduction Erdos396.erdos_396.R4.H2.R3.H2.R1. -/
lemma power_gain (a j : ℕ) :
    a^(j+1)+(j+1)*a^j ≤ (a+1)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.mul_le_mul_right (a+1) ih
    rw [pow_succ (a+1) (j+1)]
    apply le_trans _ h
    rw [pow_succ a (j+1), pow_succ a j]
    nlinarith [Nat.zero_le ((j+1)*a^j)]

/-- Counting integers whose first k digits all avoid the largest digit.
The induction removes the units digit. -/
lemma omitted_digit_count {q : ℕ} (hq : 2 ≤ q) (k d : ℕ) :
    ((range (d*q^k)).filter (fun n => ∀ i < k, n / q^i % q ≠ q-1)).card ≤ d*(q-1)^k := by
  let Omits (q j n : ℕ) : Prop := ∀ i < j, n / q^i % q ≠ q-1
  change ((range (d*q^k)).filter (Omits q k)).card ≤ d*(q-1)^k
  induction k with
  | zero => simpa only [pow_zero, Nat.mul_one, card_range] using card_filter_le (range d) (Omits q 0)
  | succ j ih =>
    let prev := (range (d*q^j)).filter (Omits q j)
    have bound : ((range (d*q^(j+1))).filter (Omits q (j+1))).card ≤
        (prev ×ˢ range (q-1)).card := by
      apply card_le_card_of_injOn (fun n : ℕ => (n/q, n%q))
      · intro n hn
        obtain ⟨hr, missing⟩ := mem_filter.mp hn
        have nlt := mem_range.mp hr
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, mem_range.mpr ?_⟩
        · apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
          simpa only [pow_succ, Nat.mul_assoc] using nlt
        · intro i hi
          simpa only [Nat.div_div_eq_div_mul, pow_succ', Nat.mul_comm q (q^i)] using
            (missing (i+1) (by omega))
        · have h := missing 0 (by omega)
          simp only [pow_zero, Nat.div_one] at h
          have := Nat.mod_lt n (show 0 < q by omega)
          change n%q < q-1
          omega
      · intro a _ b _ eq
        have e₁ : a/q=b/q := congrArg Prod.fst eq
        have e₂ : a%q=b%q := congrArg Prod.snd eq
        rw [← Nat.mod_add_div a q, e₁, e₂, Nat.mod_add_div]
    rw [card_product, card_range] at bound
    exact bound.trans (by simpa only [pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_right (q-1) ih)

/-- Reducing one less than a multiple gives the largest available residue. -/
lemma pred_mod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : a ∣ b) :
    (b-1) % a = a-1 := by
  have h := Nat.mod_add_mod (b-1) a 1
  rw [Nat.sub_add_cancel hb, Nat.dvd_iff_mod_eq_zero.mp hd] at h
  have hlt := Nat.mod_lt (b-1) ha
  by_contra hn
  rw [Nat.mod_eq_of_lt (show (b-1)%a+1 < a by omega)] at h
  omega

lemma maximal_block {p n T j : ℕ} (hp : p.Prime)
    (block : n / (p^T)^j % (p^T) = p^T - 1) :
    T ≤ n.centralBinom.factorization p := by
  let b := T*j
  let B := Nat.log p (n+n) + b + T + 1
  have hblock : n / p^b % (p^T) = p^T - 1 := by simpa only [b, pow_mul] using block
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (show Nat.log p (n+n) < B by dsimp [B]; omega)]
  rw [← card_range T]
  apply card_le_card_of_injOn (fun i : ℕ => b+(i+1))
  · intro i hi
    have hit := mem_range.mp hi
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by change 1 ≤ b+(i+1); omega,
      by change b+(i+1) < B; dsimp [B]; omega⟩, ?_⟩
    have dv := Nat.pow_dvd_pow p (show i+1 ≤ T by omega)
    have hmod : n / p^b % p^(i+1) = p^(i+1)-1 := by
      rw [← Nat.mod_mod_of_dvd (n / p^b) dv, hblock]
      exact pred_mod (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos) dv
    have two : 2 ≤ p^(i+1) := by
      rw [pow_succ]
      exact hp.two_le.trans (Nat.le_mul_of_pos_left p (Nat.pow_pos hp.pos))
    have hscale := Nat.mul_le_mul_left (p^b)
      (show p^(i+1) ≤ (p^(i+1)-1) + (p^(i+1)-1) by omega)
    rw [Nat.mul_add] at hscale
    rw [pow_add, Nat.mod_mul, hmod]
    exact hscale.trans (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  · intro a _ b' _ h
    change b+(a+1) = b+(b'+1) at h
    omega

/-- In a translated interval of length at least P, a residue set of size s
occurs at most (N/P+1)s times. Only the last period may be incomplete. -/
lemma periodic_cover {P D : ℕ} (S : Finset ℕ)
    (hs : 2*D*S.card ≤ P) (a N : ℕ) (hN : P ≤ N) :
    ∃ E : Finset ℕ, D*E.card ≤ N ∧ ∀ i < N, i ∉ E → (a+i)%P ∉ S := by
  let E := (range N).filter (fun i => (a+i)%P ∈ S)
  refine ⟨E, ?_, fun i hi he h => he (mem_filter.mpr ⟨mem_range.mpr hi,h⟩)⟩
  have bound : E.card ≤ ((range (N/P+1)) ×ˢ S).card := by
    apply card_le_card_of_injOn (fun i : ℕ => (i/P,(a+i)%P))
    · intro i hi
      obtain ⟨hn, hr⟩ := mem_filter.mp hi
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp hn).le)), hr⟩
    · intro i _ j _ he
      have hq : i/P = j/P := congrArg Prod.fst he
      have hr : i ≡ j [MOD P] := Nat.ModEq.add_left_cancel' a (congrArg Prod.snd he)
      rw [← Nat.mod_add_div i P, hq, (show i%P = j%P from hr), Nat.mod_add_div]
  rw [card_product, card_range] at bound
  have hh : 2*(D*E.card) ≤ (N/P+1)*P := calc
    _ ≤ 2*D*((N/P+1)*S.card) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ bound
    _ = (N/P+1)*(2*D*S.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hs
  rw [Nat.add_mul, one_mul] at hh
  have := Nat.div_mul_le_self N P
  omega

lemma fixed_prime_uniform : H2 := by
  intro p hp D
  let r := 4*D+1
  let q := p^r
  have large : r < q := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le r)
  have hq : 2 ≤ q := by dsimp [r] at large; omega
  let j := 4*D*(q-1)+1
  let P := q^j
  have hP : 0 < P := pow_pos (by omega : 0 < q) j
  let S := (range P).filter (fun n => ∀ i < j, n / q^i % q ≠ q-1)
  have sc : S.card ≤ (q-1)^j := by
    simpa [S,P] using omitted_digit_count hq j 1
  have sb : 2*(2*D)*S.card ≤ P := by
    have h := power_gain (q-1) (4*D*(q-1))
    rw [show q-1+1=q by omega] at h
    change _ ≤ q^(4*D*(q-1)+1)
    apply le_trans (Nat.mul_le_mul_left _ sc)
    change _ * (q-1)^(4*D*(q-1)+1) ≤ _
    rw [pow_succ]
    have e : 2*(2*D)*((q-1)^(4*D*(q-1))*(q-1)) =
        (4*D*(q-1))*(q-1)^(4*D*(q-1)) := by ring
    rw [e]
    rw [Nat.add_mul, one_mul] at h
    omega
  refine ⟨max q P, fun N hN a => ?_⟩
  obtain ⟨E,hE,gE⟩ := periodic_cover (D := 2*D) (P := q) {0}
    (by simp; dsimp [r] at large; omega) (a+1) N ((le_max_left ..).trans hN)
  obtain ⟨F,hF,gF⟩ := periodic_cover S sb (a+1) N ((le_max_right ..).trans hN)
  refine ⟨E ∪ F, ?_, ?_⟩
  · have hu := Nat.mul_le_mul_left D (card_union_le E F)
    rw [Nat.mul_add] at hu
    rw [Nat.mul_assoc] at hE hF
    omega
  · intro i hi hc
    let m := a+i+1
    have em : a+1+i = m := by dsimp [m]; omega
    have hval : m.factorization p < r := by
      by_contra! hv
      have hd := (hp.pow_dvd_iff_le_factorization (by dsimp [m]; omega : m ≠ 0)).mpr hv
      apply gE i hi (fun he => hc (mem_union_left _ he))
      simpa only [em,mem_singleton] using Nat.dvd_iff_mod_eq_zero.mp hd
    have outside := gF i hi (fun hf => hc (mem_union_right _ hf))
    rw [em] at outside
    obtain ⟨b,hb,digit⟩ : ∃ b < j, (m%P)/q^b % q = q-1 := by
      by_contra! absent
      exact outside (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hP), absent⟩)
    have scale : q^b*q ∣ P := by
      rw [← pow_succ]
      exact pow_dvd_pow _ hb
    have transfer : (m%P)/q^b % q = m/q^b % q := by
      rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ scale, Nat.mod_mul_right_div_self]
    exact hval.le.trans (maximal_block hp (transfer ▸ digit))

lemma finite_prime_cover (h : H2) (T : ℕ) :
    ∀ D : ℕ, ∃ M : ℕ, ∀ N ≥ M, ∀ a : ℕ, ∃ E : Finset ℕ,
      D * E.card ≤ N ∧ ∀ i < N, i ∉ E → ∀ p : ℕ, p.Prime → p ≤ T →
        (a+i+1).factorization p ≤ (a+i+1).centralBinom.factorization p := by
  induction T with
  | zero =>
    intro D
    exact ⟨0, fun N _ a => ⟨∅, by simp, by
      intro i hi hc p hp hle
      have := hp.two_le
      omega⟩⟩
  | succ t ih =>
    intro D
    by_cases ht : (t+1).Prime
    · obtain ⟨M, small⟩ := ih (2*D)
      obtain ⟨K, last⟩ := h (t+1) ht (2*D)
      refine ⟨max M K, fun N hN a => ?_⟩
      obtain ⟨E, hE, goodE⟩ := small N ((le_max_left ..).trans hN) a
      obtain ⟨F, hF, goodF⟩ := last N ((le_max_right ..).trans hN) a
      refine ⟨E ∪ F, ?_, ?_⟩
      · have hc := Nat.mul_le_mul_left D (card_union_le E F)
        rw [Nat.mul_add] at hc
        rw [Nat.mul_assoc] at hE hF
        omega
      · intro i hi hc p hp hpt
        by_cases he : p = t+1
        · subst p
          exact goodF i hi (fun hf => hc (mem_union_right _ hf))
        · exact goodE i hi (fun he => hc (mem_union_left _ he)) p hp (by omega)
    · obtain ⟨M, small⟩ := ih D
      refine ⟨M, fun N hN a => ?_⟩
      obtain ⟨E, hE, good⟩ := small N hN a
      exact ⟨E, hE, fun i hi hc p hp hpt => good i hi hc p hp
        (by by_contra! hn; exact ht ((show p = t+1 by omega) ▸ hp))⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R3.H2 := by
  intro tail localBound
  refine ⟨0, fun L => ?_⟩
  let w := L+1
  have hw : 0 < w := by dsimp [w]; omega
  obtain ⟨T, intervals⟩ := tail (4*w)
  obtain ⟨M, small⟩ := finite_prime_cover localBound T (4*w)
  let b := M+1
  let N := b*w
  have hM : M ≤ N := by
    have := Nat.le_mul_of_pos_right b hw
    dsimp [N,b] at *
    omega
  obtain ⟨a, E, hE, tailGood⟩ := intervals N
  obtain ⟨F, hF, smallGood⟩ := small N hM a
  have hsize : (E ∪ F).card < b := by
    have hu := Nat.mul_le_mul_left w (card_union_le E F)
    rw [Nat.mul_add] at hu
    rw [Nat.mul_assoc] at hE hF
    have hlt : w*(E ∪ F).card < N := by
      have hN : 0 < N := Nat.mul_pos (Nat.succ_pos M) hw
      omega
    rw [show N = w*b by exact Nat.mul_comm ..] at hlt
    exact lt_of_mul_lt_mul_left' hlt
  let spoiled := (E ∪ F).image (fun i => i/w)
  obtain ⟨k, hk, clear⟩ : ∃ k ∈ range b, k ∉ spoiled := by
    apply Finset.not_subset.mp
    intro sub
    have := (card_le_card sub).trans (card_image_le (s := E ∪ F) (f := fun i => i/w))
    rw [card_range] at this
    omega
  have hkb := mem_range.mp hk
  refine ⟨a+k*w, ?_⟩
  intro j hj p hp _
  have hjw : j < w := by dsimp [w]; omega
  have hi : k*w+j < N := calc
    _ < k*w+w := Nat.add_lt_add_left hjw _
    _ = (k+1)*w := (Nat.succ_mul k w).symm
    _ ≤ N := Nat.mul_le_mul_right w hkb
  have clean : k*w+j ∉ E ∪ F := by
    intro bad
    apply clear
    apply mem_image.mpr
    refine ⟨_, bad, ?_⟩
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hjw, Nat.zero_add]
  rw [Nat.add_assoc a (k*w) j]
  by_cases hpt : p ≤ T
  · exact smallGood _ hi (fun hf => clean (mem_union_right _ hf)) p hp hpt
  · exact tailGood _ hi (fun he => clean (mem_union_left _ he)) p hp (by omega)

end OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R2
