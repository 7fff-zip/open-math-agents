import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R2

-- Reduction Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R3.H3.R2.H4.R2 of step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R3.H3.R2.H4
-- Credit: @Pixelstorm44

/-!
# A cofactor sieve with a moving prime cutoff for Erdős 396

Put P = 2^T and X = 2^(128(k+1)T²). H1 asks for more than 2(k+1)X/P
endpoints at arbitrarily large T. It tests only primes above P and asks for
one carry per divisor, regardless of its multiplicity. For n = pq+i with
2i < p and p³ > 2n, the carry set is precisely {2} if 2(q mod p) ≥ p,
and empty otherwise. In particular the test excludes p² > 2n automatically.
For smaller p above P one can search the successive residues of the cofactor.
The simultaneous lower bound in H1 remains open.

H2 has an elementary counting argument. Write w = k+1 and J = 128wT.
For each prime p ≤ P the J low digits are independent and uniform over one
period p^J ≤ X. The chance that a digit is at least p/2 is at least 1/3.
If S is the number of such digits, the expectation of 2^(-S) is at most
(5/6)^J. Thus S < 3wT has probability at most 2^(3wT)(5/6)^J,
which is at most 2^(-29wT) since (5/6)^4 < 1/2. A prefix of length X
costs at most twice this proportion. The positive multiples of p^(3T)
cost at most X/2^(3T). Summing both bounds over at most P primes gives
at most X/P exceptions for sufficiently large T. This argument for H2
is supplied on paper. The square sieve and the transfer below are formalized.

The square sieve uses floor(X/d²) ≤ floor(X/(d-1)) - floor(X/d) for d>1.
Removing all shifts of its exceptions and those in H2 costs at most
2(k+1)X/P endpoints. At a surviving endpoint each small prime has enough
high digits to pay for all k+1 valuations together. Larger prime divisors
are squarefree at each offset and have the carry certified by H1.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R2_H4_R2

open Finset

/-- Count endpoints passing the cofactor test only above a moving prime cutoff.
In the top band a single digit decides the test. -/
def H1 : Prop :=
  ∀ k : ℕ, 17 ≤ k → ∀ B : ℕ, ∃ T ≥ B,
    let X := 2 ^ (128 * (k+1) * T^2)
    let P := 2 ^ T
    ∃ s : Finset ℕ, s ⊆ Icc (k+1) X ∧ 2*(k+1)*X < P*s.card ∧
      ∀ n ∈ s, ∀ i ≤ k, ∀ p q : ℕ, p.Prime → P < p → n = p*q+i →
        if 2*n < p^3 then p ≤ 2*(q%p)
        else ∃ d : ℕ, 1 ≤ d ∧ p^d ≤ 2*(q % p^d)

/-- A one-integer estimate for exceptional digit strings and high prime powers.
There are no simultaneous congruences at different offsets in this estimate. -/
def H2 : Prop :=
  ∀ w : ℕ, 0 < w → ∃ B : ℕ, ∀ T ≥ B,
    let X := 2 ^ (128 * w * T^2)
    let P := 2 ^ T
    ∃ b : Finset ℕ, P*b.card ≤ X ∧ ∀ m : ℕ, 0 < m → m ≤ X →
      ∀ p : ℕ, p.Prime → p ≤ P →
        (p^(3*T) ∣ m ∨ ((range (128*w*T)).filter
          fun d => p ≤ 2*((m / p^d) % p)).card < (3*T)*w) → m ∈ b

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

private lemma mem_carries {n p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hc : p^j ≤ 2*(n % p^j)) : j ∈ ((Ico 1 (2*n+1)).filter fun j => p^j ≤ 2*(n % p^j)) := by
  have ha := Nat.mod_le n (p^j)
  have hb : j < p^j := Nat.lt_pow_self hp.one_lt
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hj,by omega⟩,hc⟩

private lemma digit_count (n p J : ℕ) (hp : p.Prime) :
    ((range J).filter fun d => p ≤ 2*((n/p^d)%p)).card ≤ ((Ico 1 (2*n+1)).filter fun j => p^j ≤ 2*(n % p^j)).card := by
  apply card_le_card_of_injOn (fun d : ℕ => d+1)
  · intro d hd
    have ht := (mem_filter.mp hd).2
    apply mem_carries (j := d+1) hp (Nat.succ_pos d)
    rw [pow_succ, Nat.mod_mul]
    have hm := Nat.mul_le_mul_left (p^d) ht
    calc
      _ ≤ p^d * (2*((n/p^d)%p)) := hm
      _ ≤ _ := by rw [Nat.mul_add]; nlinarith [Nat.zero_le (n % p^d)]
  · intro a _ b _ h
    exact Nat.add_right_cancel h

private lemma cofactor_carry {n p q i d : ℕ} (hp : p.Prime) (hi : i < p)
    (he : n = p*q+i) (hc : p^d ≤ 2*(q % p^d)) : d+1 ∈ ((Ico 1 (2*n+1)).filter fun j => p^j ≤ 2*(n % p^j)) := by
  apply mem_carries hp (by omega)
  rw [pow_succ', Nat.mod_mul, he, Nat.mul_add_mod, Nat.mod_eq_of_lt hi,
    Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hi, Nat.add_zero]
  have hm := Nat.mul_le_mul_left p hc
  nlinarith

/-- Above the cube-root cutoff the entire carry set is decided by one digit. -/
lemma top_band {n p q i j : ℕ} (hp : p.Prime) (hi : 2*i < p)
    (he : n = p*q+i) (htop : 2*n < p^3) :
    j ∈ ((Ico 1 (2*n+1)).filter fun a => p^a ≤ 2*(n % p^a)) ↔
      j = 2 ∧ p ≤ 2*(q%p) := by
  constructor
  · intro hj
    obtain ⟨hr,hcarry⟩ := mem_filter.mp hj
    have hjlo := (mem_Ico.mp hr).1
    have hjhi : j < 3 := by
      by_contra! h
      have hm := Nat.pow_le_pow_right hp.pos h
      have hn := Nat.mod_le n (p^j)
      omega
    have hi' : i < p := by omega
    have hj1 : j ≠ 1 := by
      rintro rfl
      rw [pow_one,he,Nat.mul_add_mod,Nat.mod_eq_of_lt hi'] at hcarry
      omega
    have hj2 : j = 2 := by omega
    refine ⟨hj2,?_⟩
    subst j
    rw [pow_two,Nat.mod_mul,he,Nat.mul_add_mod,Nat.mod_eq_of_lt hi',
      Nat.mul_add_div hp.pos,Nat.div_eq_of_lt hi',Nat.add_zero] at hcarry
    by_contra! h
    have hm := Nat.mul_le_mul_left p (show 2*(q%p)+1 ≤ p by omega)
    nlinarith
  · rintro ⟨rfl,h⟩
    exact cofactor_carry (d := 1) hp (by omega) he (by simpa using h)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R2.H4 := by
  classical
  intro h1 h2 _ _ _ _ _ k hk
  obtain ⟨B,hb⟩ := h2 (k+1) (by omega)
  obtain ⟨T,hT,s,hs,hsize,hpass⟩ := h1 k hk (B+2*k+1)
  let X := 2 ^ (128*(k+1)*T^2)
  let P := 2 ^ T
  change s ⊆ Icc (k+1) X at hs
  change 2*(k+1)*X < P*s.card at hsize
  have hP : 0 < P := by dsimp [P]; positivity
  have hkP : 2*k < P := by have := Nat.lt_two_pow_self (n := T); dsimp [P]; omega
  obtain ⟨b,hbc,hbad⟩ := hb T (by omega)
  change P*b.card ≤ X at hbc
  obtain ⟨c,hcc,hsq⟩ := square_tail X P hP
  let bad := ((range (k+1)) ×ˢ (b ∪ c)).image fun z : ℕ × ℕ => z.1+z.2
  have hbc' : P*(b ∪ c).card ≤ 2*X := by
    have hu := Nat.mul_le_mul_left P (card_union_le b c)
    rw [Nat.mul_add] at hu
    omega
  have hcard : bad.card ≤ (k+1)*(b ∪ c).card :=
    card_image_le.trans (by rw [card_product,card_range])
  have hnsub : ¬ s ⊆ bad := by
    intro h
    have hu := Nat.mul_le_mul_left P ((card_le_card h).trans hcard)
    have hv := Nat.mul_le_mul_left (k+1) hbc'
    rw [Nat.mul_left_comm P] at hu
    nlinarith
  obtain ⟨n,hns,hnclean⟩ := not_subset.mp hnsub
  obtain ⟨hkn,hnX⟩ := mem_Icc.mp (hs hns)
  have hclean (i : ℕ) (hi : i ≤ k) : n-i ∉ b ∪ c := by
    intro hm
    apply hnclean
    exact mem_image.mpr ⟨(i,n-i),mem_product.mpr ⟨mem_range.mpr (by omega),hm⟩,by dsimp; omega⟩
  have hv (i p : ℕ) (hi : i ≤ k) (hp : p.Prime) (hpP : p ≤ P) :
      padicValNat p (n-i) ≤ 3*T := by
    let : Fact p.Prime := ⟨hp⟩
    by_contra! h
    have hd := (padicValNat_dvd_iff_le (p := p) (by omega : n-i ≠ 0)).2
      (show 3*T ≤ padicValNat p (n-i) by omega)
    exact hclean i hi (mem_union_left _ (hbad _ (by omega) (by omega) p hp hpP (Or.inl hd)))
  have hc (p : ℕ) (hp : p.Prime) (hpP : p ≤ P) : (3*T)*(k+1) ≤ ((Ico 1 (2*n+1)).filter fun j => p^j ≤ 2*(n % p^j)).card := by
    have hb0 : n ∉ b := by
      intro hx
      exact hclean 0 (by omega) (by simpa using (mem_union_left c hx))
    have h := fun hh => hb0 (hbad n (by omega) hnX p hp hpP (Or.inr hh))
    exact (Nat.le_of_not_gt h).trans (digit_count _ _ _ hp)
  refine ⟨n,by omega,?_,?_⟩
  · intro p hp hpk
    calc
      _ ≤ ∑ _i ∈ range (k+1), 3*T := sum_le_sum fun i hi =>
        hv i p (by have := mem_range.mp hi; omega) hp (by omega)
      _ = (3*T)*(k+1) := by simp [Nat.mul_comm]
      _ ≤ _ := hc p hp (by omega)
  · intro p hp hkp i hi hd
    by_cases hpP : p ≤ P
    · exact (hv i p hi hp hpP).trans ((Nat.le_mul_of_pos_right _ (by omega : 0 < k+1)).trans (hc p hp hpP))
    · let : Fact p.Prime := ⟨hp⟩
      have hm : 0 < n-i := by omega
      have hfree : ¬ p^2 ∣ n-i := fun h => hclean i hi (mem_union_right _ (hsq _ hm (by omega) p (by omega) h))
      have hval := mt (padicValNat_dvd_iff_le (p := p) hm.ne').2 hfree
      obtain ⟨q,hq⟩ := hd
      have he : n = p*q+i := by omega
      have h := hpass n hns i hi p q hp (by omega) he
      have hex : ((Ico 1 (2*n+1)).filter fun j => p^j ≤ 2*(n % p^j)).Nonempty := by
        by_cases htop : 2*n < p^3
        · rw [if_pos htop] at h
          exact ⟨2,(top_band hp (by omega) he htop).2 ⟨rfl,h⟩⟩
        · rw [if_neg htop] at h
          obtain ⟨d,_,hd'⟩ := h
          exact ⟨d+1,cofactor_carry hp (by omega) he hd'⟩
      change padicValNat p (n-i) ≤ ((Ico 1 (2*n+1)).filter fun j => p^j ≤ 2*(n % p^j)).card
      have := card_pos.mpr hex
      omega

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R2_H4_R2
