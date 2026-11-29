import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @sarrazola

/-!
Split the carry-density problem into the exceptional horizons for a given
factorial cutoff and the large-prime interior away from all power boundaries.
The square-root-smoothness premise forces B≥69, and for B≤216 forces
log²(AT)<40000A. Both restrictions are proved in this file.

The digit-box argument is adapted from @Hankyone's Erdos396.erdos_396.R5.H2.
The reciprocal-shell estimates adapt the paired small-prime proof, whose factorial
estimate credits @mijuny (#45569). The one-site square
sieve follows @ChristFollower873461’s upstream square sieve, which is applied directly to
all eighteen sites for the variance estimate. @CataP97's desk note #246181
proposed counting digit classes on the thin progression. See #302696 and #306672.
-/
open Finset Filter
open scoped Classical BigOperators


namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Feasibility of dense smoothness, including a finite horizon for each B≤216. -/
def H1 : Prop := (∀ B T : ℕ, 60≤B →
  let M := 2431 * Nat.factorial 18
  let A := M * B.factorial
  let n (u : ℕ) := M*(B.factorial*(u+1))-1
  let q (u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let S := (range T).filter fun u => ∀ i∈range 18, ∀ p : ℕ,
    p.Prime → B<p → p∣q u i → p^2 ≤ n u+n u
  36*(T/B+Nat.sqrt (A*T)+1) < S.card →
  69≤B ∧ (216<B ∨ (Real.log ((A*T:ℕ):ℝ))^2 < 40000*(A:ℝ))) ∧
  ∀ B : ℕ, 60≤B → ∃ L : ℕ, ∀ T≥L,
    let M := 2431 * Nat.factorial 18
    let n (u : ℕ) := M*(B.factorial*(u+1))-1
    let q (u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
    let h := 2*Nat.log 2 B+15
    let bands := (range (2*h)).biUnion fun j => (range T).filter fun u =>
      ∃ i<18, ∃ p : ℕ, p.Prime ∧ B<p ∧ p∣q u i ∧ p^(j+2)≤1024*n u ∧ n u≤1024*p^(j+2)
    (2*B)*bands.card ≤ T


/-- At fixed B only finitely many horizons have a dense boundary strip. For them,
bound the obstructing primes above T^(1/h) using the finite digit criterion. -/
def H2 : Prop := ∀ B T : ℕ,
  let M := 2431 * Nat.factorial 18
  let A := M * B.factorial
  let n (u : ℕ) := M*(B.factorial*(u+1))-1
  let q (u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let S := (range T).filter fun u => ∀ i∈range 18, ∀ p : ℕ,
    p.Prime → B<p → p∣q u i → p^2 ≤ n u+n u
  let h := 2*Nat.log 2 B+15
  let bands := (range (2*h)).biUnion fun j => (range T).filter fun u =>
    ∃ i<18, ∃ p : ℕ, p.Prime ∧ B<p ∧ p∣q u i ∧ p^(j+2)≤1024*n u ∧ n u≤1024*p^(j+2)
  let R := S.filter fun u => ∃ i<18, ∃ p : ℕ, p.Prime ∧ B<p ∧ p∣q u i ∧
    T<p^h ∧ p^2≤n u ∧ Nat.log p (2*n u)=Nat.log p (n u) ∧
    ∀ j < Nat.log p (n u)-1, 2*((((i+1)*(q u i/p))/p^j)%p)<p
  (69≤B ∧ (216<B ∨ (Real.log ((A*T:ℕ):ℝ))^2 < 40000*(A:ℝ))) → 36*(T/B+Nat.sqrt (A*T)+1) < S.card →
  ¬ (2*B)*bands.card ≤ T → R.card+T/(2*B) ≤ S.card/2


/-- Outside the boundary strip, test large primes in the strict interior of
successive power intervals. Only the m−1 lowest digits of (i+1)q_i/p
enter; for m=2 the test is a single residue modulo p. A prime cofactor
forces n≤722p² and hence never enters this branch. -/
def H3 : Prop := ∀ B T : ℕ,
  let M := 2431 * Nat.factorial 18
  let A := M * B.factorial
  let n (u : ℕ) := M*(B.factorial*(u+1))-1
  let q (u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let S := (range T).filter fun u => ∀ i∈range 18, ∀ p : ℕ,
    p.Prime → B<p → p∣q u i → p^2 ≤ n u+n u
  let h := 2*Nat.log 2 B+15
  let bands := (range (2*h)).biUnion fun j => (range T).filter fun u =>
    ∃ i<18, ∃ p : ℕ, p.Prime ∧ B<p ∧ p∣q u i ∧ p^(j+2)≤1024*n u ∧ n u≤1024*p^(j+2)
  let I := S.filter fun u => ∃ i<18, ∃ p : ℕ, p.Prime ∧ B<p ∧ p∣q u i ∧
    T<p^h ∧ ∃ m : ℕ, 2 ≤ m ∧ m<2*h ∧ 1024*p^m<n u ∧ 1024*n u<p^(m+1) ∧
      (2≤q u i/p ∧ ¬ (q u i/p).Prime) ∧
      ∀ j < m-1, 2*((((i+1)*(q u i/p))/p^j)%p)<p
  (69≤B ∧ (216<B ∨ (Real.log ((A*T:ℕ):ℝ))^2 < 40000*(A:ℝ))) → 36*(T/B+Nat.sqrt (A*T)+1) < S.card →
  (2*B)*bands.card ≤ T → I.card+T/B ≤ S.card/2


section

private theorem digit_mod (p c R r : ℕ) (hr : r ≤ R) :
    (c % p ^ (R + 1) / p ^ r) % p = (c / p ^ r) % p := by
  have hsplit : p ^ (R + 1) = p ^ r * p ^ (R + 1 - r) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

private theorem box_card (p i : ℕ) (hp : 0 < p) (R : ℕ) :
    ((range (p ^ (R + 1))).filter fun c =>
        c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p).card ≤ ((p + 1) / 2) ^ R := by
  induction R with
  | zero =>
    rw [pow_zero]
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha1, ha2, -⟩ := mem_filter.mp ha
    obtain ⟨hb1, hb2, -⟩ := mem_filter.mp hb
    rw [mem_range, zero_add, pow_one] at ha1 hb1
    rw [Nat.mod_eq_of_lt ha1] at ha2
    rw [Nat.mod_eq_of_lt hb1] at hb2
    omega
  | succ R ih =>
    have hq : 0 < p ^ (R + 1) := pow_pos hp _
    refine le_trans (card_le_card_of_injOn
      (t := ((range (p ^ (R + 1))).filter fun c =>
        c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p) ×ˢ
          range ((p + 1) / 2))
      (fun c => (c % p ^ (R + 1), c / p ^ (R + 1))) ?_ ?_) ?_
    · intro c hc
      obtain ⟨hc1, hc2, hc3⟩ := mem_filter.mp hc
      rw [mem_range] at hc1
      have hdlt : c / p ^ (R + 1) < p := by
        apply Nat.div_lt_of_lt_mul
        rw [← pow_succ]
        exact hc1
      have htop := hc3 R (mem_range.mpr (Nat.lt_succ_self R))
      rw [Nat.mod_eq_of_lt hdlt] at htop
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_, ?_⟩,
        mem_range.mpr (show c / p ^ (R + 1) < (p + 1) / 2 by omega)⟩
      · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero R))]
        exact hc2
      · intro r hr
        rw [mem_range] at hr
        rw [digit_mod p c R (r + 1) (by omega)]
        exact hc3 r (mem_range.mpr (by omega))
    · intro a _ b _ hab
      have h1 : a % p ^ (R + 1) = b % p ^ (R + 1) := congrArg Prod.fst hab
      have h2 : a / p ^ (R + 1) = b / p ^ (R + 1) := congrArg Prod.snd hab
      rw [← Nat.mod_add_div a (p ^ (R + 1)), ← Nat.mod_add_div b (p ^ (R + 1)), h1, h2]
    · rw [card_product, card_range, pow_succ]
      exact Nat.mul_le_mul_right _ ih

private theorem digits :
  let nocarry (p n : ℕ) : Prop := ∀ a : ℕ, 2 ≤ a → n % p^a + n % p^a < p^a
  ∀ {p n r : ℕ} (hn : nocarry p n),
  2*((n / p^(r+1)) % p) < p := by
  intro nocarry p n r hn
  have h := hn (r+2) (by omega)
  have e := Nat.mod_mul (x := n) (a := p^(r+1)) (b := p)
  rw [show p^(r+2) = p^(r+1)*p by ring] at h
  rw [e] at h
  by_contra! bad
  have t := Nat.mul_le_mul_left (p^(r+1)) bad
  rw [two_mul, Nat.mul_add] at t
  exact (not_le_of_gt h) (t.trans (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _)))

private theorem progressive_bound :
  let nocarry (p n : ℕ) : Prop := ∀ a : ℕ, 2 ≤ a → n % p^a + n % p^a < p^a
  ∀ (X A D i p s : ℕ) (hp : p.Prime) (hc : p.Coprime A),
  ((range X).filter fun u => (A*u+D)%p=i ∧ nocarry p (A*u+D)).card ≤
        ((p+1)/2)^s * (X/p^(s+1)+1) := by
  intro nocarry X A D i p s hp hc
  classical
  let q := p^(s+1)
  have hq : 0 < q := pow_pos hp.pos _
  let Box := (range q).filter fun c => c%p=i ∧ ∀ r ∈ range s, 2*((c/p^(r+1))%p)<p
  have hb : Box.card ≤ ((p+1)/2)^s := box_card p i hp.pos s
  trans (Box ×ˢ range (X/q+1)).card
  · apply card_le_card_of_injOn (fun u => ((A*u+D)%q,u/q))
    · intro u hu
      obtain ⟨hlt,hres,hn⟩ := mem_filter.mp hu
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),?_,?_⟩,
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hlt).le))⟩
      · exact (Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : s+1 ≠ 0))).trans hres
      · intro r hr
        rw [show q=p^(s+1) by rfl, digit_mod p _ s (r+1) (by simpa using mem_range.mp hr)]
        exact digits hn
    · intro u _ v _ he
      have hr : A*u+D ≡ A*v+D [MOD q] := congrArg Prod.fst he
      have ht : u/q = v/q := congrArg Prod.snd he
      have ha : A*u ≡ A*v [MOD q] := Nat.ModEq.add_right_cancel' D hr
      have hres := Nat.ModEq.cancel_left_of_coprime (hc.pow_left (s+1)) ha
      have hu := Nat.mod_add_div u q
      have hv := Nat.mod_add_div v q
      change u%q = v%q at hres
      rw [hres,ht] at hu
      exact hu.symm.trans hv
  · rw [card_product,card_range]
    exact Nat.mul_le_mul_right _ hb

private theorem factorial_budget (N : ℕ) (P : Finset ℕ) (hP : P ⊆ N.factorial.primeFactors) :
    ∑ p ∈ P, ((N/p : ℕ):ℝ) * Real.log p ≤ (N:ℝ) * Real.log N := by
  let f := N.factorial
  have each (p : ℕ) (hpP : p ∈ P) : ((N/p : ℕ):ℝ) * Real.log p ≤ (f.factorization p : ℝ) * Real.log p := by
    have hp := Nat.prime_of_mem_primeFactors (hP hpP)
    have divBound : N/p ≤ f.factorization p := by
      rw [show f = N.factorial by rfl, Nat.factorization_factorial hp (show Nat.log p N < Nat.log p N + 2 by omega)]
      simpa using (single_le_sum (f := fun i => N/p^i) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Ico 1 (Nat.log p N+2) by simp))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast divBound) (Real.log_nonneg (by exact_mod_cast hp.one_le))
  have nz : f ≠ 0 := Nat.factorial_ne_zero _
  have prodEq : (f:ℝ) = ∏ p ∈ f.primeFactors, (p:ℝ)^(f.factorization p) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization nz
  have logEq := congrArg Real.log prodEq
  rw [Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))] at logEq
  simp only [Real.log_pow] at logEq
  calc
    _ ≤ _ := sum_le_sum each
    _ ≤ ∑ p ∈ f.primeFactors, (f.factorization p:ℝ)*Real.log p := sum_le_sum_of_subset_of_nonneg hP
      (fun p hp _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)))
    _ = Real.log f := logEq.symm
    _ ≤ Real.log ((N:ℝ)^N) := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero nz)
      (by exact_mod_cast Nat.factorial_le_pow N)
    _ = _ := Real.log_pow ..

private theorem prime_shell (X j : ℕ) (hX : 2 ≤ X) (hj : 2 ≤ j) :
    ∑ p ∈ (Finset.range (X+1)).filter (fun p => p.Prime ∧ 17 < p ∧ Nat.log p X = j),
      (1:ℝ)/(p:ℝ) ≤ 4 := by
  classical
  let P := (range (X+1)).filter (fun p => p.Prime ∧ 17 < p ∧ Nat.log p X = j)
  change ∑ p ∈ P, (1:ℝ)/p ≤ 4
  rcases P.eq_empty_or_nonempty with he | hP
  · simp [he]
  let Z := P.max' hP
  have mem {p : ℕ} (h : p ∈ P) := (mem_filter.mp h).2
  have hz := mem (P.max'_mem hP)
  have zpos : 0 < (Z : ℝ) := by exact_mod_cast hz.1.pos
  have lpos : 0 < Real.log Z := Real.log_pos (by exact_mod_cast hz.1.one_lt)
  have budget := factorial_budget Z P (fun p hp => Nat.mem_primeFactors.mpr
    ⟨(mem hp).1, Nat.dvd_factorial (mem hp).1.pos (P.le_max' p hp), Nat.factorial_ne_zero _⟩)
  have each (p : ℕ) (hp : p ∈ P) : (1:ℝ)/p * (Z * Real.log Z) ≤ 4 * (((Z/p : ℕ):ℝ) * Real.log p) := by
    obtain ⟨prime, _, hlog⟩ := mem hp
    have hpZ : p ≤ Z := P.le_max' p hp
    have sq : Z ≤ p^2 := by
      apply (Nat.pow_le_pow_iff_left (by omega : j ≠ 0)).mp
      calc
        Z^j ≤ X := by simpa only [← hz.2.2] using Nat.pow_log_le_self Z (by omega : X ≠ 0)
        _ ≤ p^(j+1) := by simpa only [← hlog] using (Nat.lt_pow_succ_log_self prime.one_lt X).le
        _ ≤ (p^2)^j := by rw [← pow_mul]; exact Nat.pow_le_pow_right prime.pos (by omega)
    have lp : Real.log Z ≤ 2 * Real.log p := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using
        (Real.log_le_log zpos (by exact_mod_cast sq : (Z:ℝ) ≤ (p:ℝ)^2))
    have pp : 0 < (p:ℝ) := by exact_mod_cast prime.pos
    have floorBound : (Z:ℝ)/p ≤ 2 * ((Z/p : ℕ):ℝ) := by
      apply (div_le_iff₀ pp).mpr
      have hq := Nat.div_pos hpZ prime.pos
      have hm := Nat.mod_lt Z prime.pos
      have hd := Nat.mod_add_div Z p
      exact_mod_cast (show Z ≤ 2 * (Z/p) * p by nlinarith [Nat.mul_le_mul_right p hq])
    calc
      _ = ((Z:ℝ)/p) * Real.log Z := by ring
      _ ≤ (2 * ((Z/p : ℕ):ℝ)) * (2 * Real.log p) := mul_le_mul floorBound lp lpos.le (by positivity)
      _ = _ := by ring
  apply (le_of_mul_le_mul_right · (mul_pos zpos lpos))
  calc
    _ = ∑ p ∈ P, (1:ℝ)/p * (Z * Real.log Z) := Finset.sum_mul ..
    _ ≤ _ := sum_le_sum each
    _ = 4 * ∑ p ∈ P, ((Z/p : ℕ):ℝ) * Real.log p := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left budget (by norm_num)

private theorem progression_shell_term :
  let nocarry (p n : ℕ) : Prop := ∀ a : ℕ, 2 ≤ a → n % p^a + n % p^a < p^a
  ∀ (X A D i p j : ℕ) (hp : p.Prime) (hb : 17 < p)
      (cop : p.Coprime A) (hj : 2 ≤ j) (hc : p^j ≤ X),
  (((range X).filter fun u => (A*u+D)%p=i ∧ nocarry p (A*u+D)).card : ℝ) ≤
        (2*(X:ℝ)/p)*(10/19:ℝ)^(j-1) := by
  intro nocarry X A D i p j hp hb cop hj hc
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let q := p^(s+1)
  let top := X/q+1
  have hc' : q ≤ X := hc
  have hnat := progressive_bound X A D i p s hp cop
  have hpR : (0:ℝ) < p := by exact_mod_cast hp.pos
  have htopN : top*q ≤ 2*X := by
    dsimp [top]; rw [Nat.add_mul, one_mul]; linarith [Nat.div_mul_le_self X q]
  have htopR : (top:ℝ)*(p:ℝ)^(s+1) ≤ 2*(X:ℝ) := by exact_mod_cast htopN
  have h19 : 19 ≤ p := by
    by_contra! h
    have : p = 18 := by omega
    subst p; exact (by decide : ¬ Nat.Prime 18) hp
  have hbaseN : 19*((p+1)/2) ≤ 10*p := by omega
  have hbase : (((p+1)/2 : ℕ):ℝ) ≤ (10/19:ℝ)*p := by
    have : (19:ℝ)*(((p+1)/2 : ℕ):ℝ) ≤ 10*p := by exact_mod_cast hbaseN
    linarith
  rw [Nat.succ_sub_one]
  calc
    _ ≤ (((p+1)/2 : ℕ):ℝ)^s * (top:ℝ) := by exact_mod_cast hnat
    _ ≤ ((10/19:ℝ)*p)^s * top := by gcongr
    _ = (top*(p:ℝ)^(s+1)) * ((10/19:ℝ)^s / p) := by
      rw [mul_pow, pow_succ]; field_simp
    _ ≤ (2*(X:ℝ)) * ((10/19:ℝ)^s / p) := by gcongr
    _ = _ := by ring

private theorem progression_tail_bound :
  let nocarry (p n : ℕ) : Prop := ∀ a : ℕ, 2 ≤ a → n % p^a + n % p^a < p^a
  let progressionTail (X h A D i : ℕ) := (range X).filter fun u => ∃ p : ℕ,
    p.Prime ∧ 17 < p ∧ p^h ≤ X ∧ p.Coprime A ∧ (A*u+D)%p=i ∧ nocarry p (A*u+D)
  let M : ℕ := 2431 * Nat.factorial 18
  ∀ (X h A D i : ℕ) (hX : 2 ≤ X) (hh : 2 ≤ h),
  ((progressionTail X h A D i).card : ℝ) ≤ (152/9:ℝ)*X*(10/19:ℝ)^(h-1) := by
  intro nocarry progressionTail M X h A D i hX hh
  let P := fun j => (range (X+1)).filter fun p => p.Prime ∧ 17 < p ∧ Nat.log p X = j ∧ p.Coprime A
  let M := fun p => (range X).filter fun u => (A*u+D)%p=i ∧ nocarry p (A*u+D)
  let K := range (X+1)
  let U := fun k => (P (h+k)).biUnion M
  have incl : progressionTail X h A D i ⊆ K.biUnion U := by
    intro x hx
    obtain ⟨hxX,p,hp,hb,hpow,cop,hd,hno⟩ := mem_filter.mp hx
    have hj := Nat.le_log_of_pow_le hp.one_lt hpow
    have hjX := Nat.log_le_self p X
    have hpX : p ≤ X := (Nat.le_self_pow (by omega : h ≠ 0) p).trans hpow
    exact mem_biUnion.mpr ⟨Nat.log p X-h, mem_range.mpr (by omega), mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hb,by omega,cop⟩,mem_filter.mpr ⟨hxX,hd,hno⟩⟩⟩
  let r : ℝ := 10/19
  have ps (j : ℕ) (hj : 2 ≤ j) : ∑ p ∈ P j, (1:ℝ)/(p:ℝ) ≤ 4 := by
    apply le_trans _ (prime_shell X j hX hj)
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hm,pr,b,hlog,_⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hm,pr,b,hlog⟩
    · intro p _ _
      positivity
  have shell (k : ℕ) : ((U k).card : ℝ) ≤ 8*X*r^(h-1)*r^k := by
    let j := h+k
    have hj : 2 ≤ j := by dsimp [j]; omega
    calc ((U k).card : ℝ) ≤ ∑ p ∈ P j, ((M p).card : ℝ) := by exact_mod_cast (card_biUnion_le (s:=P j) (t:=M))
      _ ≤ ∑ p ∈ P j, (2*(X:ℝ)*r^(j-1))*(1/(p:ℝ)) := by
        apply sum_le_sum; intro p hm
        obtain ⟨_,hp,hb,he,cop⟩ := mem_filter.mp hm
        have hpow := Nat.pow_log_le_self p (by omega : X ≠ 0)
        rw [he] at hpow
        calc ((M p).card : ℝ) ≤ (2*(X:ℝ)/p)*r^(j-1) := progression_shell_term X A D i p j hp hb cop hj hpow
          _ = _ := by ring
      _ = (2*(X:ℝ)*r^(j-1)) * ∑ p ∈ P j, (1:ℝ)/p := (mul_sum ..).symm
      _ ≤ (2*(X:ℝ)*r^(j-1))*4 := mul_le_mul_of_nonneg_left (ps j hj) (by dsimp [r]; positivity)
      _ = _ := by rw [show j-1 = h-1+k by dsimp [j]; omega, pow_add]; ring
  have hg := (summable_geometric_of_lt_one (by norm_num : 0 ≤ r) (by norm_num : r < 1)).sum_le_tsum K
    (fun i _ => pow_nonneg (by norm_num : 0 ≤ r) i)
  rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ r) (by norm_num : r < 1)] at hg
  calc ((progressionTail X h A D i).card : ℝ) ≤ ((K.biUnion U).card : ℝ) := by exact_mod_cast card_le_card incl
    _ ≤ ∑ k ∈ K, ((U k).card : ℝ) := by exact_mod_cast (card_biUnion_le (s:=K) (t:=U))
    _ ≤ ∑ k ∈ K, 8*X*r^(h-1)*r^k := sum_le_sum fun k _ => shell k
    _ = 8*X*r^(h-1)* ∑ k ∈ K, r^k := (mul_sum ..).symm
    _ ≤ 8*X*r^(h-1)*(1-r)⁻¹ := mul_le_mul_of_nonneg_left hg (by dsimp [r]; positivity)
    _ = _ := by dsimp [r]; ring

private theorem coefficient :
  let depth (B : ℕ) := 2*Nat.log 2 B+15
  ∀ (B : ℕ),
  304*(B:ℝ)*(10/19:ℝ)^(depth B-1) ≤ 1/2 := by
  intro depth B
  let l := Nat.log 2 B
  have hb : (B:ℝ) ≤ (2:ℝ)^(l+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) B).le
  have power : (2:ℝ)^l*((10/19:ℝ)^2)^l ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have step : depth B-1=2*l+14 := by rfl
  rw [step,pow_add,pow_mul]
  calc
    _ ≤ 304*((2:ℝ)^(l+1))*(((10/19:ℝ)^2)^l*(10/19:ℝ)^14) := by gcongr
    _ = (608*(10/19:ℝ)^14)*((2:ℝ)^l*((10/19:ℝ)^2)^l) := by rw [pow_succ]; ring
    _ ≤ (608*(10/19:ℝ)^14)*1 := mul_le_mul_of_nonneg_left power (by positivity)
    _ ≤ _ := by norm_num

private theorem eighteen_offsets :
  let nocarry (p n : ℕ) : Prop := ∀ a : ℕ, 2 ≤ a → n % p^a + n % p^a < p^a
  let progressionTail (X h A D i : ℕ) := (range X).filter fun u => ∃ p : ℕ,
    p.Prime ∧ 17 < p ∧ p^h ≤ X ∧ p.Coprime A ∧ (A*u+D)%p=i ∧ nocarry p (A*u+D)
  let depth (B : ℕ) := 2*Nat.log 2 B+15
  ∀ (T B A D : ℕ) (hT : 2 ≤ T),
  2*B*((range 18).biUnion (fun i => progressionTail T (depth B) A D i)).card ≤ T := by
  intro nocarry progressionTail depth T B A D hT
  have bound : (((range 18).biUnion (fun i => progressionTail T (depth B) A D i)).card:ℝ)
      ≤ 18*((152/9:ℝ)*T*(10/19:ℝ)^(depth B-1)) := by
    calc
      _ ≤ ∑ i ∈ range 18, ((progressionTail T (depth B) A D i).card:ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _i ∈ range 18, (152/9:ℝ)*T*(10/19:ℝ)^(depth B-1) :=
        sum_le_sum (fun i _ => progression_tail_bound T (depth B) A D i hT (by unfold depth; omega))
      _ = _ := by simp
  have hc := mul_le_mul_of_nonneg_right (coefficient B) (Nat.cast_nonneg (α := ℝ) T)
  have hh := mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 2*(B:ℝ))
  exact_mod_cast (show 2*(B:ℝ)*((range 18).biUnion (fun i => progressionTail T (depth B) A D i)).card ≤ T by
    linarith only [hc,hh])

private theorem endpoint_eq :
  let M : ℕ := 2431 * Nat.factorial 18
  let scale (B : ℕ) := M * B.factorial
  let endpoint (B u : ℕ) := M*(B.factorial*(u+1))-1
  ∀ (B u : ℕ),
  endpoint B u = scale B*u+(scale B-1) := by
  intro M scale endpoint B u
  have pos : 0 < scale B := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  change M*(B.factorial*(u+1))-1 = scale B*u+(scale B-1)
  rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
  change scale B*u + scale B-1 = scale B*u+(scale B-1)
  omega

private theorem scale_coprime :
  let M : ℕ := 2431 * Nat.factorial 18
  let scale (B : ℕ) := M * B.factorial
  ∀ {B p : ℕ} (hp : p.Prime) (hB : 60 ≤ B) (hlt : B < p),
  p.Coprime (scale B) := by
  intro M scale B p hp hB hlt
  rw [hp.coprime_iff_not_dvd]
  intro hd
  rcases hp.dvd_mul.mp hd with hM | hf
  · have hdvd : M ∣ (Nat.factorial 18)^2 := by decide +kernel
    have small := hp.dvd_factorial.mp (hp.dvd_of_dvd_pow (hM.trans hdvd))
    omega
  · have small := hp.dvd_factorial.mp hf
    omega

private theorem endpoint_mod :
  let M : ℕ := 2431 * Nat.factorial 18
  let endpoint (B u : ℕ) := M*(B.factorial*(u+1))-1
  let quotient (B u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  ∀ {B u i p : ℕ} (hi : i < 18) (hp : 34 < p)
      (hd : p ∣ quotient B u i),
  endpoint B u % p = i := by
  intro M endpoint quotient B u i p hi hp hd
  have dM : i+1 ∣ M := (Nat.dvd_factorial (by omega) (by omega : i+1 ≤ 18)).trans
    (dvd_mul_left _ _)
  have d1 := Nat.mul_div_cancel' dM
  have Mpos : 18 ≤ M := by decide
  have mdiv : 0 < M/(i+1) := Nat.div_pos (by omega) (by omega)
  have nz := Nat.mul_pos mdiv (Nat.mul_pos (Nat.factorial_pos B) (Nat.succ_pos u))
  change 0 < M/(i+1)*(B.factorial*(u+1)) at nz
  obtain ⟨w,hw⟩ := hd
  change M/(i+1)*(B.factorial*(u+1))-1 = p*w at hw
  have hq : M/(i+1)*(B.factorial*(u+1)) = p*w+1 := by omega
  have hm : M*(B.factorial*(u+1))=(i+1)*(p*w+1) := by rw [← hq, ← Nat.mul_assoc (i+1), d1]
  change (M*(B.factorial*(u+1))-1)%p=i
  rw [hm,show (i+1)*(p*w+1) = i + p*((i+1)*w)+1 by ring]
  simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show i < p by omega)]

private theorem exact_small_prime_bound :
  let nocarry (p n : ℕ) : Prop := ∀ a : ℕ, 2 ≤ a → n % p^a + n % p^a < p^a
  let depth (B : ℕ) := 2*Nat.log 2 B+15
  let M : ℕ := 2431 * Nat.factorial 18
  let scale (B : ℕ) := M * B.factorial
  let endpoint (B u : ℕ) := M*(B.factorial*(u+1))-1
  let quotient (B u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let badAt (T B : ℕ) (test : ℕ → ℕ → Prop) : Finset ℕ :=
    (range T).filter fun u => ∃ i < 18, ∃ p : ℕ, p.Prime ∧ B < p ∧
      p ∣ quotient B u i ∧ test p u ∧ nocarry p (endpoint B u)
  ∀ (T B : ℕ) (hT : 2 ≤ T) (hB : 60 ≤ B),
  2*B*(badAt T B (fun p _ => p^(depth B) ≤ T)).card ≤ T := by
  intro nocarry depth M scale endpoint quotient badAt T B hT hB
  classical
  apply le_trans _ (eighteen_offsets T B (scale B) (scale B-1) hT)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro u hu
  unfold badAt at hu
  simp only [mem_filter] at hu
  obtain ⟨hu,i,hi,p,hp,hlt,hd,trunc,hno⟩ := hu
  refine mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨hu,p,hp,by omega,trunc,
    scale_coprime hp hB hlt,?_,?_⟩⟩
  · rw [← endpoint_eq]; exact endpoint_mod hi (by omega) hd
  · rwa [← endpoint_eq]

private theorem horizon :
  let M : ℕ := 2431 * Nat.factorial 18
  let scale (B : ℕ) := M * B.factorial
  let endpoint (B u : ℕ) := M*(B.factorial*(u+1))-1
  let quotient (B u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let smooth (T B : ℕ) : Finset ℕ := (range T).filter fun u =>
    ∀ i ∈ range 18, ∀ p : ℕ, p.Prime → B < p → p ∣ quotient B u i →
      p^2 ≤ endpoint B u + endpoint B u
  let threshold (T B : ℕ) := 36*(T/B+Nat.sqrt (scale B*T)+1)
  ∀ (T B : ℕ) (hs : threshold T B < (smooth T B).card),
  2 ≤ T ∧ scale B ≤ T := by
  intro M scale endpoint quotient smooth threshold T B hs
  have upper := (card_filter_le _ _ : (smooth T B).card ≤ (range T).card)
  rw [card_range] at upper
  change (smooth T B).card ≤ T at upper
  unfold threshold at hs
  have cutoff : T/B + Nat.sqrt (scale B*T)+1 < T := lt_of_le_of_lt
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 36)) (hs.trans_le upper)
  have first := Nat.le_add_left (Nat.sqrt (scale B*T)) (T/B)
  have positive := Nat.zero_le (T/B)
  refine ⟨by omega,?_⟩
  by_contra! h
  have sq : T ≤ Nat.sqrt (scale B*T) := Nat.le_sqrt'.mpr (by
    simpa [sq] using Nat.mul_le_mul_right T h.le)
  omega

private theorem truncated_iff :
  let nocarry (p n : ℕ) : Prop := ∀ a : ℕ, 2 ≤ a → n % p^a + n % p^a < p^a
  let truncated (p n h : ℕ) := ∀ a ∈ Icc 2 (2*h), n%p^a+n%p^a < p^a
  ∀ {p n h T : ℕ} (hp : 2 ≤ p) (hn : n ≤ T^2) (ht : T < p^h),
  nocarry p n ↔ truncated p n h := by
  intro nocarry truncated p n h T hp hn ht
  constructor
  · exact fun w a ha => w a (mem_Icc.mp ha).1
  · intro w a ha
    by_cases hh : a ≤ 2*h
    · exact w a (mem_Icc.mpr ⟨ha,hh⟩)
    have e : T^2 < p^(2*h) := by
      rw [Nat.mul_comm 2 h,pow_mul]
      exact Nat.pow_lt_pow_left ht (by decide)
    have e2 : 2*T^2 < p^(2*h+1) := by
      calc
        2*T^2 < 2*p^(2*h) := Nat.mul_lt_mul_of_pos_left e (by decide)
        _ ≤ p*p^(2*h) := Nat.mul_le_mul_right _ hp
        _ = _ := (pow_succ' p (2*h)).symm
    have hi := Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 2*h+1 ≤ a)
    have rem := Nat.mod_le n (p^a)
    omega

private theorem no_log_jump :
  let nocarry (p n : ℕ) : Prop := ∀ a : ℕ, 2 ≤ a → n % p^a + n % p^a < p^a
  ∀ {n p : ℕ} (hp : p.Prime) (hs : p^2 ≤ 2*n)
      (h : nocarry p n),
  Nat.log p (2*n) = Nat.log p n ∧ p^2 ≤ n := by
  intro nocarry n p hp hs h
  have positive : 0 < n := by
    by_contra! hn
    have hp2 := Nat.pow_pos hp.pos (n := 2)
    omega
  have no (a : ℕ) (ha : 2 ≤ a) (bound : p^a ≤ 2*n) : p^a ≤ n := by
    by_contra! lo
    have t := h a ha
    rw [Nat.mod_eq_of_lt lo] at t
    omega
  have lo := Nat.le_log_of_pow_le hp.one_lt hs
  have hi := Nat.pow_log_le_self p (show 2*n ≠ 0 by omega)
  have lower := Nat.le_log_of_pow_le hp.one_lt (no _ lo hi)
  exact ⟨Nat.le_antisymm lower (Nat.log_monotone (by omega)),no _ le_rfl hs⟩

private theorem residual_bound :
  let nocarry (p n : ℕ) : Prop := ∀ a : ℕ, 2 ≤ a → n % p^a + n % p^a < p^a
  let depth (B : ℕ) := 2*Nat.log 2 B+15
  let M : ℕ := 2431 * Nat.factorial 18
  let scale (B : ℕ) := M * B.factorial
  let endpoint (B u : ℕ) := M*(B.factorial*(u+1))-1
  let quotient (B u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let badAt (T B : ℕ) (test : ℕ → ℕ → Prop) : Finset ℕ :=
    (range T).filter fun u => ∃ i < 18, ∃ p : ℕ, p.Prime ∧ B < p ∧
      p ∣ quotient B u i ∧ test p u ∧ nocarry p (endpoint B u)
  let smooth (T B : ℕ) : Finset ℕ := (range T).filter fun u =>
    ∀ i ∈ range 18, ∀ p : ℕ, p.Prime → B < p → p ∣ quotient B u i →
      p^2 ≤ endpoint B u + endpoint B u
  let threshold (T B : ℕ) := 36*(T/B+Nat.sqrt (scale B*T)+1)
  let truncated (p n h : ℕ) := ∀ a ∈ Icc 2 (2*h), n%p^a+n%p^a < p^a
  let restricted (T B : ℕ) : Finset ℕ := (smooth T B).filter fun u =>
    ∃ i < 18, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ quotient B u i ∧
      T < p^(depth B) ∧ p^2 ≤ endpoint B u ∧
      Nat.log p (2*endpoint B u) = Nat.log p (endpoint B u) ∧ truncated p (endpoint B u) (depth B)
  let failures (T B : ℕ) := (smooth T B).filter fun u =>
    ¬ ∀ i ∈ range 18, ∀ p : ℕ, p.Prime → B < p → p ∣ quotient B u i →
      ∃ a : ℕ, 2 ≤ a ∧ p^a ≤ endpoint B u%p^a+endpoint B u%p^a
  ∀ (T B : ℕ) (hb : 60 ≤ B) (hs : threshold T B < (smooth T B).card),
  (failures T B).card ≤ (restricted T B).card + T/(2*B) := by
  intro nocarry depth M scale endpoint quotient badAt smooth threshold truncated restricted failures T B hb hs
  classical
  have incl : failures T B ⊆ restricted T B ∪ badAt T B (fun p _ => p^(depth B) ≤ T) := by
    intro u hu
    unfold failures at hu
    simp only [mem_filter] at hu
    obtain ⟨sm,fail⟩ := hu
    push Not at fail
    obtain ⟨i,hi,p,hp,hlt,hd,hno⟩ := fail
    have nocar : nocarry p (endpoint B u) := hno
    have uu := sm
    unfold smooth at uu
    simp only [mem_filter,mem_range] at uu
    by_cases short : p^(depth B) ≤ T
    · apply mem_union_right
      unfold badAt
      simp only [mem_filter,mem_range]
      exact ⟨uu.1,i,mem_range.mp hi,p,hp,hlt,hd,short,nocar⟩
    · apply mem_union_left
      unfold restricted
      simp only [mem_filter]
      have e := no_log_jump hp (show p^2 ≤ 2*endpoint B u by
        simpa [two_mul] using uu.2 i (mem_range.mp hi) p hp hlt hd) nocar
      exact ⟨sm,i,mem_range.mp hi,p,hp,hlt,hd,Nat.lt_of_not_ge short,e.2,e.1,
        fun a ha => nocar a (mem_Icc.mp ha).1⟩
  have tail := exact_small_prime_bound T B (horizon T B hs).1 hb
  have tail' : (badAt T B (fun p _ => p^(depth B) ≤ T)).card ≤ T/(2*B) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 2*B)).mpr (by rw [Nat.mul_comm]; exact tail)
  exact (card_le_card incl).trans ((card_union_le ..).trans (Nat.add_le_add_left tail' _))

private theorem endpoint_lt :
  let M : ℕ := 2431 * Nat.factorial 18
  let scale (B : ℕ) := M * B.factorial
  let endpoint (B u : ℕ) := M*(B.factorial*(u+1))-1
  ∀ {B u T : ℕ} (hu : u < T),
  endpoint B u < scale B*T := by
  intro M scale endpoint B u T hu
  change M*(B.factorial*(u+1))-1 < scale B*T
  have hs : 0 < scale B := Nat.mul_pos (by decide) (Nat.factorial_pos B)
  have ht : 0 < scale B*(u+1) := Nat.mul_pos hs (by omega)
  have hl := Nat.mul_le_mul_left (scale B) (show u+1≤T by omega)
  rw [← Nat.mul_assoc]
  change scale B*(u+1)-1 < scale B*T
  omega

private theorem band_bound :
  let M : ℕ := 2431 * Nat.factorial 18
  let scale (B : ℕ) := M * B.factorial
  let endpoint (B u : ℕ) := M*(B.factorial*(u+1))-1
  let quotient (B u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let band (T B K H s : ℕ) := (range T).filter fun u =>
    ∃ i < 18, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ quotient B u i ∧
      p^(s+2) ≤ H*endpoint B u ∧ endpoint B u ≤ K*p^(s+2)
  ∀ (T B K H s : ℕ) (hB : 60 ≤ B),
  let Z := Nat.nthRoot (s+2) (H*(scale B*T));
      (band T B K H s).card ≤ 18*(Nat.primesLE Z).card*(K*Z^(s+1)/scale B+1) := by
  intro M scale endpoint quotient band T B K H s hB
  classical
  let A := scale B
  let Z := Nat.nthRoot (s+2) (H*(A*T))
  let P := (Nat.primesLE Z).filter fun p => B<p
  let cell (i p : ℕ) := (range T).filter fun u => (A*u+(A-1))%p=i ∧ endpoint B u ≤ K*p^(s+2)
  let d := K*Z^(s+1)/A+1
  have sA : 0<A := Nat.mul_pos (by decide) (Nat.factorial_pos B)
  have per (i p : ℕ) (hp : p ∈ P) : (cell i p).card ≤ d := by
    obtain ⟨hz,large⟩ := mem_filter.mp hp
    obtain ⟨below,prime⟩ := Nat.mem_primesLE.mp hz
    have cop := scale_coprime prime hB large
    have map (u : ℕ) (hu : u∈cell i p) : u/p ∈ range d := by
      obtain ⟨_,_,limit⟩ := mem_filter.mp hu
      have eq : endpoint B u = A*u+(A-1) := endpoint_eq B u
      rw [eq] at limit
      have h1 : A*u ≤ K*p^(s+2) := (Nat.le_add_right _ _).trans limit
      have h2 : (A*(u/p))*p ≤ (K*p^(s+1))*p := by
        calc
          _ = A*((u/p)*p) := by ring
          _ ≤ A*u := Nat.mul_le_mul_left _ (Nat.div_mul_le_self u p)
          _ ≤ K*p^(s+2) := h1
          _ = _ := by ring
      have small : (u/p)*A ≤ K*Z^(s+1) := (by
        rw [Nat.mul_comm]; exact (Nat.le_of_mul_le_mul_right h2 prime.pos).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left below (s+1))))
      exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le sA).mpr small))
    have inj : Set.InjOn (fun u : ℕ => u/p) (↑(cell i p) : Set ℕ) := by
      intro u hu v hv hdiv
      have hr : A*u+(A-1) ≡ A*v+(A-1) [MOD p] :=
        (mem_filter.mp hu).2.1.trans (mem_filter.mp hv).2.1.symm
      have hm := Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_right_cancel' _ hr)
      have hu' := Nat.mod_add_div u p
      have hv' := Nat.mod_add_div v p
      change u%p=v%p at hm
      change u/p=v/p at hdiv
      rw [hm,hdiv] at hu'
      exact hu'.symm.trans hv'
    simpa only [card_range] using card_le_card_of_injOn (fun u : ℕ => u/p) map inj
  have incl : band T B K H s ⊆ (range 18).biUnion (fun i => P.biUnion (cell i)) := by
    intro u hu
    unfold band at hu
    simp only [mem_filter,mem_range] at hu
    obtain ⟨ht,i,hi,p,prime,large,hd,sq,top⟩ := hu
    have hz : p≤Z := (Nat.le_nthRoot_iff (by omega)).mpr (sq.trans (Nat.mul_le_mul_left H (endpoint_lt ht).le))
    exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hz,prime⟩,large⟩,
        mem_filter.mpr ⟨mem_range.mpr ht,endpoint_eq B u ▸ endpoint_mod hi (by omega) hd,top⟩⟩⟩
  calc
    _ ≤ _ := card_le_card incl
    _ ≤ ∑ i ∈ range 18, (P.biUnion (cell i)).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range 18, P.card*d := sum_le_sum (fun i _ =>
      card_biUnion_le.trans ((sum_le_sum (fun p hp => per i p hp)).trans (by simp)))
    _ ≤ 18*(Nat.primesLE Z).card*d := by
      simp only [sum_const,card_range,nsmul_eq_mul]
      have hcard : P.card ≤ (Nat.primesLE Z).card := card_filter_le .. 
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right d (Nat.mul_le_mul_left 18 hcard)

private theorem prime_sparsity :
  let M : ℕ := 2431 * Nat.factorial 18
  ∀ (J : ℕ),
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m → J * m.primeCounting ≤ m := by
  intro M J
  have hev : ∀ᶠ x : ℝ in atTop, (J:ℝ)*(Nat.primeCounting ⌊x⌋₊:ℝ) ≤ x := by
    filter_upwards [Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one,
      Real.tendsto_log_atTop.eventually_ge_atTop ((Real.log 4+1)*(J:ℝ)),
      eventually_gt_atTop (1:ℝ)] with x hπ hlog hx
    have hpos := Real.log_pos hx
    have hp := (le_div_iff₀ hpos).mp hπ
    apply (mul_le_mul_iff_left₀ hpos).mp
    calc
      (J:ℝ)*(Nat.primeCounting ⌊x⌋₊:ℝ)*Real.log x =
          (J:ℝ)*((Nat.primeCounting ⌊x⌋₊:ℝ)*Real.log x) := by ring
      _ ≤ (J:ℝ)*((Real.log 4+1)*x) := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
      _ ≤ x*Real.log x := by
        have hy := mul_le_mul_of_nonneg_left hlog (show 0≤x by linarith)
        linarith
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨M, fun m hm => ?_⟩
  have h := hM m hm
  simpa only [Nat.floor_natCast, ←Nat.cast_mul, Nat.cast_le] using h

private theorem band_rare :
  let M : ℕ := 2431 * Nat.factorial 18
  let scale (B : ℕ) := M * B.factorial
  let endpoint (B u : ℕ) := M*(B.factorial*(u+1))-1
  let quotient (B u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let band (T B K H s : ℕ) := (range T).filter fun u =>
    ∃ i < 18, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ quotient B u i ∧
      p^(s+2) ≤ H*endpoint B u ∧ endpoint B u ≤ K*p^(s+2)
  ∀ (B K H s C : ℕ) (hb : 60 ≤ B) (hH : 0 < H),
  ∃ L : ℕ, ∀ T ≥ L, C*(band T B K H s).card ≤ T := by
  intro M scale endpoint quotient band B K H s C hb hH
  let A := scale B
  let J := H*A*(C*18*(K+1))
  obtain ⟨Z₀,cut⟩ := prime_sparsity J
  refine ⟨(max 1 Z₀)^(s+2),?_⟩
  intro T hT
  let Z := Nat.nthRoot (s+2) (H*(A*T))
  have apos : 0<A := Nat.mul_pos (by decide) (Nat.factorial_pos B)
  have amin : T ≤ H*(A*T) := (Nat.le_mul_of_pos_left _ apos).trans (Nat.le_mul_of_pos_left _ hH)
  have zz : max 1 Z₀ ≤ Z := (Nat.le_nthRoot_iff (by omega)).mpr (hT.trans amin)
  have pos : 0<Z := by omega
  have prime := cut Z (by omega)
  have pw : Z^(s+2) ≤ H*(A*T) := Nat.pow_nthRoot_le (Or.inl (by omega))
  have space : 1 ≤ Z^(s+1) := Nat.one_le_pow _ _ pos
  have coarse : K*Z^(s+1)/A+1 ≤ (K+1)*Z^(s+1) := by
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (Nat.div_le_self ..) space
  have card := band_bound T B K H s hb
  change (band T B K H s).card ≤ 18*(Nat.primesLE Z).card*(K*Z^(s+1)/A+1) at card
  rw [Nat.primesLE_card_eq_primeCounting] at card
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hH apos)
  calc
    H*A*(C*(band T B K H s).card) ≤ H*A*(C*(18*Z.primeCounting*((K+1)*Z^(s+1)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card.trans (Nat.mul_le_mul_left _ coarse)))
    _ = (J*Z.primeCounting)*Z^(s+1) := by dsimp [J]; ring
    _ ≤ Z*Z^(s+1) := Nat.mul_le_mul_right _ prime
    _ = Z^(s+2) := by ring
    _ ≤ H*A*T := by simpa only [Nat.mul_assoc] using pw

private theorem finite_bands_rare :
  let M : ℕ := 2431 * Nat.factorial 18
  let scale (B : ℕ) := M * B.factorial
  let endpoint (B u : ℕ) := M*(B.factorial*(u+1))-1
  let quotient (B u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let threshold (T B : ℕ) := 36*(T/B+Nat.sqrt (scale B*T)+1)
  let band (T B K H s : ℕ) := (range T).filter fun u =>
    ∃ i < 18, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ quotient B u i ∧
      p^(s+2) ≤ H*endpoint B u ∧ endpoint B u ≤ K*p^(s+2)
  ∀ (B K H m C : ℕ) (hb : 60 ≤ B) (hH : 0 < H),
  ∃ L : ℕ, ∀ T ≥ L, C*((range m).biUnion (band T B K H)).card ≤ T := by
  intro M scale endpoint quotient threshold band B K H m C hb hH
  classical
  choose threshold enough using fun s => band_rare B K H s (C*m) hb hH
  refine ⟨(range m).sup threshold,?_⟩
  intro T ht
  by_cases hm : m=0
  · simp [hm]
  have each s (hs : s ∈ range m) := enough s T ((le_sup hs).trans ht)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m by omega)
  calc
    m*(C*((range m).biUnion (band T B K H)).card) ≤ (C*m) * ∑ s ∈ range m, (band T B K H s).card := by
      rw [← Nat.mul_assoc,Nat.mul_comm m C]
      exact Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ s ∈ range m, (C*m)*(band T B K H s).card := Finset.mul_sum ..
    _ ≤ ∑ _s ∈ range m, T := sum_le_sum each
    _ = m*T := by simp

private theorem isolate_boundary :
  let depth (B : ℕ) := 2*Nat.log 2 B+15
  let M : ℕ := 2431 * Nat.factorial 18
  let scale (B : ℕ) := M * B.factorial
  let endpoint (B u : ℕ) := M*(B.factorial*(u+1))-1
  let quotient (B u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let smooth (T B : ℕ) : Finset ℕ := (range T).filter fun u =>
    ∀ i ∈ range 18, ∀ p : ℕ, p.Prime → B < p → p ∣ quotient B u i →
      p^2 ≤ endpoint B u + endpoint B u
  let threshold (T B : ℕ) := 36*(T/B+Nat.sqrt (scale B*T)+1)
  let truncated (p n h : ℕ) := ∀ a ∈ Icc 2 (2*h), n%p^a+n%p^a < p^a
  let restricted (T B : ℕ) : Finset ℕ := (smooth T B).filter fun u =>
    ∃ i < 18, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ quotient B u i ∧
      T < p^(depth B) ∧ p^2 ≤ endpoint B u ∧
      Nat.log p (2*endpoint B u) = Nat.log p (endpoint B u) ∧ truncated p (endpoint B u) (depth B)
  let band (T B K H s : ℕ) := (range T).filter fun u =>
    ∃ i < 18, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ quotient B u i ∧
      p^(s+2) ≤ H*endpoint B u ∧ endpoint B u ≤ K*p^(s+2)
  let interior (T B K : ℕ) := (smooth T B).filter fun u =>
    ∃ i < 18, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ quotient B u i ∧
      T < p^(depth B) ∧ ∃ m : ℕ, 2 ≤ m ∧ m < 2*depth B ∧
        K*p^m < endpoint B u ∧ K*endpoint B u < p^(m+1) ∧ truncated p (endpoint B u) (depth B)
  ∀ (T B K : ℕ) (hK : 0 < K) (hs : threshold T B < (smooth T B).card),
  restricted T B ⊆ interior T B K ∪ (range (2*depth B)).biUnion (band T B K K) := by
  intro depth M scale endpoint quotient smooth threshold truncated restricted band interior T B K hK hs
  classical
  intro u hu
  unfold restricted at hu
  simp only [mem_filter] at hu
  obtain ⟨sm,i,hi,p,hp,hB,hd,hiT,hsq,_,hh⟩ := hu
  have ht : u<T := mem_range.mp (mem_filter.mp sm).1
  let n := endpoint B u
  let m := Nat.log p n
  have npos : 0<n := lt_of_lt_of_le (Nat.pow_pos hp.pos (n:=2)) hsq
  have mlo : 2 ≤ m := Nat.le_log_of_pow_le hp.one_lt hsq
  have nmax : n ≤ T^2 := (endpoint_lt ht).le.trans (by
    simpa [sq] using Nat.mul_le_mul_right T (horizon T B hs).2)
  have below : n < p^(2*depth B) := nmax.trans_lt (by
    rw [Nat.mul_comm 2 (depth B),pow_mul]; exact Nat.pow_lt_pow_left hiT (by decide))
  have mhi : m < 2*depth B := Nat.log_lt_of_lt_pow npos.ne' below
  have klt : n ≤ K*n := Nat.le_mul_of_pos_left _ hK
  have powlo : p^m ≤ n := Nat.pow_log_le_self _ npos.ne'
  have powhi : n < p^(m+1) := Nat.lt_pow_succ_log_self hp.one_lt n
  by_cases inside : K*p^m<n ∧ K*n<p^(m+1)
  · apply mem_union_left
    unfold interior
    simp only [mem_filter]
    exact ⟨sm,i,hi,p,hp,hB,hd,hiT,m,mlo,mhi,inside.1,inside.2,hh⟩
  · apply mem_union_right
    have existsBand : ∃ j : ℕ, 2 ≤ j ∧ j ≤ 2*depth B ∧ p^j ≤ K*n ∧ n ≤ K*p^j := by
      by_cases first : K*p^m<n
      · exact ⟨m+1,by omega,by omega,le_of_not_gt (fun h => inside ⟨first,h⟩),
          powhi.le.trans (Nat.le_mul_of_pos_left _ hK)⟩
      · exact ⟨m,mlo,mhi.le,powlo.trans klt,le_of_not_gt first⟩
    obtain ⟨j,jlo,jhi,one,two⟩ := existsBand
    refine mem_biUnion.mpr ⟨j-2,mem_range.mpr (by omega),?_⟩
    unfold band
    simp only [mem_filter,mem_range]
    rw [Nat.sub_add_cancel jlo]
    exact ⟨ht,i,hi,p,hp,hB,hd,one,two⟩

private theorem congruence_count (c T d : ℕ) (hd : d.Coprime c) :
    ((range T).filter (fun u => c * (u + 1) ≡ 1 [MOD d])).card ≤ T / d + 1 := by
  rw [← card_range (T / d + 1)]
  apply card_le_card_of_injOn (fun u => u / d)
  · intro u hu
    have huT := mem_range.mp (mem_filter.mp hu).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro u hu v hv heq
    have hcong := ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm).cancel_left_of_coprime hd
    have hmod : u % d = v % d := Nat.ModEq.add_right_cancel' 1 hcong
    have hu' := Nat.mod_add_div u d
    have hv' := Nat.mod_add_div v d
    change u / d = v / d at heq
    rw [heq, hmod] at hu'
    omega

private theorem telescoping_count (T B L : ℕ) (hB : 0 < B) :
    (∑ j ∈ range L, (T / (B + j + 1) ^ 2 + 1)) + T / (B + L) ≤ T / B + L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    let d := B + L + 1
    have hd : 0 < d := by dsimp [d]; omega
    have hc : T / d ^ 2 * d ≤ T / d := (Nat.le_div_iff_mul_le hd).mpr (by
      rw [Nat.mul_assoc, ← sq]; exact Nat.div_mul_le_self _ _)
    have hp : 0 < B + L := by omega
    have ht : T / d ^ 2 + T / d ≤ T / (B + L) := (Nat.le_div_iff_mul_le hp).mpr (by
      have hdiv := Nat.div_mul_le_self T d
      change T / d * d ≤ T at hdiv
      calc
        _ = T / d ^ 2 * (B + L) + T / d * (B + L) := Nat.add_mul _ _ _
        _ ≤ T / d + T / d * (B + L) := Nat.add_le_add_right
          ((Nat.mul_le_mul_left _ (by dsimp [d]; omega : B + L ≤ d)).trans hc) _
        _ = T / d * d := by change _ = T / d * (B + L + 1); ring
        _ ≤ T := hdiv)
    change (∑ j ∈ range L, (T / (B + j + 1) ^ 2 + 1)) + (T / d ^ 2 + 1) + T / d ≤ T / B + (L + 1)
    omega

private theorem congr_of_dvd :
  let M : ℕ := 2431 * Nat.factorial 18
  let scale (B : ℕ) := M * B.factorial
  let endpoint (B u : ℕ) := M*(B.factorial*(u+1))-1
  ∀ {B u d : ℕ} (h : d∣endpoint B u),
  scale B*(u+1) ≡ 1 [MOD d] := by
  intro M scale endpoint B u d h
  have pos : 1 ≤ scale B*(u+1) := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.factorial_pos _)) (by omega)
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' pos]
  simpa [endpoint,scale,Nat.mul_assoc] using h

private theorem rough :
  let M : ℕ := 2431 * Nat.factorial 18
  let scale (B : ℕ) := M * B.factorial
  let endpoint (B u : ℕ) := M*(B.factorial*(u+1))-1
  ∀ {B u p : ℕ} (h : p ∈ (endpoint B u).primeFactors),
  B < p := by
  intro M scale endpoint B u p h
  by_contra! le
  have pr := Nat.prime_of_mem_primeFactors h
  have hf := Nat.dvd_factorial pr.pos le
  have ha : p ∣ scale B := dvd_mul_of_dvd_right hf _
  have both : p ∣ scale B*(u+1) := dvd_mul_of_dvd_left ha _
  have pos := Nat.mul_pos (Nat.mul_pos (by decide : 0 < M) (Nat.factorial_pos B)) (Nat.succ_pos u)
  have diff := Nat.dvd_of_mem_primeFactors h
  change p ∣ M*(B.factorial*(u+1))-1 at diff
  rw [← Nat.mul_assoc] at diff
  change p ∣ scale B*(u+1)-1 at diff
  have pair : p ∣ (scale B*(u+1)-1)+1 := by rwa [Nat.sub_add_cancel pos]
  exact pr.not_dvd_one ((Nat.dvd_add_right diff).mp pair)

private theorem square_exceptions :
  let M : ℕ := 2431 * Nat.factorial 18
  let scale (B : ℕ) := M * B.factorial
  let endpoint (B u : ℕ) := M*(B.factorial*(u+1))-1
  let row (A D : ℕ) (v : ℕ × ℕ) (u : ℕ) : Prop := (A*u+D)%v.1=v.2
  ∀ (T B : ℕ) (hb : 60 ≤ B),
  ∃ E : Finset ℕ, E.card ≤ T/B+Nat.sqrt (scale B*T)+1 ∧
        ∀ u < T, u∉E → Squarefree (endpoint B u) := by
  intro M scale endpoint row T B hb
  classical
  let L := Nat.sqrt (scale B*T)+1
  let hit (j : ℕ) := if (B+j+1).Prime then
    (range T).filter fun u => scale B*(u+1) ≡ 1 [MOD (B+j+1)^2] else ∅
  refine ⟨(range L).biUnion hit,?_,?_⟩
  · have row j : (hit j).card ≤ T/(B+j+1)^2+1 := by
      unfold hit
      split_ifs with pr
      · exact congruence_count _ _ _ ((scale_coprime pr hb (by omega)).pow_left _)
      · simp
    calc
      _ ≤ ∑ j ∈ range L, (hit j).card := card_biUnion_le
      _ ≤ ∑ j ∈ range L, (T/(B+j+1)^2+1) := sum_le_sum (fun j _ => row j)
      _ ≤ T/B+L := (Nat.le_add_right ..).trans (telescoping_count T B L (by omega))
      _ = _ := by dsimp [L]; omega
  · intro u ht he
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pr hs
    rw [← sq] at hs
    have pos : 0 < endpoint B u := by
      have hm : 2 ≤ scale B := (Nat.le_mul_of_pos_right M (Nat.factorial_pos B)).trans' (show 2 ≤ M by decide)
      have hu : scale B ≤ scale B*(u+1) := Nat.le_mul_of_pos_right (scale B) (Nat.succ_pos u)
      change 0 < M*(B.factorial*(u+1))-1
      rw [← Nat.mul_assoc]; change 0 < scale B*(u+1)-1
      exact Nat.sub_pos_of_lt (lt_of_lt_of_le (by omega : 1 < scale B) hu)
    have pd : p∣endpoint B u := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hs
    have big := rough (Nat.mem_primeFactors.mpr ⟨pr,pd,pos.ne'⟩)
    have root : p ≤ Nat.sqrt (scale B*T) := Nat.le_sqrt'.mpr
      ((Nat.le_of_dvd pos hs).trans (endpoint_lt ht).le)
    let j := p-(B+1)
    have je : B+j+1=p := by dsimp [j]; omega
    have jlt : j < L := by dsimp [j,L]; omega
    apply he
    refine mem_biUnion.mpr ⟨j,mem_range.mpr jlt,?_⟩
    unfold hit
    rw [je,if_pos pr]
    exact mem_filter.mpr ⟨mem_range.mpr ht, congr_of_dvd hs⟩

private theorem theta_upper (Z : ℕ) :
    (∑ p ∈ Nat.primesLE Z, Real.log p) ≤ Real.log 4 * Z := by
  rw [← Chebyshev.theta_eq_sum_primesLE_log]
  exact Chebyshev.theta_le_log4_mul_x (by positivity)

private theorem prime_weight (Z : ℕ) (hz : 0 < Z) (P : Finset ℕ) (hP : P ⊆ Nat.primesLE Z) :
  ∑ p ∈ P, Real.log p / p ≤ Real.log Z + Real.log 4 := by
  have subset : P ⊆ Z.factorial.primeFactors := by
    intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp (hP hp)
    exact Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_factorial pr.pos le,Nat.factorial_ne_zero _⟩
  have weight p (hp : p∈P) :
      (Real.log p / p)*(Z:ℝ) ≤ ((Z/p:ℕ):ℝ)*Real.log p + Real.log p := by
    have pr := (Nat.mem_primesLE.mp (hP hp)).2
    have pos : (0:ℝ) < p := by exact_mod_cast pr.pos
    have hdiv : (Z:ℝ)/(p:ℝ) ≤ ((Z/p:ℕ):ℝ)+1 := by
      apply (div_le_iff₀ pos).mpr
      exact_mod_cast (Nat.lt_mul_div_succ Z pr.pos).le.trans_eq (Nat.mul_comm ..)
    have hh := mul_le_mul_of_nonneg_right hdiv (Real.log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast pr.one_le))
    calc
      _ = ((Z:ℝ)/p)*Real.log p := by ring
      _ ≤ _ := hh
      _ = _ := by ring
  have htheta : (∑ p ∈ P, Real.log p) ≤ Real.log 4 * Z :=
    (sum_le_sum_of_subset_of_nonneg hP (fun p hp _ => Real.log_nonneg
      (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le))).trans (theta_upper Z)
  apply (le_of_mul_le_mul_right · (by exact_mod_cast hz : (0:ℝ) < Z))
  calc
    _ = ∑ p∈P, (Real.log p/p)*(Z:ℝ) := Finset.sum_mul ..
    _ ≤ ∑ p∈P, (((Z/p:ℕ):ℝ)*Real.log p+Real.log p) := sum_le_sum weight
    _ = (∑ p∈P, ((Z/p:ℕ):ℝ)*Real.log p)+(∑ p∈P, Real.log p) := sum_add_distrib
    _ ≤ (Z:ℝ)*Real.log Z+Real.log 4*Z := add_le_add (factorial_budget Z P subset) htheta
    _ = _ := by ring

private theorem weighted_smooth :
  let M : ℕ := 2431 * Nat.factorial 18
  let scale (B : ℕ) := M * B.factorial
  let endpoint (B u : ℕ) := M*(B.factorial*(u+1))-1
  let quotient (B u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let smooth (T B : ℕ) : Finset ℕ := (range T).filter fun u =>
    ∀ i ∈ range 18, ∀ p : ℕ, p.Prime → B < p → p ∣ quotient B u i →
      p^2 ≤ endpoint B u + endpoint B u
  ∀ (T B Z : ℕ) (hb : 60 ≤ B) (hz : 0 < Z)
      (G : Finset ℕ) (gsub : G ⊆ smooth T B)
      (gsq : ∀ u∈G, Squarefree (endpoint B u))
      (gpr : ∀ u∈G, ∀ p∈(endpoint B u).primeFactors, p ≤ Z),
  ∑ u∈G, Real.log (endpoint B u) ≤ T*(Real.log Z+Real.log 4)+Real.log 4*Z := by
  intro M scale endpoint quotient smooth T B Z hb hz G gsub gsq gpr
  classical
  let P := Z.primesLE.filter fun p => B < p
  have psub : P ⊆ Z.primesLE := filter_subset ..
  have term u (hu : u∈G) :
      Real.log (endpoint B u) = ∑ p∈P, if p∣endpoint B u then Real.log p else 0 := by
    have hprod : ∏ p∈(endpoint B u).primeFactors, (p:ℝ) = endpoint B u := by
      rw [← Nat.cast_prod]; exact_mod_cast Nat.prod_primeFactors_of_squarefree (gsq u hu)
    have h' := congrArg Real.log hprod
    rw [Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)] at h'
    rw [← h', ← Finset.sum_filter]
    congr 1
    ext p
    simp only [P,mem_filter,Nat.mem_primesLE]
    constructor
    · intro hp
      exact ⟨⟨⟨gpr u hu p hp,Nat.prime_of_mem_primeFactors hp⟩,rough hp⟩,
        Nat.dvd_of_mem_primeFactors hp⟩
    · rintro ⟨⟨⟨_,prime⟩,_⟩,div⟩
      exact Nat.mem_primeFactors.mpr ⟨prime,div,(gsq u hu).ne_zero⟩
  have count (p : ℕ) (hp : p∈P) : (G.filter fun u => p∣endpoint B u).card ≤ T/p+1 := by
    obtain ⟨hz,big⟩ := mem_filter.mp hp
    apply le_trans _ (congruence_count (scale B) T p (scale_coprime (Nat.mem_primesLE.mp hz).2 hb big))
    apply card_le_card
    intro u hu
    obtain ⟨gu,div⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨(mem_filter.mp (gsub gu)).1,congr_of_dvd div⟩
  have one p (hp : p∈P) : (∑ u∈G, if p∣endpoint B u then Real.log p else 0) ≤ T*(Real.log p/p)+Real.log p := by
    rw [← Finset.sum_filter,sum_const,nsmul_eq_mul]
    have pr := (Nat.mem_primesLE.mp (psub hp)).2
    have div : ((T/p:ℕ):ℝ) ≤ (T:ℝ)/p := by
      apply (le_div_iff₀ (by exact_mod_cast pr.pos)).mpr
      exact_mod_cast Nat.div_mul_le_self T p
    have num : (((G.filter fun u => p∣endpoint B u).card):ℝ) ≤ (T:ℝ)/p+1 := by
      have h : (((G.filter fun u => p∣endpoint B u).card):ℝ) ≤ ((T/p:ℕ):ℝ)+1 := by exact_mod_cast count p hp
      linarith
    have bound := mul_le_mul_of_nonneg_right num (Real.log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast pr.one_le))
    calc
      _ ≤ _ := bound
      _ = _ := by ring
  have logs : (∑ p∈P, Real.log p) ≤ Real.log 4*Z :=
    (sum_le_sum_of_subset_of_nonneg psub (fun p hp _ => Real.log_nonneg
      (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le))).trans (theta_upper Z)
  calc
    _ = ∑ u∈G, ∑ p∈P, if p∣endpoint B u then Real.log p else 0 := sum_congr rfl term
    _ = ∑ p∈P, ∑ u∈G, if p∣endpoint B u then Real.log p else 0 := sum_comm
    _ ≤ ∑ p∈P, (T*(Real.log p/p)+Real.log p) := sum_le_sum one
    _ = T*(∑ p∈P, Real.log p/p)+(∑ p∈P,Real.log p) := by rw [sum_add_distrib,mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (prime_weight Z hz P psub) (Nat.cast_nonneg _)) logs

private theorem retained_size :
  let M : ℕ := 2431 * Nat.factorial 18
  let scale (B : ℕ) := M * B.factorial
  let endpoint (B u : ℕ) := M*(B.factorial*(u+1))-1
  let quotient (B u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let smooth (T B : ℕ) : Finset ℕ := (range T).filter fun u =>
    ∀ i ∈ range 18, ∀ p : ℕ, p.Prime → B < p → p ∣ quotient B u i →
      p^2 ≤ endpoint B u + endpoint B u
  let threshold (T B : ℕ) := 36*(T/B+Nat.sqrt (scale B*T)+1)
  ∀ (T B : ℕ) (hB : 60 ≤ B) (bmax : B ≤ 68)
      (hs : threshold T B < (smooth T B).card),
  ∃ G ⊆ smooth T B, 41*T ≤ 80*G.card ∧
        (∀ u∈G, Squarefree (endpoint B u)) ∧ (∀ u∈G, scale B*T ≤ 1024 * endpoint B u) := by
  intro M scale endpoint quotient smooth threshold T B hB bmax hs
  classical
  obtain ⟨E,ec,exc⟩ := square_exceptions T B hB
  let G := smooth T B \ (E ∪ range (T/512))
  have gu : G ⊆ smooth T B := sdiff_subset
  have gc : (smooth T B).card ≤ G.card+E.card+T/512 := by
    have j : smooth T B ⊆ G ∪ (E ∪ range (T/512)) := by
      intro u hu
      by_cases hh : u∈E ∪ range (T/512)
      · exact mem_union_right _ hh
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hu,hh⟩)
    have cu := (card_le_card j).trans (card_union_le ..)
    have ce := card_union_le E (range (T/512))
    rw [card_range] at ce
    omega
  have scale_pos : 2 ≤ scale B := (Nat.le_mul_of_pos_right M (Nat.factorial_pos B)).trans' (show 2 ≤ M by decide)
  refine ⟨G,gu,?_,?_,?_⟩
  · unfold threshold at hs
    let v := T/B+Nat.sqrt (scale B*T)+1
    change 36*v < _ at hs
    change E.card ≤ v at ec
    have th : T < 68*v := by
      have d := Nat.lt_mul_div_succ T (show 0 < B by omega)
      have ub : T/B+1 ≤ v := by dsimp [v]; omega
      exact d.trans_le (Nat.mul_le_mul bmax ub)
    have tr := Nat.div_mul_le_self T 512
    omega
  · intro u hu
    exact exc u (mem_range.mp (mem_filter.mp (gu hu)).1)
      (fun he => (mem_sdiff.mp hu).2 (mem_union_left _ he))
  · intro u hu
    have notsmall : u ∉ range (T/512) := fun he => (mem_sdiff.mp hu).2 (mem_union_right _ he)
    have lo : T < 512*(u+1) := by
      have := Nat.lt_mul_div_succ T (by decide : 0 < 512)
      simp only [mem_range,not_lt] at notsmall
      omega
    have hl := Nat.mul_le_mul_left (scale B) lo.le
    have hu' : scale B ≤ scale B*(u+1) := Nat.le_mul_of_pos_right (scale B) (Nat.succ_pos u)
    have eq : endpoint B u+1=scale B*(u+1) := by
      change (M*(B.factorial*(u+1))-1)+1=_
      rw [← Nat.mul_assoc,Nat.sub_add_cancel (by change 1 ≤ scale B*(u+1); exact (by omega : 1 ≤ scale B).trans hu')]
    have a : scale B*(512*(u+1))=512*(endpoint B u+1) := by rw [eq]; ring
    rw [a] at hl
    have pos : 1 ≤ endpoint B u := by
      have z := (by omega : 2 ≤ scale B).trans hu'
      rw [← eq] at z
      omega
    omega

private theorem log_factors {X Z T : ℕ} (hx : 2^660 ≤ X) (hz : 0 < Z)
    (hsq : Z^2 ≤ 2*X) (ht : 4*Z ≤ T) :
    (T:ℝ)*(Real.log Z+Real.log 4)+Real.log 4*Z ≤ T*(Real.log X/2+3*Real.log 2) ∧
    660*Real.log 2 ≤ Real.log X := by
  have x0 : X≠0 := by omega
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lc : Real.log (4:ℝ)=2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  have lZ : 2*Real.log Z ≤ Real.log 2 + Real.log X := by
    have le := Real.log_le_log (x:=((Z:ℝ)^2)) (by positivity) (by exact_mod_cast hsq : (Z:ℝ)^2 ≤ 2*(X:ℝ))
    simpa only [Real.log_pow,Nat.cast_ofNat,Real.log_mul (by norm_num : (2:ℝ)≠0) (by exact_mod_cast x0 : (X:ℝ)≠0)] using le
  have hh := Real.log_le_log (x:=(2:ℝ)^660) (by positivity) (by exact_mod_cast hx : (2:ℝ)^660 ≤ X)
  rw [Real.log_pow] at hh
  constructor
  · have hT : (4:ℝ)*Z ≤ T := by exact_mod_cast ht
    rw [lc]
    linarith only [mul_le_mul_of_nonneg_left lZ (Nat.cast_nonneg T),
      mul_le_mul_of_nonneg_right hT lp.le]
  · simpa using hh

private theorem lower_smooth_threshold :
  let M : ℕ := 2431 * Nat.factorial 18
  let scale (B : ℕ) := M * B.factorial
  let endpoint (B u : ℕ) := M*(B.factorial*(u+1))-1
  let quotient (B u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let smooth (T B : ℕ) : Finset ℕ := (range T).filter fun u =>
    ∀ i ∈ range 18, ∀ p : ℕ, p.Prime → B < p → p ∣ quotient B u i →
      p^2 ≤ endpoint B u + endpoint B u
  let threshold (T B : ℕ) := 36*(T/B+Nat.sqrt (scale B*T)+1)
  ∀ (T B : ℕ) (hb : 60 ≤ B)
      (hs : threshold T B < (smooth T B).card),
  68 < B := by
  intro M scale endpoint quotient smooth threshold T B hb hs
  by_contra! capped
  obtain ⟨G,gu,gs,gfree,glo⟩ := retained_size T B hb capped hs
  let X := scale B*T
  let Z := Nat.sqrt (2*X)
  have hscale : 2^330 ≤ scale B := (by decide +kernel : 2^330 ≤ M*Nat.factorial 60).trans
    (Nat.mul_le_mul_left M (Nat.factorial_le hb))
  have hor := horizon T B hs
  have hX : 2^660 ≤ X := calc
    2^660 = 2^330*2^330 := (pow_add 2 330 330)
    _ ≤ _ := Nat.mul_le_mul hscale (hscale.trans hor.2)
  have x0 : 0 < X := by omega
  have z0 : 0 < Z := Nat.sqrt_pos.mpr (by omega)
  have zs : Z^2 ≤ 2*X := Nat.sqrt_le' _
  have lowZ : 4*Z ≤ T := by
    have up : (smooth T B).card ≤ T := by
      apply le_trans (card_filter_le ..); exact (card_range T).le
    have th : 36*Nat.sqrt X < T := lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (Nat.le_add_right_of_le (Nat.le_add_left ..))) (hs.trans_le up)
    have zr : Z ≤ 2*Nat.sqrt X+1 := by
      by_contra! big
      have sb := Nat.lt_succ_sqrt' X
      have power := Nat.pow_le_pow_left (show 2*(Nat.sqrt X+1) ≤ Z by omega) 2
      nlinarith only [zs,sb,power,Nat.zero_le X]
    have s : 0 < Nat.sqrt X := Nat.sqrt_pos.mpr x0
    omega
  have gpr u (hu : u∈G) p (hp : p∈(endpoint B u).primeFactors) : p ≤ Z := by
    have wrap := (mem_filter.mp (gu hu)).2 0 (by simp) p (Nat.prime_of_mem_primeFactors hp) (rough hp)
    have e : quotient B u 0=endpoint B u := by simp [quotient,endpoint]
    change p ∣ quotient B u 0 → p^2≤endpoint B u+endpoint B u at wrap
    rw [e] at wrap
    have bound := wrap (Nat.dvd_of_mem_primeFactors hp)
    apply Nat.le_sqrt'.mpr
    have k := (endpoint_lt (B:=B) (mem_range.mp (mem_filter.mp (gu hu)).1)).le
    change endpoint B u ≤ X at k
    omega
  have upper := (weighted_smooth T B Z hb z0 G gu gfree gpr).trans (log_factors hX z0 zs lowZ).1
  have xl := (log_factors hX z0 zs lowZ).2
  have two : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have lower u (hu : u∈G) : Real.log X-10*Real.log 2 ≤ Real.log (endpoint B u) := by
    have e := glo u hu
    change X ≤ 1024*endpoint B u at e
    have nz : endpoint B u ≠ 0 := by omega
    have l := Real.log_le_log (by exact_mod_cast x0 : (0:ℝ) < X) (by exact_mod_cast e : (X:ℝ) ≤ 1024*endpoint B u)
    rw [Real.log_mul (by norm_num) (by exact_mod_cast nz),
        show (1024:ℝ)=2^10 by norm_num,Real.log_pow] at l
    norm_num at l
    linarith
  have tpos : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have lc : ∑ _u∈G, (Real.log X-10*Real.log 2) ≤ ∑ u∈G, Real.log (endpoint B u) := sum_le_sum lower
  simp only [sum_const,nsmul_eq_mul] at lc
  have size : 41*(T:ℝ) ≤ 80*(G.card:ℝ) := by exact_mod_cast gs
  have positive : 0 ≤ Real.log X-10*Real.log 2 := by linarith
  have comb := mul_le_mul_of_nonneg_right size positive
  have l := lc.trans upper
  have logT := mul_le_mul_of_nonneg_left xl tpos.le
  have gap := mul_pos tpos two
  nlinarith only [comb,l,logT,gap]

private theorem count_fiber {T d : ℕ} {F : Finset ℕ} (inside : F ⊆ range T)
    (same : ∀ a∈F, ∀ b∈F, a ≡ b [MOD d]) : F.card ≤ T/d+1 := by
  rw [← card_range (T/d+1)]
  apply card_le_card_of_injOn (fun a => a/d)
  · intro a ha
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (inside ha)).le))
  · intro a ha b hb h
    have eq : a%d=b%d := same a ha b hb
    have e := Nat.mod_add_div a d
    change a/d=b/d at h
    rw [eq,h] at e
    exact e.symm.trans (Nat.mod_add_div b d)

private theorem hits_lower (A D T p r : ℕ) (co : p.Coprime A) (hr : r<p) :
    T/p ≤ ((range T).filter (fun u => (A*u+D)%p=r)).card := by
  classical
  let f (j : Fin p) : Fin p := ⟨(A*j+D)%p, Nat.mod_lt _ (by omega)⟩
  have inj : Function.Injective f := by
    intro a b h
    have e : A*a.val+D ≡ A*b.val+D [MOD p] := congrArg Fin.val h
    have v := (Nat.ModEq.add_right_cancel' D e).cancel_left_of_coprime co
    exact Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] using v)
  obtain ⟨t,ht⟩ := Finite.surjective_of_injective inj (⟨r,hr⟩ : Fin p)
  have rt : (A*t.val+D)%p=r := congrArg Fin.val ht
  rw [← card_range (T/p)]
  apply card_le_card_of_injOn (fun j => p*j+t.val)
  · intro j hj
    have b := Nat.mul_le_mul_left p (show j+1 ≤ T/p from mem_range.mp hj)
    have div := Nat.div_mul_le_self T p
    rw [Nat.mul_add,Nat.mul_one] at b
    have lt := t.isLt
    refine mem_filter.mpr ⟨mem_range.mpr (by nlinarith only [b,div,lt]),?_⟩
    have cross : A*(p*j+t.val)+D = A*t.val+D + p*(A*j) := by ring
    rw [cross,Nat.add_mul_mod_self_left,rt]
  · intro j _ k _ eq
    change p*j+t.val=p*k+t.val at eq
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<p) (Nat.add_right_cancel eq)

private theorem hits_upper (A D T p r : ℕ) (co : p.Coprime A) :
    ((range T).filter (fun u => (A*u+D)%p=r)).card ≤ T/p+1 := by
  apply count_fiber (filter_subset ..)
  intro a ha b hb
  have e : A*a+D ≡ A*b+D [MOD p] := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  exact (Nat.ModEq.add_right_cancel' D e).cancel_left_of_coprime co

private theorem pair_hits_upper (A D T p q r s : ℕ) (cop : p.Coprime A) (coq : q.Coprime A) (pq : p.Coprime q) :
    ((range T).filter (fun u => (A*u+D)%p=r ∧ (A*u+D)%q=s)).card ≤ T/(p*q)+1 := by
  apply count_fiber (filter_subset ..)
  intro a ha b hb
  obtain ⟨ap,aq⟩ := (mem_filter.mp ha).2
  obtain ⟨bp,bq⟩ := (mem_filter.mp hb).2
  apply (Nat.modEq_and_modEq_iff_modEq_mul pq).mp
  exact ⟨(Nat.ModEq.add_right_cancel' D (show A*a+D ≡ A*b+D [MOD p] from ap.trans bp.symm)).cancel_left_of_coprime cop,
    (Nat.ModEq.add_right_cancel' D (show A*a+D ≡ A*b+D [MOD q] from aq.trans bq.symm)).cancel_left_of_coprime coq⟩

private theorem marginal :
  let row (A D : ℕ) (v : ℕ × ℕ) (u : ℕ) : Prop := (A*u+D)%v.1=v.2
  let indicator (A D : ℕ) (v : ℕ × ℕ) (u : ℕ) : ℝ :=
    if row A D v u then 1 else 0
  ∀ (A D T : ℕ) (v : ℕ × ℕ) (co : v.1.Coprime A) (hr : v.2<v.1),
  T*(1/(v.1:ℝ))-1 ≤ ∑ u∈range T, indicator A D v u ∧
      ∑ u∈range T, indicator A D v u ≤ T*(1/(v.1:ℝ))+1 := by
  intro row indicator A D T v co hr
  classical
  have s : ∑ u∈range T, indicator A D v u = (((range T).filter (row A D v)).card : ℝ) := by
    exact Finset.sum_boole (row A D v) (range T)
  rw [s]
  have low := hits_lower A D T v.1 v.2 co hr
  have high := hits_upper A D T v.1 v.2 co
  have hp : (0:ℝ)<v.1 := by exact_mod_cast (by omega : 0<v.1)
  have divlo : ((T/v.1:ℕ):ℝ) ≤ (T:ℝ)/v.1 := by
    apply (le_div_iff₀ hp).mpr
    exact_mod_cast Nat.div_mul_le_self T v.1
  have divhi : (T:ℝ)/v.1 ≤ ((T/v.1:ℕ):ℝ)+1 := by
    apply (div_le_iff₀ hp).mpr
    exact_mod_cast (Nat.lt_mul_div_succ T (show 0<v.1 by omega)).le.trans_eq (Nat.mul_comm ..)
  change T/v.1 ≤ ((range T).filter (row A D v)).card at low
  change ((range T).filter (row A D v)).card ≤ T/v.1+1 at high
  have l : ((T/v.1:ℕ):ℝ) ≤ (((range T).filter (row A D v)).card : ℝ) := by exact_mod_cast low
  have h : (((range T).filter (row A D v)).card : ℝ) ≤ ((T/v.1:ℕ):ℝ)+1 := by exact_mod_cast high
  simp only [mul_one_div]
  constructor <;> linarith

private theorem joint :
  let row (A D : ℕ) (v : ℕ × ℕ) (u : ℕ) : Prop := (A*u+D)%v.1=v.2
  let indicator (A D : ℕ) (v : ℕ × ℕ) (u : ℕ) : ℝ :=
    if row A D v u then 1 else 0
  ∀ (A D T : ℕ) (v w : ℕ × ℕ) (neq : v≠w)
      (pv : v.1.Prime) (pw : w.1.Prime) (cv : v.1.Coprime A) (cw : w.1.Coprime A),
  (∑ u∈range T, indicator A D v u * indicator A D w u) ≤ T*((1/(v.1:ℝ))*(1/(w.1:ℝ)))+1 := by
  intro row indicator A D T v w neq pv pw cv cw
  classical
  let F := (range T).filter (fun u => row A D v u ∧ row A D w u)
  have s : (∑ u∈range T, indicator A D v u * indicator A D w u) = (F.card:ℝ) := by
    calc
      _ = ∑ u∈range T, if row A D v u ∧ row A D w u then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro u _
        unfold indicator
        split_ifs <;> simp_all
      _ = _ := Finset.sum_boole (fun u => row A D v u ∧ row A D w u) (range T)
  rw [s]
  by_cases same : v.1=w.1
  · have off : v.2≠w.2 := fun eq => neq (Prod.ext same eq)
    have empty : F=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro u h
      obtain ⟨a,b⟩ := (mem_filter.mp h).2
      unfold row at a b
      rw [same] at a
      exact off (a.symm.trans b))
    rw [empty,card_empty,Nat.cast_zero]
    positivity
  · have h : F.card ≤ T/(v.1*w.1)+1 := pair_hits_upper A D T v.1 w.1 v.2 w.2 cv cw (pv.coprime_iff_not_dvd.mpr (by
      simpa [Nat.prime_dvd_prime_iff_eq pv pw] using same))
    have h' : (F.card:ℝ) ≤ ((T/(v.1*w.1):ℕ):ℝ)+1 := by exact_mod_cast h
    have lo : ((T/(v.1*w.1):ℕ):ℝ) ≤ (T:ℝ)/(v.1*w.1) := by
      apply (le_div_iff₀ (by exact_mod_cast Nat.mul_pos pv.pos pw.pos)).mpr
      exact_mod_cast Nat.div_mul_le_self T (v.1*w.1)
    calc
      _ ≤ _ := h'
      _ ≤ (T:ℝ)/(v.1*w.1)+1 := by linarith
      _ = _ := by ring

private theorem centered_sum {T : ℕ} (f g : ℕ → ℝ) (a b : ℝ) :
    ∑ u∈range T, (f u-a)*(g u-b) =
    (∑ u∈range T, f u*g u)-b*(∑ u∈range T, f u)-a*(∑ u∈range T, g u)+T*a*b := by
  calc
    _ = ∑ u∈range T, (f u*g u-b*f u-a*g u+a*b) := sum_congr rfl (fun u _ => by ring)
    _ = _ := by rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_const,card_range,nsmul_eq_mul]; ring

private theorem cov_bound :
  let row (A D : ℕ) (v : ℕ × ℕ) (u : ℕ) : Prop := (A*u+D)%v.1=v.2
  let indicator (A D : ℕ) (v : ℕ × ℕ) (u : ℕ) : ℝ :=
    if row A D v u then 1 else 0
  ∀ (A D T : ℕ) (v w : ℕ × ℕ)
      (pv : v.1.Prime) (pw : w.1.Prime) (cv : v.1.Coprime A) (cw : w.1.Coprime A)
      (rv : v.2<v.1) (rw' : w.2<w.1),
  (∑ u∈range T, (indicator A D v u-1/(v.1:ℝ))*(indicator A D w u-1/(w.1:ℝ))) ≤
        (if v=w then T*(1/(v.1:ℝ)) else 0)+3 := by
  intro row indicator A D T v w pv pw cv cw rv rw'
  classical
  rw [centered_sum]
  let a := 1/(v.1:ℝ)
  let b := 1/(w.1:ℝ)
  have an : 0 ≤ a := by dsimp [a]; positivity
  have bn : 0 ≤ b := by dsimp [b]; positivity
  have au : a ≤ 1 := (div_le_one (by exact_mod_cast pv.pos)).mpr (by exact_mod_cast pv.one_le)
  have bu : b ≤ 1 := (div_le_one (by exact_mod_cast pw.pos)).mpr (by exact_mod_cast pw.one_le)
  have mv := marginal A D T v cv rv
  have mw := marginal A D T w cw rw'
  have vl := mul_le_mul_of_nonneg_left mv.1 bn
  have wl := mul_le_mul_of_nonneg_left mw.1 an
  by_cases eq : v=w
  · subst w
    rw [if_pos (show v=v from rfl)]
    have same : (∑ u∈range T, indicator A D v u*indicator A D v u) = ∑ u∈range T, indicator A D v u := by
      apply sum_congr rfl
      intro u _
      by_cases hh : row A D v u <;> simp [indicator,hh]
    rw [same]
    dsimp [a] at vl wl au
    dsimp [b] at vl
    have pos : 0 ≤ (T:ℝ)*(1/(v.1:ℝ))*(1/(v.1:ℝ)) := by positivity
    nlinarith only [vl,wl,mv.2,au,pos]
  · rw [if_neg eq]
    have j := joint A D T v w eq pv pw cv cw
    dsimp [a,b] at vl wl au bu
    linarith only [vl,wl,au,bu,j]

private theorem weighted_variance :
  let row (A D : ℕ) (v : ℕ × ℕ) (u : ℕ) : Prop := (A*u+D)%v.1=v.2
  let indicator (A D : ℕ) (v : ℕ × ℕ) (u : ℕ) : ℝ :=
    if row A D v u then 1 else 0
  ∀ (A D T : ℕ) (L : Finset (ℕ × ℕ)) (weight : ℕ × ℕ → ℝ)
      (nw : ∀ v∈L, 0≤weight v) (pv : ∀ v∈L, v.1.Prime)
      (co : ∀ v∈L, v.1.Coprime A) (small : ∀ v∈L, v.2<v.1),
  (∑ u∈range T, (∑ v∈L, weight v*(indicator A D v u-1/(v.1:ℝ)))^2) ≤
      (∑ v∈L, (weight v)^2*(T*(1/(v.1:ℝ)))) + 3*(∑ v∈L, weight v)^2 := by
  intro row indicator A D T L weight nw pv co small
  classical
  let f (v : ℕ × ℕ) (u : ℕ) := indicator A D v u-1/(v.1:ℝ)
  have expand u : (∑ v∈L, weight v*f v u)^2 =
      ∑ v∈L, ∑ w∈L, (weight v*weight w)*(f v u*f w u) := by
    rw [sq,sum_mul]
    apply sum_congr rfl
    intro v _
    rw [mul_sum]
    apply sum_congr rfl
    intro w _
    ring
  have bound v (hv : v∈L) w (hw : w∈L) :
      (weight v*weight w)*(∑ u∈range T, f v u*f w u) ≤
      (if v=w then (weight v)^2*(T*(1/(v.1:ℝ))) else 0)+3*(weight v*weight w) := by
    have h := mul_le_mul_of_nonneg_left
      (cov_bound A D T v w (pv v hv) (pv w hw) (co v hv) (co w hw) (small v hv) (small w hw))
      (mul_nonneg (nw v hv) (nw w hw))
    by_cases e : v=w
    · subst w
      simp only [if_true,eq_self] at h ⊢
      dsimp [f]
      linarith only [h]
    · rw [if_neg e] at h ⊢
      dsimp [f]
      linarith only [h]
  change (∑ u∈range T, (∑ v∈L, weight v*f v u)^2) ≤ _
  calc
    _ = ∑ v∈L, ∑ w∈L, (weight v*weight w)*(∑ u∈range T, f v u*f w u) := by
      simp_rw [expand]
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ v∈L, ∑ w∈L, ((if v=w then (weight v)^2*(T*(1/(v.1:ℝ))) else 0)+3*(weight v*weight w)) :=
      sum_le_sum (fun v hv => sum_le_sum (bound v hv))
    _ = _ := by
      simp_rw [sum_add_distrib]
      simp only [sum_ite_eq,← mul_sum]
      rw [sq,sum_mul]
      simp [mul_sum]

private theorem uniform_variance :
  let M : ℕ := 2431 * Nat.factorial 18
  let scale (B : ℕ) := M * B.factorial
  let row (A D : ℕ) (v : ℕ × ℕ) (u : ℕ) : Prop := (A*u+D)%v.1=v.2
  let indicator (A D : ℕ) (v : ℕ × ℕ) (u : ℕ) : ℝ :=
    if row A D v u then 1 else 0
  let primes (B Z : ℕ) := (Nat.primesLE Z).filter (fun p => B<p)
  let mass (B Z : ℕ) := 18*∑ p∈primes B Z, Real.log p/p
  let value (A D B Z u : ℕ) : ℝ :=
    ∑ v∈(primes B Z ×ˢ range 18), Real.log v.1*indicator A D v u
  ∀ (B Z T : ℕ) (hb : 60≤B) (hz : 0<Z),
  (∑ u∈range T, (value (scale B) (scale B-1) B Z u-mass B Z)^2) ≤
      18*T*(Real.log Z)*(Real.log Z+Real.log 4)+3*(18*Real.log 4*Z)^2 := by
  intro M scale row indicator primes mass value B Z T hb hz
  classical
  let P := primes B Z
  let L := P ×ˢ range 18
  let W (v : ℕ × ℕ) := Real.log v.1
  have sub : P ⊆ Nat.primesLE Z := filter_subset ..
  have mem v (hv : v∈L) := Nat.mem_primesLE.mp (sub (mem_product.mp hv).1)
  have big v (hv : v∈L) := (mem_filter.mp (mem_product.mp hv).1).2
  have nw v (hv : v∈L) : 0≤W v := Real.log_nonneg (by exact_mod_cast (mem v hv).2.one_le)
  have eq u :
      value (scale B) (scale B-1) B Z u-mass B Z =
      ∑ v∈L, W v*(indicator (scale B) (scale B-1) v u-1/(v.1:ℝ)) := by
    simp_rw [mul_sub,sum_sub_distrib]
    congr 1
    simp only [mass,L,W,sum_product,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat,mul_one_div]
    rw [mul_sum]
  have vv := weighted_variance (scale B) (scale B-1) T L W nw
    (fun v hv => (mem v hv).2) (fun v hv => scale_coprime (mem v hv).2 hb (big v hv))
    (fun v hv => by have a := big v hv; have b := mem_range.mp (mem_product.mp hv).2; omega)
  have upper : (∑ p∈P, Real.log p*(Real.log p/p)) ≤ Real.log Z*(Real.log Z+Real.log 4) := by
    calc
      _ ≤ ∑ p∈P, Real.log Z*(Real.log p/p) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp (sub hp)
        have lp := Real.log_nonneg (x:=(p:ℝ)) (by exact_mod_cast pr.one_le)
        exact mul_le_mul_of_nonneg_right (Real.log_le_log (by exact_mod_cast pr.pos) (by exact_mod_cast le)) (by positivity)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (prime_weight Z hz P sub) (Real.log_nonneg (by exact_mod_cast hz))
  have diagonal : (∑ v∈L, W v^2*(T*(1/(v.1:ℝ)))) ≤ 18*T*Real.log Z*(Real.log Z+Real.log 4) := by
    calc
      _ = 18*T*(∑ p∈P, Real.log p*(Real.log p/p)) := by
        simp only [L,W,sum_product,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat,mul_sum]
        apply sum_congr rfl
        intro p _
        ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left upper (by positivity : 0≤18*(T:ℝ))
        linarith only [h]
  have theta : (∑ p∈P, Real.log p) ≤ Real.log 4*Z :=
    (sum_le_sum_of_subset_of_nonneg sub (fun p hp _ => Real.log_nonneg
       (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le))).trans (theta_upper Z)
  have r : ∑ v∈L, W v ≤ 18*Real.log 4*Z := by
    simp only [L,W,sum_product,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum]
    linarith only [theta]
  have nlog : 0 ≤ ∑ v∈L, W v := sum_nonneg nw
  simp_rw [eq]
  exact vv.trans (add_le_add diagonal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nlog r 2) (by norm_num)))

private theorem quotient_size :
  let M : ℕ := 2431 * Nat.factorial 18
  let scale (B : ℕ) := M * B.factorial
  let quotient (B u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  ∀ {B T u i : ℕ} (hi : i<18) (late : T/512 ≤ u),
  0 < quotient B u i ∧ scale B*T ≤ 32768*quotient B u i := by
  intro M scale quotient B T u i hi late
  have dM : i+1∣M := (Nat.dvd_factorial (by omega) (by omega : i+1≤18)).trans (dvd_mul_left _ _)
  have big : 2 ≤ M/(i+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    have h : 36≤M := by decide
    omega)
  have mult : M/(i+1) ≤ M/(i+1)*(B.factorial*(u+1)) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.factorial_pos _) (Nat.succ_pos _))
  have pos : 0<quotient B u i := by unfold quotient; omega
  have succ : quotient B u i+1=M/(i+1)*(B.factorial*(u+1)) := by unfold quotient; omega
  have eq : (i+1)*(quotient B u i+1) = scale B*(u+1) := by
    rw [succ,← Nat.mul_assoc,Nat.mul_div_cancel' dM]; exact (Nat.mul_assoc ..).symm
  have lt : T < 512*(u+1) := by have h := Nat.lt_mul_div_succ T (by decide : 0<512); omega
  have a := Nat.mul_le_mul_left (scale B) lt.le
  have rw' : scale B*(512*(u+1)) = 512*((i+1)*(quotient B u i+1)) := by rw [eq]; ring
  rw [rw'] at a
  have b := Nat.mul_le_mul_right (quotient B u i+1) (show i+1≤18 by omega)
  exact ⟨pos,by omega⟩

private theorem value_lower :
  let M : ℕ := 2431 * Nat.factorial 18
  let scale (B : ℕ) := M * B.factorial
  let endpoint (B u : ℕ) := M*(B.factorial*(u+1))-1
  let quotient (B u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let smooth (T B : ℕ) : Finset ℕ := (range T).filter fun u =>
    ∀ i ∈ range 18, ∀ p : ℕ, p.Prime → B < p → p ∣ quotient B u i →
      p^2 ≤ endpoint B u + endpoint B u
  let row (A D : ℕ) (v : ℕ × ℕ) (u : ℕ) : Prop := (A*u+D)%v.1=v.2
  let indicator (A D : ℕ) (v : ℕ × ℕ) (u : ℕ) : ℝ :=
    if row A D v u then 1 else 0
  let primes (B Z : ℕ) := (Nat.primesLE Z).filter (fun p => B<p)
  let value (A D B Z u : ℕ) : ℝ :=
    ∑ v∈(primes B Z ×ˢ range 18), Real.log v.1*indicator A D v u
  ∀ {B T u : ℕ} (hb : 60≤B) (hu : u∈smooth T B) (late : T/512 ≤ u)
      (factor : ∀ i∈range 18, ∀ p∈(quotient B u i).primeFactors, B<p ∧ (quotient B u i).factorization p=1),
  18*(Real.log ((scale B*T:ℕ):ℝ)-15*Real.log 2) ≤ value (scale B) (scale B-1) B (Nat.sqrt (2*(scale B*T))) u := by
  intro M scale endpoint quotient smooth row indicator primes value B T u hb hu late factor
  classical
  let X := scale B*T
  let Z := Nat.sqrt (2*X)
  let P := primes B Z
  have low i (hi : i∈range 18) :
      Real.log X-15*Real.log 2 ≤ ∑ p∈P, Real.log p*indicator (scale B) (scale B-1) (p,i) u := by
    let q := quotient B u i
    have facts := factor i hi
    have sz := quotient_size (B:=B) (mem_range.mp hi) late
    have zq : 0<q := sz.1
    have hh : Squarefree q := (Nat.squarefree_iff_factorization_le_one zq.ne').mpr (by
      intro p
      by_cases h : p∈q.primeFactors
      · exact (facts p h).2.le
      · have z : q.factorization p=0 := Finsupp.notMem_support_iff.mp (by simpa using h)
        omega)
    have incl : q.primeFactors ⊆ P := by
      intro p hp
      have prime := Nat.prime_of_mem_primeFactors hp
      have low := (facts p hp).1
      have sm := (mem_filter.mp hu).2 i hi p prime low (Nat.dvd_of_mem_primeFactors hp)
      have top : endpoint B u ≤ X := (endpoint_lt (B:=B) (mem_range.mp (mem_filter.mp hu).1)).le
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_sqrt'.mpr (by omega),prime⟩,low⟩
    have hprod : ∏ p∈q.primeFactors, (p:ℝ) = q := by
      rw [← Nat.cast_prod]; exact_mod_cast Nat.prod_primeFactors_of_squarefree hh
    have logs := congrArg Real.log hprod
    rw [Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)] at logs
    have roweq p (hp : p∈q.primeFactors) : row (scale B) (scale B-1) (p,i) u := by
      have bb := (facts p hp).1
      change (scale B*u+(scale B-1))%p=i
      rw [← endpoint_eq]
      exact endpoint_mod (mem_range.mp hi) (by omega) (Nat.dvd_of_mem_primeFactors hp)
    have x0 : 0<X := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.factorial_pos _))
      (lt_of_le_of_lt (Nat.zero_le u) (mem_range.mp (mem_filter.mp hu).1))
    have l := Real.log_le_log (by exact_mod_cast x0 : (0:ℝ)<X)
      (by exact_mod_cast sz.2 : (X:ℝ)≤32768*q)
    rw [Real.log_mul (by norm_num) (by exact_mod_cast zq.ne'),show (32768:ℝ)=2^15 by norm_num,Real.log_pow] at l
    calc
      _ ≤ Real.log q := by norm_num at l; linarith
      _ = ∑ p∈q.primeFactors, Real.log p*indicator (scale B) (scale B-1) (p,i) u := by
        rw [← logs]
        apply sum_congr rfl
        intro p hp
        unfold indicator
        rw [if_pos (roweq p hp),mul_one]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg incl (fun p hp _ => by
        have prime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
        have l := Real.log_nonneg (x:=(p:ℝ)) (by exact_mod_cast prime.one_le)
        unfold indicator
        split <;> positivity)
  have sum := sum_le_sum low
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at sum
  unfold value
  rw [sum_product,sum_comm]
  exact sum

private theorem variance_constants (A T Z L l g : ℝ) (_hA : 0≤A) (hT : 0≤T) (hZ : 0≤Z)
    (hl : 0≤l) (hg : 0<g) (g1 : g≤1) (hL : 660*g≤L) (lz : 2*l≤L+g)
    (z2 : Z^2≤2*A*T) (long : 40000*A≤L^2) :
    18*T*l*(l+2*g)+3*(18*(2*g)*Z)^2 ≤ 5*T*L^2 ∧
    8*L ≤ 18*(L-15*g)-18*(l+2*g) := by
  have pos : 0≤L := by linarith
  have cap : 0≤l+2*g := by linarith
  have u : l ≤ 51/100*L := by linarith
  have v : l+2*g ≤ 51/100*L := by linarith
  have b := mul_le_mul u v cap (by positivity)
  have first := mul_le_mul_of_nonneg_left b (mul_nonneg (by norm_num : (0:ℝ)≤18) hT)
  have gz : 18*(2*g)*Z ≤ 36*Z := by
    have c := mul_le_mul_of_nonneg_right g1 hZ
    linarith only [c]
  have squared := pow_le_pow_left₀ (by positivity : 0≤18*(2*g)*Z) gz 2
  have last := mul_le_mul_of_nonneg_right long hT
  constructor
  · nlinarith only [first,squared,z2,last,sq_nonneg L,mul_nonneg hT (sq_nonneg L)]
  · linarith

private theorem admissible_count :
  let M : ℕ := 2431 * Nat.factorial 18
  let scale (B : ℕ) := M * B.factorial
  let endpoint (B u : ℕ) := M*(B.factorial*(u+1))-1
  let quotient (B u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let smooth (T B : ℕ) : Finset ℕ := (range T).filter fun u =>
    ∀ i ∈ range 18, ∀ p : ℕ, p.Prime → B < p → p ∣ quotient B u i →
      p^2 ≤ endpoint B u + endpoint B u
  let threshold (T B : ℕ) := 36*(T/B+Nat.sqrt (scale B*T)+1)
  ∀ (B T : ℕ) (hb : 60≤B) (bmax : B≤216)
      (hs : threshold T B < (smooth T B).card) (E : Finset ℕ)
      (ec : E.card≤18*(T/B+Nat.sqrt (scale B*T)+1)),
  let G := smooth T B \ (E ∪ range (T/512));
      5*T < 64*G.card := by
  intro M scale endpoint quotient smooth threshold B T hb bmax hs E ec
  classical
  let G := smooth T B \ (E ∪ range (T/512))
  change 5*T < 64*G.card
  have cover : smooth T B ⊆ G ∪ (E ∪ range (T/512)) := by
    intro u hu
    by_cases h : u∈E ∪ range (T/512)
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hu,h⟩)
  have one := (card_le_card cover).trans (card_union_le ..)
  have two := card_union_le E (range (T/512))
  rw [card_range] at two
  let e := T/B+Nat.sqrt (scale B*T)+1
  change E.card ≤ 18*e at ec
  change 36*e < _ at hs
  have num : T < 216*e := by
    have h := Nat.lt_mul_div_succ T (show 0<B by omega)
    have r : T/B+1≤e := by dsimp [e]; omega
    exact h.trans_le (Nat.mul_le_mul bmax r)
  omega

private theorem smooth_bounded_horizon :
  let M : ℕ := 2431 * Nat.factorial 18
  let scale (B : ℕ) := M * B.factorial
  let endpoint (B u : ℕ) := M*(B.factorial*(u+1))-1
  let quotient (B u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let smooth (T B : ℕ) : Finset ℕ := (range T).filter fun u =>
    ∀ i ∈ range 18, ∀ p : ℕ, p.Prime → B < p → p ∣ quotient B u i →
      p^2 ≤ endpoint B u + endpoint B u
  let threshold (T B : ℕ) := 36*(T/B+Nat.sqrt (scale B*T)+1)
  let row (A D : ℕ) (v : ℕ × ℕ) (u : ℕ) : Prop := (A*u+D)%v.1=v.2
  let indicator (A D : ℕ) (v : ℕ × ℕ) (u : ℕ) : ℝ :=
    if row A D v u then 1 else 0
  let primes (B Z : ℕ) := (Nat.primesLE Z).filter (fun p => B<p)
  let mass (B Z : ℕ) := 18*∑ p∈primes B Z, Real.log p/p
  let value (A D B Z u : ℕ) : ℝ :=
    ∑ v∈(primes B Z ×ˢ range 18), Real.log v.1*indicator A D v u
  ∀ (B T : ℕ) (hb : 60≤B) (bmax : B≤216)
      (hs : threshold T B < (smooth T B).card)
      (sieve : ∃ E : Finset ℕ, E.card ≤ 18*(T/B+Nat.sqrt (scale B*T)+1) ∧
        ∀ u<T, u∉E → ∀ i∈range 18, ∀ p∈(quotient B u i).primeFactors,
            B<p ∧ (quotient B u i).factorization p=1),
  (Real.log ((scale B*T:ℕ):ℝ))^2 < 40000*(scale B:ℝ) := by
  intro M scale endpoint quotient smooth threshold row indicator primes mass value B T hb bmax hs sieve
  classical
  by_contra! long
  obtain ⟨E,ec,good⟩ := sieve
  let G := smooth T B \ (E ∪ range (T/512))
  have count : 5*T<64*G.card := admissible_count B T hb bmax hs E ec
  let X := scale B*T
  let Z := Nat.sqrt (2*X)
  let L := Real.log X
  let g := Real.log (2:ℝ)
  let l := Real.log Z
  have hor := horizon T B hs
  have sc : 2^330≤ scale B := (by decide +kernel : 2^330≤M*Nat.factorial 60).trans
    (Nat.mul_le_mul_left M (Nat.factorial_le hb))
  have xl : 2^660≤X := calc
    2^660 = 2^330*2^330 := pow_add 2 330 330
    _ ≤ _ := Nat.mul_le_mul sc (sc.trans hor.2)
  have xp : 0<X := by omega
  have zp : 0<Z := Nat.sqrt_pos.mpr (by omega)
  have sqz : Z^2≤2*X := Nat.sqrt_le' _
  have gpos : 0<g := Real.log_pos (by norm_num)
  have gone : g≤1 := by
    have hh := Real.log_le_sub_one_of_pos (x:=(2:ℝ)) (by norm_num)
    dsimp [g]; linarith
  have four : Real.log (4:ℝ)=2*g := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num [g]
  have hL : 660*g≤L := by
    have h := Real.log_le_log (x:=(2:ℝ)^660) (by positivity) (by exact_mod_cast xl : (2:ℝ)^660≤X)
    rw [Real.log_pow] at h
    simpa [g,L] using h
  have lz : 2*l≤L+g := by
    have h := Real.log_le_log (x:=(Z:ℝ)^2) (by positivity) (by exact_mod_cast sqz : (Z:ℝ)^2≤2*(X:ℝ))
    rw [Real.log_pow,Real.log_mul (by norm_num) (by exact_mod_cast xp.ne')] at h
    dsimp [l,L,g]; norm_num at h; linarith
  have zs : (Z:ℝ)^2≤2*(scale B:ℝ)*T := by
    dsimp [X] at sqz
    exact_mod_cast (by simpa [Nat.mul_assoc] using sqz : Z^2≤2*scale B*T)
  have h := variance_constants (scale B) T Z L l g (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast zp)) gpos gone hL lz zs long
  have mm : mass B Z ≤ 18*(l+2*g) := by
    unfold mass
    rw [← four]
    exact mul_le_mul_of_nonneg_left (prime_weight Z zp _ (filter_subset ..)) (by norm_num)
  let F u := value (scale B) (scale B-1) B Z u-mass B Z
  have dev u (hu : u∈G) : 8*L≤F u := by
    obtain ⟨sm,off⟩ := mem_sdiff.mp hu
    have late : T/512≤u := by
      have not : u∉range (T/512) := fun hh => off (mem_union_right _ hh)
      simpa using not
    have ht := mem_range.mp (mem_filter.mp sm).1
    have val := value_lower hb sm late (good u ht (fun hh => off (mem_union_left _ hh)))
    change 18*(L-15*g) ≤ value (scale B) (scale B-1) B Z u at val
    dsimp [F]
    linarith only [val,h.2,mm]
  have gu : G ⊆ range T := by
    intro u hu
    exact (mem_filter.mp (mem_sdiff.mp hu).1).1
  have sums : (G.card:ℝ)*(8*L)^2 ≤ ∑ u∈range T, F u^2 := by
    calc
      _ = ∑ _u∈G, (8*L)^2 := by simp
      _ ≤ ∑ u∈G, F u^2 := sum_le_sum (fun u hu => pow_le_pow_left₀ (by linarith : 0≤8*L) (dev u hu) 2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg gu (fun u _ _ => sq_nonneg _)
  have vv := uniform_variance B Z T hb zp
  rw [four] at vv
  change (∑ u∈range T, F u^2) ≤ 18*T*l*(l+2*g)+3*(18*(2*g)*Z)^2 at vv
  have ass : (5:ℝ)*T < 64*(G.card:ℝ) := by exact_mod_cast count
  have pos : 0<L := by linarith
  have imposs := mul_lt_mul_of_pos_right ass (sq_pos_of_pos pos)
  nlinarith only [sums,vv,h.1,imposs]

private theorem cofactor_digits :
  let nocarry (p n : ℕ) : Prop := ∀ a : ℕ, 2 ≤ a → n % p^a + n % p^a < p^a
  ∀ {p n c i m : ℕ} (prime : 2≤p) (hi : 2*i<p)
      (factor : n=p*c+i) (upper : 2*n<p^(m+1)),
  nocarry p n ↔ ∀ j < m-1, 2*((c/p^j)%p)<p := by
  intro nocarry p n c i m prime hi factor upper
  have ppos : 0<p := by omega
  have ip : i<p := by omega
  have div1 : n/p=c := by rw [factor,Nat.mul_add_div ppos,Nat.div_eq_of_lt ip]; omega
  have digit j : n/p^(j+1)=c/p^j := by
    rw [← div1,Nat.div_div_eq_div_mul,pow_succ']
  constructor
  · intro no j _
    have h := no (j+2) (by omega)
    have e := Nat.mod_mul (x:=n) (a:=p^(j+1)) (b:=p)
    rw [show p^(j+2)=p^(j+1)*p by ring,e,digit] at h
    by_contra! bad
    have u := Nat.mul_le_mul_left (p^(j+1)) bad
    nlinarith only [h,u,Nat.zero_le (n%p^(j+1))]
  · intro small
    have below (a : ℕ) (ha : a ≤ m) : 2*(n%p^a)<p^a := by
      induction a with
      | zero => simp [Nat.mod_one]
      | succ a ih =>
        rcases a with _|j
        · simpa [factor,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ip] using hi
        · have hlow := ih (by omega)
          have hhigh := small j (by omega)
          have hind : 2*((c/p^j)%p)+1 ≤ p := by omega
          have u := Nat.mul_le_mul_left (p^(j+1)) hind
          have e := Nat.mod_mul (x:=n) (a:=p^(j+1)) (b:=p)
          rw [show p^(j+1+1)=p^(j+1)*p by ring,e,digit]
          nlinarith only [hlow,u]
    intro a ha
    by_cases bound : a ≤ m
    · simpa [two_mul] using below a bound
    · have h := Nat.pow_le_pow_right ppos (by omega : m+1≤a)
      have v := Nat.mod_le n (p^a)
      omega

private theorem cofactor_factor :
  let M : ℕ := 2431 * Nat.factorial 18
  let endpoint (B u : ℕ) := M*(B.factorial*(u+1))-1
  let quotient (B u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  ∀ {B u i p : ℕ} (hi : i<18) (hd : p∣quotient B u i),
  endpoint B u = p*((i+1)*(quotient B u i/p))+i := by
  intro M endpoint quotient B u i p hi hd
  have dM : i+1∣M := (Nat.dvd_factorial (by omega) (by omega : i+1≤18)).trans (dvd_mul_left _ _)
  have cpos : 0<M/(i+1) := Nat.div_pos (by
    have mpos : 18≤M := by decide
    omega) (by omega)
  have pos := Nat.mul_pos cpos (Nat.mul_pos (Nat.factorial_pos B) (Nat.succ_pos u))
  change 0<M/(i+1)*(B.factorial*(u+1)) at pos
  have qeq : quotient B u i+1=M/(i+1)*(B.factorial*(u+1)) := Nat.sub_add_cancel pos
  have eq : (i+1)*(quotient B u i+1) = M*(B.factorial*(u+1)) := by
    rw [qeq,← Nat.mul_assoc,Nat.mul_div_cancel' dM]
  have pd := Nat.mul_div_cancel' hd
  change M*(B.factorial*(u+1))-1=_
  have r : (i+1)*(quotient B u i+1) = p*((i+1)*(quotient B u i/p))+i+1 := calc
    _ = (i+1)*(p*(quotient B u i/p)+1) := by rw [pd]
    _ = _ := by ring
  rw [← eq,r,Nat.add_sub_cancel]

private theorem deep_composite {n p w i B : ℕ} (hb : 60≤B) (big : B<p) (hi : i<18)
    (factor : n=p*((i+1)*w)+i) (lower : 1024*p^2<n)
    (smoothFactor : w.Prime → B<w → w^2≤2*n) :
    2≤w ∧ ¬w.Prime := by
  have pos : 0<w := by
    by_contra! z
    have : w=0 := by omega
    rw [this] at factor
    simp only [Nat.mul_zero,Nat.zero_add] at factor
    nlinarith only [lower,factor,hi,big,hb,Nat.le_self_pow (by decide : 2≠0) p]
  have pw : p ≤ p*w := Nat.le_mul_of_pos_right _ pos
  have iw : (i+1)*(p*w) ≤ 18*(p*w) := Nat.mul_le_mul_right _ (by omega)
  have cap : n≤19*(p*w) := by
    rw [factor,show p*((i+1)*w)=(i+1)*(p*w) by ring]
    omega
  have wide : 38*p < w := by
    by_contra! lo
    have bound := Nat.mul_le_mul_left p lo
    nlinarith only [bound,cap,lower,Nat.zero_le (p^2)]
  refine ⟨by omega,?_⟩
  intro pr
  have l := smoothFactor pr (by omega)
  have forced : w*w ≤ (38*p)*w := by nlinarith only [cap,l]
  have result := Nat.le_of_mul_le_mul_right forced pos
  omega

private theorem cofactor_interior_eq :
  let depth (B : ℕ) := 2*Nat.log 2 B+15
  let M : ℕ := 2431 * Nat.factorial 18
  let scale (B : ℕ) := M * B.factorial
  let endpoint (B u : ℕ) := M*(B.factorial*(u+1))-1
  let quotient (B u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let smooth (T B : ℕ) : Finset ℕ := (range T).filter fun u =>
    ∀ i ∈ range 18, ∀ p : ℕ, p.Prime → B < p → p ∣ quotient B u i →
      p^2 ≤ endpoint B u + endpoint B u
  let threshold (T B : ℕ) := 36*(T/B+Nat.sqrt (scale B*T)+1)
  let truncated (p n h : ℕ) := ∀ a ∈ Icc 2 (2*h), n%p^a+n%p^a < p^a
  let interior (T B K : ℕ) := (smooth T B).filter fun u =>
    ∃ i < 18, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ quotient B u i ∧
      T < p^(depth B) ∧ ∃ m : ℕ, 2 ≤ m ∧ m < 2*depth B ∧
        K*p^m < endpoint B u ∧ K*endpoint B u < p^(m+1) ∧ truncated p (endpoint B u) (depth B)
  let cofactorInterior (T B : ℕ) := (smooth T B).filter fun u =>
    ∃ i<18, ∃ p : ℕ, p.Prime ∧ B<p ∧ p∣quotient B u i ∧ T<p^(depth B) ∧
      ∃ m : ℕ, 2 ≤ m ∧ m<2*depth B ∧ 1024*p^m<endpoint B u ∧ 1024*endpoint B u<p^(m+1) ∧
        (2 ≤ quotient B u i/p ∧ ¬ (quotient B u i/p).Prime) ∧
        ∀ j < m-1, 2*((((i+1)*(quotient B u i/p))/p^j)%p)<p
  ∀ (T B : ℕ) (hb : 60≤B) (hs : threshold T B < (smooth T B).card),
  interior T B 1024 = cofactorInterior T B := by
  intro depth M scale endpoint quotient smooth threshold truncated interior cofactorInterior T B hb hs
  classical
  ext u
  unfold interior cofactorInterior
  simp only [mem_filter]
  apply and_congr_right
  intro sm
  have hor := horizon T B hs
  have endlt := endpoint_lt (B:=B) (mem_range.mp (mem_filter.mp sm).1)
  have top : endpoint B u ≤ T^2 := endlt.le.trans (by simpa [sq] using Nat.mul_le_mul_right T hor.2)
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  apply exists_congr
  intro p
  apply and_congr_right
  intro pr
  apply and_congr_right
  intro large
  apply and_congr_right
  intro div
  apply and_congr_right
  intro high
  apply exists_congr
  intro m
  apply and_congr_right
  intro mlo
  apply and_congr_right
  intro _
  apply and_congr_right
  intro deep
  apply and_congr_right
  intro upper
  have lo := Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_right pr.pos mlo)
  have factor := cofactor_factor hi div
  have comp := deep_composite hb large hi factor (lo.trans_lt deep) (fun wp wb => by
    have b := (mem_filter.mp sm).2 i (mem_range.mpr hi) _ wp wb (Nat.div_dvd_of_dvd div)
    simpa only [two_mul] using b)
  have digit_iff := (truncated_iff pr.two_le top high).symm.trans
    (cofactor_digits pr.two_le (by omega) factor (by omega : 2*endpoint B u<p^(m+1)))
  exact ⟨fun t => ⟨comp,digit_iff.mp t⟩,fun t => digit_iff.mpr t.2⟩

private theorem cofactor_restricted_eq :
  let depth (B : ℕ) := 2*Nat.log 2 B+15
  let M : ℕ := 2431 * Nat.factorial 18
  let scale (B : ℕ) := M * B.factorial
  let endpoint (B u : ℕ) := M*(B.factorial*(u+1))-1
  let quotient (B u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let smooth (T B : ℕ) : Finset ℕ := (range T).filter fun u =>
    ∀ i ∈ range 18, ∀ p : ℕ, p.Prime → B < p → p ∣ quotient B u i →
      p^2 ≤ endpoint B u + endpoint B u
  let threshold (T B : ℕ) := 36*(T/B+Nat.sqrt (scale B*T)+1)
  let truncated (p n h : ℕ) := ∀ a ∈ Icc 2 (2*h), n%p^a+n%p^a < p^a
  let restricted (T B : ℕ) : Finset ℕ := (smooth T B).filter fun u =>
    ∃ i < 18, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ quotient B u i ∧
      T < p^(depth B) ∧ p^2 ≤ endpoint B u ∧
      Nat.log p (2*endpoint B u) = Nat.log p (endpoint B u) ∧ truncated p (endpoint B u) (depth B)
  let cofactorRestricted (T B : ℕ) := (smooth T B).filter fun u =>
    ∃ i<18, ∃ p : ℕ, p.Prime ∧ B<p ∧ p∣quotient B u i ∧ T<p^(depth B) ∧
      p^2≤endpoint B u ∧ Nat.log p (2*endpoint B u) = Nat.log p (endpoint B u) ∧
      ∀ j < Nat.log p (endpoint B u)-1, 2*((((i+1)*(quotient B u i/p))/p^j)%p)<p
  ∀ (T B : ℕ) (hb : 60≤B) (hs : threshold T B < (smooth T B).card),
  restricted T B = cofactorRestricted T B := by
  intro depth M scale endpoint quotient smooth threshold truncated restricted cofactorRestricted T B hb hs
  classical
  ext u
  unfold restricted cofactorRestricted
  simp only [mem_filter]
  apply and_congr_right
  intro sm
  have hor := horizon T B hs
  have endlt := endpoint_lt (B:=B) (mem_range.mp (mem_filter.mp sm).1)
  have top : endpoint B u ≤ T^2 := endlt.le.trans (by simpa [sq] using Nat.mul_le_mul_right T hor.2)
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  apply exists_congr
  intro p
  apply and_congr_right
  intro pr
  apply and_congr_right
  intro large
  apply and_congr_right
  intro div
  apply and_congr_right
  intro high
  apply and_congr_right
  intro _
  apply and_congr_right
  intro jump
  have upper := Nat.lt_pow_succ_log_self pr.one_lt (2*endpoint B u)
  rw [jump] at upper
  exact (truncated_iff pr.two_le top high).symm.trans
    (cofactor_digits pr.two_le (by omega) (cofactor_factor hi div) upper)

private theorem eventually_sparseBoundaries :
  let depth (B : ℕ) := 2*Nat.log 2 B+15
  let M : ℕ := 2431 * Nat.factorial 18
  let endpoint (B u : ℕ) := M*(B.factorial*(u+1))-1
  let quotient (B u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let band (T B K H s : ℕ) := (range T).filter fun u =>
    ∃ i < 18, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ quotient B u i ∧
      p^(s+2) ≤ H*endpoint B u ∧ endpoint B u ≤ K*p^(s+2)
  let sparseBoundaries (B T : ℕ) : Prop :=
    (2*B)*((range (2*depth B)).biUnion (band T B 1024 1024)).card ≤ T
  ∀ (B : ℕ) (hb : 60 ≤ B),
  ∃ L, ∀ T ≥ L, sparseBoundaries B T := by
  intro depth M endpoint quotient band sparseBoundaries B hb
  exact finite_bands_rare B 1024 1024 (2*depth B) (2*B) hb (by decide)

theorem estimates : H1 ∧ (H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2) := by
  classical
  let depth (B : ℕ) := 2*Nat.log 2 B+15
  let M : ℕ := 2431 * Nat.factorial 18
  let scale (B : ℕ) := M * B.factorial
  let endpoint (B u : ℕ) := M*(B.factorial*(u+1))-1
  let quotient (B u i : ℕ) := M/(i+1)*(B.factorial*(u+1))-1
  let smooth (T B : ℕ) : Finset ℕ := (range T).filter fun u =>
    ∀ i ∈ range 18, ∀ p : ℕ, p.Prime → B < p → p ∣ quotient B u i →
      p^2 ≤ endpoint B u + endpoint B u
  let threshold (T B : ℕ) := 36*(T/B+Nat.sqrt (scale B*T)+1)
  let truncated (p n h : ℕ) := ∀ a ∈ Icc 2 (2*h), n%p^a+n%p^a < p^a
  let restricted (T B : ℕ) : Finset ℕ := (smooth T B).filter fun u =>
    ∃ i < 18, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ quotient B u i ∧
      T < p^(depth B) ∧ p^2 ≤ endpoint B u ∧
      Nat.log p (2*endpoint B u) = Nat.log p (endpoint B u) ∧ truncated p (endpoint B u) (depth B)
  let failures (T B : ℕ) := (smooth T B).filter fun u =>
    ¬ ∀ i ∈ range 18, ∀ p : ℕ, p.Prime → B < p → p ∣ quotient B u i →
      ∃ a : ℕ, 2 ≤ a ∧ p^a ≤ endpoint B u%p^a+endpoint B u%p^a
  let band (T B K H s : ℕ) := (range T).filter fun u =>
    ∃ i < 18, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ quotient B u i ∧
      p^(s+2) ≤ H*endpoint B u ∧ endpoint B u ≤ K*p^(s+2)
  let interior (T B K : ℕ) := (smooth T B).filter fun u =>
    ∃ i < 18, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ quotient B u i ∧
      T < p^(depth B) ∧ ∃ m : ℕ, 2 ≤ m ∧ m < 2*depth B ∧
        K*p^m < endpoint B u ∧ K*endpoint B u < p^(m+1) ∧ truncated p (endpoint B u) (depth B)
  let cofactorInterior (T B : ℕ) := (smooth T B).filter fun u =>
    ∃ i<18, ∃ p : ℕ, p.Prime ∧ B<p ∧ p∣quotient B u i ∧ T<p^(depth B) ∧
      ∃ m : ℕ, 2 ≤ m ∧ m<2*depth B ∧ 1024*p^m<endpoint B u ∧ 1024*endpoint B u<p^(m+1) ∧
        (2 ≤ quotient B u i/p ∧ ¬ (quotient B u i/p).Prime) ∧
        ∀ j < m-1, 2*((((i+1)*(quotient B u i/p))/p^j)%p)<p
  let cofactorRestricted (T B : ℕ) := (smooth T B).filter fun u =>
    ∃ i<18, ∃ p : ℕ, p.Prime ∧ B<p ∧ p∣quotient B u i ∧ T<p^(depth B) ∧
      p^2≤endpoint B u ∧ Nat.log p (2*endpoint B u) = Nat.log p (endpoint B u) ∧
      ∀ j < Nat.log p (endpoint B u)-1, 2*((((i+1)*(quotient B u i/p))/p^j)%p)<p
  let admissible (B T : ℕ) : Prop :=
    69 ≤ B ∧ (216 < B ∨ (Real.log ((scale B*T:ℕ):ℝ))^2 < 40000*(scale B:ℝ))
  let sparseBoundaries (B T : ℕ) : Prop :=
    (2*B)*((range (2*depth B)).biUnion (band T B 1024 1024)).card ≤ T
  constructor
  · refine ⟨?_,eventually_sparseBoundaries⟩
    change ∀ B T : ℕ, 60≤B → threshold T B < (smooth T B).card → admissible B T
    intro B T hb hs
    refine ⟨lower_smooth_threshold T B hb hs,?_⟩
    by_cases h : 216<B
    · exact Or.inl h
    · exact Or.inr (smooth_bounded_horizon B T hb (by omega) hs
        (OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1.squarefree_rough_sieve B T (by omega)))
  · intro one exception interior_case
    change ∀ B : ℕ, 60≤B → ∀ T : ℕ, threshold T B < (smooth T B).card → (failures T B).card ≤ (smooth T B).card/2
    intro B hb T hs
    have feasible := one.1
    change ∀ B T : ℕ, 60≤B → threshold T B < (smooth T B).card → admissible B T at feasible
    change ∀ B T : ℕ, admissible B T → threshold T B < (smooth T B).card → ¬ sparseBoundaries B T →
      (cofactorRestricted T B).card+T/(2*B) ≤ (smooth T B).card/2 at exception
    change ∀ B T : ℕ, admissible B T → threshold T B < (smooth T B).card → sparseBoundaries B T →
      (cofactorInterior T B).card+T/B ≤ (smooth T B).card/2 at interior_case
    have ok := feasible B T hb hs
    have small : (failures T B).card ≤ (restricted T B).card+T/(2*B) := residual_bound T B hb hs
    by_cases sparse : sparseBoundaries B T
    · have mid : (restricted T B).card ≤ (interior T B 1024).card+((range (2*depth B)).biUnion (band T B 1024 1024)).card :=
        (card_le_card (isolate_boundary T B 1024 (by decide) hs)).trans (card_union_le ..)
      have b := sparse
      unfold sparseBoundaries at b
      have a := Nat.div_mul_le_self T (2*B)
      have budget : ((range (2*depth B)).biUnion (band T B 1024 1024)).card+T/(2*B) ≤ T/B := by
        apply (Nat.le_div_iff_mul_le (by omega : 0<B)).mpr
        nlinarith only [a,b]
      have eq : interior T B 1024 = cofactorInterior T B := cofactor_interior_eq T B hb hs
      have interior_bound := interior_case B T ok hs sparse
      rw [← eq] at interior_bound
      omega
    · have eq : restricted T B = cofactorRestricted T B := cofactor_restricted_eq T B hb hs
      rw [eq] at small
      exact small.trans (exception B T ok hs sparse)


end

theorem feasibility : H1 := estimates.1

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := estimates.2

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
