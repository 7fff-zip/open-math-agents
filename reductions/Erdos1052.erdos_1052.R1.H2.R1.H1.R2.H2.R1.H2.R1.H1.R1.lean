import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R1

/-!
# Exterior factors of a prime chain rooted at a repeated prime of exponent two

For a simple chain ending at C = 2^(k+1)(p−1)+1, no chain prime divides p²+1.
A divisor of that form would force p+1=2^(j+2). Under that equality a run through j≥9
forces p=1 modulo 11 and 5 divides j+1, making the preceding term a
composite value of the sixth cyclotomic polynomial. The shorter cases
are excluded directly.

Remove the square and the entire maximal chain. Write M for the product
of the remaining prime powers and U for their shifted product. The unitary
identity in lowest terms gives U/M = pC / (2^k (p²+1)). The exterior data
therefore determine p, C and k, and contain one fewer repeated odd prime.
The two open steps bound the binary valuation of the reduced denominator
according as one exterior row supplies both numerator primes, or two
different exterior rows supply them separately. Every shared supplier base
satisfies a^(p−1)=1 modulo C. This also holds for the terminal supplier
when its exponent has no higher binary valuation than the other supplier.
Conversely, reattaching the square and chain to admissible exterior rows
reconstructs a unitary perfect integer.

The chain telescope and the period of two modulo eleven appear separately
in earlier board reductions. The square exclusion, combination with the
exterior fraction and the reconstruction below are derived here.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1

open Finset
open scoped BigOperators

/-- Any divisor of a square shift congruent to one modulo the root minus one,
with quotient slope at least two, must be the entire odd half. -/
theorem chain_square_cofactor {p d : ℕ} (hp : 5≤p) (hd : 2≤d)
    (ret : d*(p-1)+1 ∣ p^2+1) : p+1=2*d ∧ p^2+1=2*(d*(p-1)+1) := by
  obtain ⟨c,hc⟩ := ret
  let t := p-1
  have pt : p=t+1 := by dsimp [t]; omega
  have t3 : 3≤t := by omega
  change p^2+1=(d*t+1)*c at hc
  have small : c<t := by
    by_contra! big
    have step : 2*t+1 ≤ d*t+1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _
    have bad := Nat.mul_le_mul step big
    rw [← hc,pt] at bad
    nlinarith
  have row : d*t+1 ≡ 1 [MOD t] := by simp
  have root : p ≡ 1 [MOD t] := by rw [pt]; simp
  have shift : p^2+1 ≡ 2 [MOD t] := (root.pow 2).add_right 1
  rw [hc] at shift
  have modc : c ≡ 2 [MOD t] := by simpa only [one_mul] using ((row.mul_right c).symm.trans shift)
  change c%t=2%t at modc
  rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega : 2<t)] at modc
  rw [modc] at hc
  have cancel : t*(p+1)=t*(2*d) := by rw [pt] at hc ⊢; nlinarith
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega) cancel, by simpa only [mul_comm] using hc⟩

theorem chain_square_return {p j : ℕ} (hp : 5≤p)
    (ret : 2^(j+1)*(p-1)+1 ∣ p^2+1) :
    p+1=2^(j+2) ∧ p^2+1=2*(2^(j+1)*(p-1)+1) := by
  have hd : 2 ≤ 2^(j+1) := by rw [pow_succ]; have := Nat.two_pow_pos j; omega
  obtain ⟨first,second⟩ := chain_square_cofactor hp hd ret
  exact ⟨by simpa only [pow_succ' 2 (j+1)] using first, second⟩

private theorem chain_eleven_table : ∀ r : Fin 11, r.val≠0 →
    ∃ s : Fin 10, (2^(s.val+1)*r.val+1)%11=0 := by decide

/-- A full run of ten successors forces the root to be one modulo eleven. -/
theorem chain_mod_eleven {p i : ℕ} (hp : 31≤p) (hi : 9≤ i)
    (chain : ∀ j≤ i, (2^(j+1)*(p-1)+1).Prime) : p%11=1 := by
  have zero : (p-1)%11=0 := by
    by_contra non
    let r : Fin 11 := ⟨(p-1)%11,Nat.mod_lt _ (by decide)⟩
    obtain ⟨s,kill⟩ := chain_eleven_table r non
    change (2^(s.val+1)*((p-1)%11)+1)%11=0 at kill
    have red : 2^(s.val+1)*(p-1)+1 ≡ 2^(s.val+1)*((p-1)%11)+1 [MOD 11] :=
      (((Nat.mod_modEq (p-1) 11).symm).mul_left _).add_right _
    have hd : 11 ∣ 2^(s.val+1)*(p-1)+1 := Nat.dvd_of_mod_eq_zero (Eq.trans red kill)
    have sq := chain s.val (by have := s.isLt; omega)
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide) sq).mp hd
    have low := Nat.le_mul_of_pos_left (p-1) (pow_pos (by decide : 0<(2:ℕ)) (s.val+1))
    omega
  omega

/-- On a Mersenne root, the preceding congruence forces a fifth-power factorization. -/
theorem chain_five_multiplier {p j : ℕ} (p11 : p%11=1) (power : p+1=2^(j+2)) : 5∣j+1 := by
  have cycle (k : ℕ) : 2^k ≡ 2^(k%10) [MOD 11] := by
    calc 2^k = 2^(k%10+10*(k/10)) := by rw [Nat.mod_add_div]
         _ = 2^(k%10)*(2^10)^(k/10) := by rw [pow_add,pow_mul]
         _ ≡ 2^(k%10)*1^(k/10) [MOD 11] := ((by decide : 2^10 ≡ 1 [MOD 11]).pow _).mul_left _
         _ = _ := by simp
  have orig : 2^(j+2)%11=2 := by rw [←power,Nat.add_mod,p11]
  have red : 2^((j+2)%10)%11=2 := Eq.trans (cycle (j+2)).symm orig
  have inv : ∀ r : Fin 10, 2^r.val%11=2 → r.val=1 := by decide
  have one := inv ⟨(j+2)%10,Nat.mod_lt _ (by decide)⟩ red
  dsimp at one
  omega

/-- A fifth-power argument makes the sixth cyclotomic value composite. -/
theorem fifth_sixth_composite {x N : ℕ} (hx : 2 ≤ x)
    (hN : N + x ^ 5 = x ^ 10 + 1) : ¬ N.Prime := by
  let d := x ^ 2 + 1 - x
  have hxx : x ≤ x ^ 2 := by simpa [pow_two] using Nat.le_mul_of_pos_left x (by omega : 0 < x)
  have hd : d + x = x ^ 2 + 1 := Nat.sub_add_cancel (by omega)
  have hx2 : 2 * x ≤ x ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right x hx
  have htwo : 1 < d := by omega
  have h25 : x ^ 2 ≤ x ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hfive : 3 ≤ x ^ 5 := by omega
  have h55 : 3 * x ^ 5 ≤ x ^ 10 := by
    calc
      _ ≤ x ^ 5 * x ^ 5 := Nat.mul_le_mul_right _ hfive
      _ = _ := by ring
  have hless : d < N := by omega
  have hDz : (d : ℤ) + x = (x : ℤ) ^ 2 + 1 := by exact_mod_cast hd
  have hNz : (N : ℤ) + (x : ℤ) ^ 5 = (x : ℤ) ^ 10 + 1 := by exact_mod_cast hN
  have hdz : (d : ℤ) = (x : ℤ)^2 - x + 1 := by linarith only [hDz]
  have hnz : (N : ℤ) = (x : ℤ)^10 - (x : ℤ)^5 + 1 := by linarith only [hNz]
  have divides : (d : ℤ) ∣ (N : ℤ) := by
    refine ⟨(x : ℤ)^8 + (x : ℤ)^7 - (x : ℤ)^5 - (x : ℤ)^4 -
      (x : ℤ)^3 + x + 1, ?_⟩
    rw [hdz, hnz]
    ring
  have hdN : d ∣ N := by exact_mod_cast divides
  intro primeN
  rcases (Nat.dvd_prime primeN).mp hdN with h | h <;> omega

/-- No long prime prefix can end at a Mersenne root of this prescribed size. -/
theorem long_mersenne_gap {p j : ℕ} (hj : 9 ≤ j)
    (power : p + 1 = 2 ^ (j+2)) (five : 5 ∣ j+1)
    (chain : ∀ k ≤ j, (2 ^ (k+1) * (p-1) + 1).Prime) : False := by
  obtain ⟨b, hb⟩ := five
  have hbpos : 1 ≤ b := by omega
  let x : ℕ := 2 ^ b
  have hx : 2 ≤ x := by simpa [x] using Nat.pow_le_pow_right (by decide : 0 < 2) hbpos
  have hxp : 2 ^ (j+1) = x ^ 5 := by rw [hb, Nat.mul_comm, pow_mul]
  have hjpow : 2 ^ j * 2 = x ^ 5 := by simpa only [pow_succ] using hxp
  have hpow : p + 1 = 2 * x ^ 5 := by
    calc
      _ = 2 ^ (j+1) * 2 := by simpa only [pow_succ] using power
      _ = _ := by rw [hxp, Nat.mul_comm]
  have hsub : p - 1 + 1 = p := by
    have h : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    omega
  have hprev := chain (j-1) (by omega)
  have hj1 : j-1+1 = j := by omega
  rw [hj1] at hprev
  apply fifth_sixth_composite hx _ hprev
  have hp : p - 1 = 2 * (x ^ 5 - 1) := by omega
  have hr : 1 ≤ x ^ 5 := Nat.one_le_pow _ _ (by omega)
  nlinarith only [hsub, hpow, hjpow, congrArg (fun t : ℕ => t*(2^j)) hpow,
    congrArg (fun t : ℕ => t*(x^5)) hjpow, congrArg (fun t : ℕ => t*(2^j)) hsub]

theorem short_mersenne_gap {p j : ℕ} (hj : j < 9) (hp : p.Prime)
    (h31 : 31 ≤ p) (mod15 : p % 15 = 1) (power : p+1=2^(j+2))
    (chain : ∀ k ≤ j, (2^(k+1)*(p-1)+1).Prime) : False := by
  have hj1 : 1 ≤ j := by
    by_contra! hz
    have : j = 0 := by omega
    subst j
    norm_num at power
    omega
  have h31ne : p ≠ 31 := by
    rintro rfl
    have bad := chain 1 hj1
    norm_num at bad
  have h511ne : p ≠ 511 := by
    rintro rfl
    norm_num at hp
  have hj8 : j ≤ 8 := by omega
  interval_cases j <;> norm_num at power <;> omega

/-- The shifted root square is coprime to every prime in the simple run. -/
theorem chain_no_square_return {p k : ℕ} (pp : p.Prime) (hp : 31≤p)
    (p15 : p%15=1) (chain : ∀ j≤k, (2^(j+1)*(p-1)+1).Prime) :
    ∀ j≤k, ¬2^(j+1)*(p-1)+1 ∣ p^2+1 := by
  intro j hj hit
  have run (s : ℕ) (hs : s≤j) := chain s (hs.trans hj)
  have root := (chain_square_return (by omega) hit).1
  by_cases small : j < 9
  · exact short_mersenne_gap small pp hp p15 root run
  · have nine : 9 ≤ j := by omega
    have eleven := chain_mod_eleven hp nine run
    exact long_mersenne_gap nine root (chain_five_multiplier eleven root) run

theorem chain_shared_even {a p C e : ℕ} (ap : a.Prime) (a2 : a≠2)
    (pp : p.Prime) (p2 : p≠2) (cp : C.Prime) (c2 : C≠2)
    (joint : p*C∣1+a^e) : 2*(p*C)∣1+a^e := by
  have ac : 2 ∣ 1+a^e := by
    obtain ⟨v,hv⟩ := (ap.odd_of_ne_two a2).pow (n:=e)
    exact ⟨v+1,by omega⟩
  have pc := (Nat.coprime_primes Nat.prime_two pp).mpr p2.symm
  have cc := (Nat.coprime_primes Nat.prime_two cp).mpr c2.symm
  exact (pc.mul_right cc).mul_dvd_of_dvd_of_dvd ac joint

theorem chain_normalize {M U A B : ℕ} (m0 : 0 < M) (a0 : 0 < A)
    (ab : A.Coprime B) (eqn : A * U = B * M) :
    M / M.gcd U = A ∧ U / M.gcd U = B := by
  have am : A ∣ M := ab.dvd_of_dvd_mul_left (eqn ▸ dvd_mul_right A U)
  obtain ⟨s, hs⟩ := am
  have hs0 : 0 < s := by
    by_contra! h
    have sz : s = 0 := by omega
    rw [sz, Nat.mul_zero] at hs
    omega
  have cancel : A * U = A * (B*s) := by rw [eqn,hs]; ring
  have hu : U = B*s := Nat.eq_of_mul_eq_mul_left a0 cancel
  rw [hs,hu,Nat.gcd_mul_right,ab.gcd_eq_one,one_mul]
  exact ⟨Nat.mul_div_cancel _ hs0, Nat.mul_div_cancel _ hs0⟩

theorem chain_prime_square_two {p : ℕ} (pp : p.Prime) (p2 : p ≠ 2) :
    (p^2 + 1).factorization 2 = 1 := by
  obtain ⟨k,hk⟩ := pp.odd_of_ne_two p2
  have h : p ^ 2 + 1 = 2 * (2*(k^2+k)+1) := by rw [hk]; ring
  have odd : ¬ 2 ∣ 2*(k^2+k)+1 := by omega
  rw [h,Nat.factorization_mul (by decide) (by positivity),Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd odd,
    add_zero]

/-- The reduced exterior numerator determines the square root and terminal prime,
and the binary valuation of its denominator recovers the chain index. -/
theorem chain_coordinates {M U p C k : ℕ} (m0 : 0<M) (pp : p.Prime) (p2 : p≠2)
    (cp : C.Prime) (pc : p<C) (away : ¬C∣p^2+1)
    (pm : p.Coprime M) (cm : C.Coprime M)
    (eqn : 2^k*(p^2+1)*U = p*C*M) :
    let g := M.gcd U
    M/g = 2^k*(p^2+1) ∧ U/g = p*C ∧ (U/g).minFac = p ∧ (U/g)/p = C ∧
    (M/g).factorization 2 = k+1 ∧ U.factorization p=1 ∧ U.factorization C=1 := by
  dsimp only
  have p2c : p.Coprime 2 := (Nat.coprime_primes pp Nat.prime_two).mpr p2
  have c2c : C.Coprime 2 := (Nat.coprime_primes cp Nat.prime_two).mpr (by
    have := pp.two_le; omega)
  have ps : p.Coprime (p^2+1) := pp.coprime_iff_not_dvd.mpr <| by
    intro h
    have hh : p ∣ p^2 := dvd_pow_self p (by decide)
    have one : p∣1 := (Nat.dvd_add_right hh).mp h
    exact pp.not_dvd_one one
  have cs : C.Coprime (p^2+1) := cp.coprime_iff_not_dvd.mpr away
  have ab : (2^k*(p^2+1)).Coprime (p*C) :=
    ((p2c.pow_right _).mul_right ps).symm.mul_right ((c2c.pow_right _).mul_right cs).symm
  obtain ⟨hd,hu⟩ := chain_normalize m0 (by positivity) ab eqn
  have pcC : p.Coprime C := (Nat.coprime_primes pp cp).mpr pc.ne
  have dv : (p*C).minFac ∣ p*C := Nat.minFac_dvd _
  have mfp : (p*C).minFac.Prime := Nat.minFac_prime (by
    have := Nat.mul_le_mul pp.two_le cp.two_le; omega)
  have lim := Nat.minFac_le_of_dvd pp.two_le (dvd_mul_right p C)
  have mf : (p*C).minFac = p := by
    rcases mfp.dvd_mul.mp dv with a | a
    · exact (Nat.prime_dvd_prime_iff_eq mfp pp).mp a
    · have := (Nat.prime_dvd_prime_iff_eq mfp cp).mp a
      omega
  have gpos := Nat.gcd_pos_of_pos_left U m0
  have gM := Nat.gcd_dvd_left M U
  have gp := pm.coprime_dvd_right gM
  have gc := cm.coprime_dvd_right gM
  have ueq : U = (p*C)*(M.gcd U) := by
    rw [←hu,Nat.div_mul_cancel (Nat.gcd_dvd_right M U)]
  have up (r : ℕ) (rp : r.Prime) (rg : r.Coprime (M.gcd U)) :
      U.factorization r=(p*C).factorization r := by
    have nd := rp.coprime_iff_not_dvd.mp rg
    rw [ueq,Nat.factorization_mul (Nat.mul_ne_zero pp.ne_zero cp.ne_zero) gpos.ne',
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nd, add_zero]
  refine ⟨hd,hu,hu ▸ mf,?_,?_,?_,?_⟩
  · rw [hu,Nat.mul_div_cancel_left _ pp.pos]
  · rw [hd,Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,chain_prime_square_two pp p2]
  · rw [up p pp gp,Nat.factorization_mul pp.ne_zero cp.ne_zero,Finsupp.add_apply,
      pp.factorization_self,Nat.factorization_eq_zero_of_not_dvd (pp.coprime_iff_not_dvd.mp pcC),
      add_zero]
  · rw [up C cp gc,Nat.factorization_mul pp.ne_zero cp.ne_zero,Finsupp.add_apply,
      cp.factorization_self,Nat.factorization_eq_zero_of_not_dvd (cp.coprime_iff_not_dvd.mp pcC.symm),
      zero_add]

open Finset

theorem chain_larger {p : ℕ} (pl : 2 ≤ p) (j : ℕ) : p < 2^(j+1)*(p-1)+1 := by
  have two : 2 ≤ 2^(j+1) := by rw [pow_succ]; have := Nat.two_pow_pos j; omega
  have h := Nat.mul_le_mul_right (p-1) two
  omega

theorem chain_layout {n p k : ℕ} {S : Finset ℕ} (c : ℕ→ℕ)
    (shape : ∀ j, c j = 2^(j+1)*(p-1)+1) (n0 : n≠0) (pS : p∈S)
    (hS : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (run : ∀ j≤k, c j∈n.primeFactors ∧ c j∉S) :
    let F := n.primeFactors \ insert p ((range (k+1)).image c)
    (∀ r∈F, r.Prime ∧ 0<n.factorization r) ∧ p∉F ∧
    (∀ j≤k, (c j).Prime ∧ c j∉F ∧ n.factorization (c j)=1) ∧
    F.filter (fun r => r≠2 ∧ 2≤n.factorization r) = S.erase p := by
  classical
  let F := n.primeFactors \ insert p ((range (k+1)).image c)
  change (∀ r∈F, _) ∧ p∉F ∧ (∀ j≤k, _) ∧ F.filter _ = _
  have pp := ((hS p).mp pS).1
  have pfirst (j : ℕ) : p<c j := shape j ▸ chain_larger pp.two_le j
  have valid {r : ℕ} (hr : r∈n.primeFactors) : r.Prime ∧ 0<n.factorization r :=
    ⟨Nat.prime_of_mem_primeFactors hr,
     (Nat.prime_of_mem_primeFactors hr).dvd_iff_one_le_factorization n0 |>.mp
       (Nat.dvd_of_mem_primeFactors hr)⟩
  have pout : p∉F := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have vals (j : ℕ) (hj : j≤k) : (c j).Prime ∧ c j∉F ∧ n.factorization (c j)=1 := by
    obtain ⟨mem,off⟩ := run j hj
    obtain ⟨pr,positive⟩ := valid mem
    have exc : c j∉F := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem (mem_image_of_mem c
      (mem_range.mpr (by omega : j<k+1))))
    have sq : ¬2≤n.factorization (c j) := fun le => off ((hS _).mpr ⟨pr,
      by have := pfirst j; have := pp.two_le; omega,
      (pr.pow_dvd_iff_le_factorization n0).mpr le⟩)
    exact ⟨pr,exc,by omega⟩
  refine ⟨fun _ h => valid (mem_sdiff.mp h).1,pout,vals,?_⟩
  ext r
  constructor
  · intro h
    obtain ⟨hr,r2,re⟩ := mem_filter.mp h
    have pr := (valid (mem_sdiff.mp hr).1).1
    exact mem_erase.mpr ⟨fun equal => pout (equal ▸ hr), (hS r).mpr
      ⟨pr,r2,(pr.pow_dvd_iff_le_factorization n0).mpr re⟩⟩
  · intro h
    obtain ⟨rp,rs⟩ := mem_erase.mp h
    obtain ⟨pr,r2,rn⟩ := (hS r).mp rs
    have dv : r ∣ n := (dvd_pow_self r (by decide : 2 ≠ 0)).trans rn
    have extF : r∈F := by
      apply mem_sdiff.mpr
      refine ⟨pr.mem_primeFactors dv n0,?_⟩
      rw [mem_insert]
      rintro (eq | mem)
      · exact rp eq
      · obtain ⟨j,hj,eq⟩ := mem_image.mp mem
        exact (run j (by simpa using hj)).2 (eq ▸ rs)
    exact mem_filter.mpr ⟨extF,r2,(pr.pow_dvd_iff_le_factorization n0).mp rn⟩

private theorem chain_telescope {p : ℕ} (c : ℕ→ℕ)
    (shape : ∀ j, c j=2^(j+1)*(p-1)+1) (plo : 2≤p) (i : ℕ) :
    (∏ j∈range (i+1), (1+c j))*c i =
    2^(i+1)*p*(∏ j∈range (i+1), c j) := by
  have first : 1+c 0=2*p := by rw [shape]; norm_num; omega
  have next (j : ℕ) : 1+c (j+1)=2*c j := by
    simp only [shape, pow_succ 2 (j+1)]
    ring
  induction i with
  | zero => simp only [Nat.zero_add,prod_range_one,pow_one,first]
  | succ i ih =>
    rw [prod_range_succ (fun j => 1+c j),prod_range_succ (c),next]
    calc
      _ = 2*((∏ j∈range (i+1),(1+c j))*c i)*c (i+1) := by ring
      _ = _ := by rw [ih,pow_succ 2 (i+1)]; ring

/-- The cofactor and its shifted product after removing the square root and
the whole chain. Neither endpoint divides the remaining cofactor. -/
theorem chain_residual {n p i : ℕ} (c : ℕ→ℕ) (shape : ∀ j, c j=2^(j+1)*(p-1)+1)
    (hn : Erdos1052.IsUnitaryPerfect n) (pp : p.Prime)
    (plo : 2≤p) (square : n.factorization p=2)
    (simple : ∀ j ≤ i, c j∈n.primeFactors ∧ n.factorization (c j)=1) :
    let O := n.primeFactors \ insert p ((range (i+1)).image c)
    let M := ∏ r∈O,r^n.factorization r
    let U := ∏ r∈O,(1+r^n.factorization r)
    0<M ∧ 0<U ∧ 2^i*(p^2+1)*U=p*c i*M ∧ p.Coprime M ∧ (c i).Coprime M := by
  let D := insert p ((range (i+1)).image c)
  let O := n.primeFactors \ D
  let M := ∏ r∈O,r^n.factorization r
  let U := ∏ r∈O,(1+r^n.factorization r)
  change 0<M ∧ 0<U ∧ 2^i*(p^2+1)*U=p*c i*M ∧ p.Coprime M ∧ (c i).Coprime M
  have first : p<c 0 := by rw [shape]; norm_num; omega
  have inc : StrictMono (c) := strictMono_nat_of_lt_succ fun j => by
    have pos : 0<2^(j+1)*(p-1) := Nat.mul_pos (by positivity) (by omega)
    simp only [shape, pow_succ 2 (j+1)]
    nlinarith
  have outside : p ∉ (range (i+1)).image (c) := by
    rintro h
    obtain ⟨j,_,eq⟩ := mem_image.mp h
    exact (first.trans_le (inc.monotone (Nat.zero_le j))).ne eq.symm
  have subset : D⊆n.primeFactors := by
    apply Finset.insert_subset
    · rw [← Nat.support_factorization, Finsupp.mem_support_iff, square]; decide
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact (simple j (by simpa using hj)).1
  have split (f : ℕ→ℕ) : (∏ r∈n.primeFactors,f r) =
      (∏ r∈O,f r)*(f p*(∏ j∈range (i+1),f (c j))) := by
    calc
      _ = (∏ r∈n.primeFactors\D,f r)*(∏ r∈D,f r) := (prod_sdiff subset).symm
      _ = _ := by dsimp only [D,O]; rw [prod_insert outside,prod_image inc.injective.injOn]
  have valid {j : ℕ} (jmem : j∈range (i+1)) := (simple j (by simpa using jmem)).2
  have shifted : (∏ j∈range (i+1),(1+(c j)^n.factorization (c j))) =
      ∏ j∈range (i+1),(1+c j) := prod_congr rfl (fun j hj => by rw [valid hj, pow_one])
  have bases : (∏ j∈range (i+1),(c j)^n.factorization (c j)) =
      ∏ j∈range (i+1),c j := prod_congr rfl (fun j hj => by rw [valid hj,pow_one])
  have balance := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).2
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.2.ne',split, square, shifted] at balance
  have reconstruct := Nat.prod_primeFactors_pow_factorization hn.2.ne'
  rw [split, square, bases] at reconstruct
  let X := ∏ j∈range (i+1),c j
  let Y := ∏ j∈range (i+1),(1+c j)
  change U*((1+p^2)*Y)=2*n at balance
  change n=M*(p^2*X) at reconstruct
  rw [reconstruct] at balance
  have xPos : 0<X := prod_pos (fun j hj => (Nat.prime_of_mem_primeFactors
    (simple j (by simpa using hj)).1).pos)
  have mPos : 0<M := prod_pos (fun r hr => pow_pos
    (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hr).1).pos _)
  have uPos : 0<U := prod_pos (fun r _ => Nat.zero_lt_of_lt (Nat.lt_add_of_pos_left (by decide)))
  have tel : Y*c i=2^(i+1)*p*X := chain_telescope c shape plo i
  have cop {x : ℕ} (xp : x.Prime) (member : x∈D) : x.Coprime (M) := by
    apply xp.coprime_iff_not_dvd.mpr
    intro d
    change x∣∏ r∈O,r^n.factorization r at d
    obtain ⟨r,hr,h⟩ := (xp.prime.dvd_finsetProd_iff _).mp d
    have rp := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hr).1
    have eq := (Nat.prime_dvd_prime_iff_eq xp rp).mp (xp.dvd_of_dvd_pow h)
    exact (mem_sdiff.mp hr).2 (eq ▸ member)
  have memEnd : c i∈D := mem_insert_of_mem (mem_image_of_mem _ (by simp))
  refine ⟨mPos,uPos,?_,cop pp (mem_insert_self _ _),cop
    (Nat.prime_of_mem_primeFactors (simple i le_rfl).1) memEnd⟩
  apply Nat.eq_of_mul_eq_mul_right (show 0<2*p*X by positivity)
  calc
    2^i*(p^2+1)*U*(2*p*X) = (1+p^2)*U*(2^(i+1)*p*X) := by
      rw [pow_succ]; ring
    _ = (U*((1+p^2)*Y))*c i := by rw [←tel]; ring
    _ = _ := by rw [balance]; ring

/-- A simple prefix inside the support extends as far as its first failure. -/
theorem chain_maximal {n p i : ℕ} (S : Finset ℕ) (c : ℕ→ℕ)
    (shape : ∀ j, c j=2^(j+1)*(p-1)+1) (plo : 2≤p)
    (given : ∀ j ≤ i, c j∈n.primeFactors ∧ c j∉S) :
    ∃ k, i≤k ∧ (∀ j ≤ k, c j∈n.primeFactors ∧ c j∉S) ∧
      ¬(c (k+1)∈n.primeFactors ∧ c (k+1)∉S) := by
  let P := fun j => c j∈n.primeFactors ∧ c j∉S
  have nz := (Nat.mem_primeFactors.mp (given 0 (by omega)).1).2.2
  have large : n<c n := by
    rw [shape]
    have h := Nat.mul_le_mul_left (2^(n+1)) (show 1≤p-1 by omega)
    rw [Nat.mul_one] at h
    have := (n+1).lt_two_pow_self
    omega
  have failure : ∃ j, ¬P j := ⟨n,fun good => large.not_ge
    (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) (Nat.dvd_of_mem_primeFactors good.1))⟩
  let N := Nat.find failure
  have ends : ¬P N := Nat.find_spec failure
  have past : i<N := by
    by_contra! h
    exact ends (given N h)
  refine ⟨N-1,by omega,fun j hj => not_not.mp (Nat.find_min failure (by omega : j<N)),?_⟩
  simpa only [show N-1+1=N by omega] using ends

/-- An odd simple supplier of a maximal endpoint has multiplier at least four. -/
theorem terminal_simple_gap {n p k r : ℕ} (S : Finset ℕ) (c : ℕ→ℕ)
    (shape : ∀ j, c j=2^(j+1)*(p-1)+1)
    (stop : ¬(c (k+1)∈n.primeFactors ∧ c (k+1)∉S))
    (square : ∀ v∈S,v^2∣n) (rf : r∈n.primeFactors) (r2 : r≠2)
    (simple : n.factorization r=1) (donor : c k∣r+1) :
    r+1≠2*c k ∧ 4*c k≤r+1 := by
  have rp := Nat.prime_of_mem_primeFactors rf
  have absent : r∉S := by
    intro ins
    have := (rp.pow_dvd_iff_le_factorization (Nat.mem_primeFactors.mp rf).2.2).mp (square r ins)
    omega
  have step : c (k+1)+1=2*c k := by
    simp only [shape,pow_succ 2 (k+1)]
    ring
  have separate : r+1≠2*c k := by
    intro eq
    have ceq : c (k+1)=r := by omega
    exact stop (ceq ▸ ⟨rf,absent⟩)
  have co : Odd (c k) := by
    refine ⟨2^k*(p-1),?_⟩
    rw [shape,pow_succ]
    ring
  have two : 2∣r+1 := by have := Nat.odd_iff.mp (rp.odd_of_ne_two r2); omega
  have both := (Nat.prime_two.coprime_iff_not_dvd.mpr co.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd two donor
  obtain ⟨d,eq⟩ := both
  have twoD : 2≤d := by
    by_contra! h
    interval_cases d <;> simp_all
  refine ⟨separate,?_⟩
  rw [eq]
  nlinarith only [Nat.mul_le_mul_left (2*c k) twoD]

/-- A prime occurring exactly once in the row product occurs in one unique row. -/
theorem chain_unique_donor {F : Finset ℕ} {w : ℕ → ℕ} {t : ℕ}
    (positive : ∀ r ∈ F, 0<w r) (prime : t.Prime)
    (v : (∏ r ∈ F, w r).factorization t = 1) :
    ∃ r ∈ F, t∣w r ∧ ¬t^2∣w r ∧ ∀ s ∈ F, t∣w s → s=r := by
  have hit := Nat.dvd_of_factorization_pos (show (∏ r ∈ F, w r).factorization t ≠ 0 by rw [v]; decide)
  have no : ¬t^2 ∣ ∏ r ∈ F, w r := by
    rw [prime.pow_dvd_iff_le_factorization (Finset.prod_pos positive).ne',v]
    decide
  obtain ⟨r,hr,dr⟩ := (prime.prime.dvd_finsetProd_iff w).mp hit
  refine ⟨r,hr,dr, fun sq => no (sq.trans (Finset.dvd_prod_of_mem w hr)), ?_⟩
  intro s hs ds
  by_contra different
  have other := ds.trans (Finset.dvd_prod_of_mem w (Finset.mem_erase.mpr ⟨different,hs⟩))
  apply no
  rw [pow_two, ← F.mul_prod_erase w hr]
  exact Nat.mul_dvd_mul dr other

/-- The unique suppliers of two distinct single-copy primes either coincide in a
row divisible by their product, or each excludes the other prime. -/
theorem chain_two_donors {F : Finset ℕ} {w : ℕ → ℕ} {p c : ℕ}
    (positive : ∀ r ∈ F, 0<w r) (hp : p.Prime) (hc : c.Prime) (distinct : p≠c)
    (vp : (∏ r ∈ F, w r).factorization p=1) (vc : (∏ r ∈ F, w r).factorization c=1) :
    ∃ a ∈ F, ∃ b ∈ F,
      (p∣w a ∧ ¬p^2∣w a ∧ ∀ s ∈ F, p∣w s → s=a) ∧
      (c∣w b ∧ ¬c^2∣w b ∧ ∀ s ∈ F, c∣w s → s=b) ∧
      ((a=b ∧ p*c∣w a) ∨ (a≠b ∧ ¬c∣w a ∧ ¬p∣w b)) := by
  obtain ⟨a,ha,hap⟩ := chain_unique_donor positive hp vp
  obtain ⟨b,hb,hbc⟩ := chain_unique_donor positive hc vc
  refine ⟨a,ha,b,hb,hap,hbc,?_⟩
  by_cases ab : a=b
  · subst b
    exact Or.inl ⟨rfl,((Nat.coprime_primes hp hc).mpr distinct).mul_dvd_of_dvd_of_dvd hap.1 hbc.1⟩
  · exact Or.inr ⟨ab, fun h => ab (hbc.2.2 a ha h), fun h => ab (hap.2.2 b hb h).symm⟩

private theorem chain_orbit_two_nonzero {z : ℕ} (hz : 2<z) : (2 : ZMod z) ≠ 0 := by
  intro eq
  have hd := (ZMod.natCast_eq_zero_iff 2 z).mp (by exact_mod_cast eq)
  exact (not_le_of_gt hz) (Nat.le_of_dvd (by decide) hd)

/-- The zero class occurs along the chain precisely when the root difference
is in the subgroup generated by two. In that case it occurs within one period. -/
theorem chain_orbit_collision {p z : ℕ} (zp : z.Prime) (z2 : 2<z) (p1 : 1≤p) :
    let d := orderOf (2 : ZMod z)
    0<d ∧ d∣z-1 ∧ (((1:ZMod z)-(p:ZMod z))^d=1 ↔ ∃j<d,z∣2^(j+1)*(p-1)+1) := by
  intro d
  let : Fact z.Prime := ⟨zp⟩
  have period : d∣z-1 := ZMod.orderOf_dvd_card_sub_one (chain_orbit_two_nonzero z2)
  have pos : 0<d := Nat.pos_of_dvd_of_pos period (by omega)
  let : NeZero d := ⟨pos.ne'⟩
  have primitive : IsPrimitiveRoot (2:ZMod z) d := IsPrimitiveRoot.orderOf _
  have zero (j : ℕ) : z∣2^(j+1)*(p-1)+1 ↔ (2:ZMod z)^(j+1)*(1-(p:ZMod z))=1 := by
    rw [←ZMod.natCast_eq_zero_iff]
    push_cast [Nat.cast_sub p1]
    constructor <;> intro eq <;> linear_combination -eq
  refine ⟨pos,period,?_,?_⟩
  · intro inGroup
    obtain ⟨t,td,eq⟩ := primitive.eq_pow_of_pow_eq_one inGroup
    refine ⟨d-t-1,by omega,(zero _).mpr ?_⟩
    rw [←eq,←pow_add,show d-t-1+1+t=d by omega]
    exact primitive.pow_eq_one
  · rintro ⟨j,_,hit⟩
    have raised := congrArg (fun v : ZMod z => v^d) ((zero j).mp hit)
    have unit : ((2:ZMod z)^(j+1))^d=1 := by
      rw [←pow_mul,mul_comm (j+1) d,pow_mul,primitive.pow_eq_one,one_pow]
    simpa only [mul_pow,unit,one_pow,one_mul] using raised

/-- An orbit collision with the fixed repeated prime cuts off every longer
simple chain, even when a member of the chain is smaller than the modulus. -/
theorem chain_fixed_orbit {p z i : ℕ} (zp : z.Prime) (z2 : 2<z) (p1 : 1≤p)
    (chain : ∀j ≤ i, (2^(j+1)*(p-1)+1).Prime ∧ 2^(j+1)*(p-1)+1≠z)
    (hit : ((1:ZMod z)-(p:ZMod z))^(orderOf (2:ZMod z))=1) :
    i+1<orderOf (2:ZMod z) ∧ i+2<z := by
  obtain ⟨_,div,iff⟩ := chain_orbit_collision zp z2 p1
  obtain ⟨j,jd,kills⟩ := iff.mp hit
  have jbig : i<j := by
    by_contra! inside
    obtain ⟨pr,ne⟩ := chain j inside
    exact ne ((Nat.prime_dvd_prime_iff_eq zp pr).mp kills).symm
  have cap := Nat.le_of_dvd (by omega : 0<z-1) div
  omega

/-- At a prime congruent to five modulo eight, the order of two has
exactly two factors of two. -/
theorem chain_order_mod_eight {z : ℕ} (zp : z.Prime) (z5 : z%8=5) :
    orderOf (2:ZMod z)%8=4 := by
  let : Fact z.Prime := ⟨zp⟩
  let d := orderOf (2:ZMod z)
  change d%8=4
  have z2 : 2<z := by omega
  have two := chain_orbit_two_nonzero z2
  have neg : (-1:ZMod z)≠1 := by
    intro eq
    apply two
    linear_combination -eq
  have symbol : legendreSym z (2:ℤ) = -1 := by
    rw [legendreSym.at_two (by omega),ZMod.χ₈_nat_eq_if_mod_eight]
    simp [z5,show z%2=1 by omega]
  have euler := legendreSym.eq_pow z 2
  rw [symbol] at euler
  push_cast at euler
  obtain ⟨m,eq⟩ := ZMod.orderOf_dvd_card_sub_one two
  change z-1=d*m at eq
  have mo : Odd m := by
    by_contra no
    obtain ⟨t,ht⟩ := Nat.not_odd_iff_even.mp no
    have full : z-1=2*(d*t) := by rw [eq,show m=2*t by omega]; ring
    have half : z/2=d*t := by omega
    have yes : (2:ZMod z)^(z/2)=1 := by rw [half,pow_mul]; simp [d,pow_orderOf_eq_one]
    exact neg (euler.trans yes)
  have dmod : (d%8)*(m%8)%8=4 := by rw [←Nat.mul_mod,←eq]; omega
  have mr : m%2=1 := Nat.odd_iff.mp mo
  have table : ∀ a b : Fin 8, b.val%2=1 → a.val*b.val%8=4 → a.val=4 := by decide
  exact table ⟨d%8,Nat.mod_lt _ (by decide)⟩ ⟨m%8,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) dmod

/-- At a prime of binary order four times an odd integer, every square root of
minus one generates an obstruction on the second-kind chain above it. -/
theorem chain_square_order_bridge {z p u : ℕ} (hz : z.Prime) (_hz2 : 2<z)
    (hp : 1≤p) (hs : z∣p^2+1) (hu : Odd u) (ho : orderOf (2 : ZMod z)=4*u) :
    ∃ m : ℕ, m<4*u ∧ z∣2^m*(p-1)+1 := by
  let : Fact z.Prime := ⟨hz⟩
  have up := hu.pos
  let : NeZero (4*u) := ⟨by omega⟩
  have primitive : IsPrimitiveRoot (2 : ZMod z) (4*u) := IsPrimitiveRoot.iff_orderOf.mpr ho
  have half : (2 : ZMod z)^(2*u) = -1 := by
    have sq : ((2 : ZMod z)^(2*u))^2=1 := by
      rw [← pow_mul, show 2*u*2=4*u by omega, primitive.pow_eq_one]
    rcases sq_eq_one_iff.mp sq with bad|good
    · have divides := primitive.dvd_of_pow_eq_one _ bad
      have := Nat.le_of_dvd (show 0<2*u by omega) divides
      omega
    · exact good
  have root : (p : ZMod z)^2+1=0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_zero_iff _ _).mpr hs
  have quartic : (1-(p : ZMod z))^4 = -((2 : ZMod z)^2) := by
    linear_combination ((p : ZMod z)^2-4*p+5)*root
  have unity : (1-(p : ZMod z))^(4*u) = 1 := by
    rw [pow_mul, quartic, hu.neg_pow, ← pow_mul, half, neg_neg]
  have nonzero : 1-(p : ZMod z) ≠ 0 := by
    intro bad
    rw [bad, zero_pow (NeZero.ne (4*u))] at unity
    exact zero_ne_one unity
  have invUnity : ((1-(p : ZMod z))⁻¹)^(4*u)=1 := by rw [inv_pow,unity,inv_one]
  obtain ⟨m,hm,val⟩ := primitive.eq_pow_of_pow_eq_one invUnity
  have link : (2 : ZMod z)^m*(1-p)=1 := by rw [val, inv_mul_cancel₀ nonzero]
  refine ⟨m,hm,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  push_cast [Nat.cast_sub hp]
  linear_combination -link

/-- At every square-shift divisor, a chain collision forces the exact binary
order to be congruent to four modulo eight. -/
theorem chain_square_order_necessary {z p m : ℕ} (hz : z.Prime) (hz2 : 2<z) (hp : 1≤p)
    (hs : z∣p^2+1) (collision : z∣2^m*(p-1)+1) : orderOf (2 : ZMod z)%8=4 := by
  let : Fact z.Prime := ⟨hz⟩
  let T := orderOf (2 : ZMod z)
  have root : (p : ZMod z)^2+1=0 := by
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_zero_iff _ _).mpr hs
  have row : (2 : ZMod z)^m*(p-1)+1=0 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_two,Nat.cast_sub hp,Nat.cast_one]
      using (ZMod.natCast_eq_zero_iff _ _).mpr collision
  have link : (2 : ZMod z)^m*(1-p)=1 := by linear_combination -row
  have quartic : (1-(p : ZMod z))^4 = -((2 : ZMod z)^2) := by
    linear_combination ((p : ZMod z)^2-4*p+5)*root
  have fourth := congrArg (fun y : ZMod z => y^4) link
  change ((2 : ZMod z)^m*(1-p))^4=(1 : ZMod z)^4 at fourth
  rw [mul_pow,quartic,one_pow] at fourth
  have neg : (2 : ZMod z)^(4*m+2) = -1 := by
    rw [pow_add,show 4*m=m*4 by omega,pow_mul]
    linear_combination -fourth
  have noHalf : ¬T ∣ 4*m+2 := by
    intro d
    have one : (2 : ZMod z)^(4*m+2)=1 := orderOf_dvd_iff_pow_eq_one.mp d
    have zero : (2 : ZMod z)=0 := by linear_combination neg-one
    have divides : z ∣ 2 := (ZMod.natCast_eq_zero_iff 2 z).mp zero
    exact (Nat.not_le_of_gt hz2) (Nat.le_of_dvd (by decide) divides)
  have full : T ∣ 4*(2*m+1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 4*(2*m+1)=(4*m+2)*2 by omega,pow_mul,neg]
    norm_num
  obtain ⟨d,hd⟩ := full
  have odd : Odd d := by
    by_contra hn
    obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp hn
    apply noHalf
    refine ⟨k,?_⟩
    rw [hk] at hd
    nlinarith only [hd]
  have cop : Nat.Coprime 4 d := ((Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat).pow_left 2)
  have d4 : 4 ∣ T := cop.dvd_of_dvd_mul_right (by rw [←hd]; exact dvd_mul_right _ _)
  obtain ⟨u,hu⟩ := d4
  rw [hu] at hd
  have oddProd : Odd (u*d) := by
    have y : u*d=2*m+1 := by nlinarith only [hd]
    exact y ▸ (show Odd (2*m+1) from ⟨m,rfl⟩)
  obtain ⟨h,hh⟩ := Nat.Odd.of_mul_left oddProd
  change T%8=4
  omega

theorem chain_square_order_iff {z p : ℕ} (hz : z.Prime) (hz2 : 2<z) (hp : 1≤p)
    (hs : z∣p^2+1) :
    (∃ m < orderOf (2 : ZMod z), z∣2^m*(p-1)+1) ↔ orderOf (2 : ZMod z)%8=4 := by
  constructor
  · rintro ⟨m,_,collision⟩
    exact chain_square_order_necessary hz hz2 hp hs collision
  · intro h
    let T := orderOf (2 : ZMod z)
    change T%8=4 at h
    have odd : Odd (T/4) := ⟨T/8,by omega⟩
    have eqOrder : orderOf (2 : ZMod z)=4*(T/4) := by change T=4*(T/4); omega
    obtain ⟨m,small,collision⟩ := chain_square_order_bridge hz hz2 hp hs odd eqOrder
    exact ⟨m,eqOrder ▸ small,collision⟩

/-- A divisor of the square shift having the indicated binary order cuts off a
prime chain before the order's last two indices if the divisor is off-chain. -/
theorem chain_square_cutoff {z p i : ℕ} (hz : z.Prime) (hz2 : 2<z) (hp : 1≤p)
    (hs : z∣p^2+1) (phase : orderOf (2 : ZMod z)%8=4)
    (primes : ∀ j ≤ i, (2^(j+1)*(p-1)+1).Prime)
    (outside : ∀ j ≤ i, z≠2^(j+1)*(p-1)+1) : i+2 < orderOf (2 : ZMod z) := by
  obtain ⟨m,small,collision⟩ := (chain_square_order_iff hz hz2 hp hs).mpr phase
  have rootFree : ¬z∣p := by
    intro d
    exact hz.not_dvd_one (by simpa using Nat.dvd_sub hs (d.trans (dvd_pow_self p (by decide : 2≠0))))
  cases m with
  | zero => exact (rootFree (by simpa [Nat.sub_add_cancel hp] using collision)).elim
  | succ j =>
    by_contra! bad
    have ji : j ≤ i := by omega
    rcases (Nat.dvd_prime (primes j ji)).mp collision with h|h
    · exact hz.ne_one h
    · exact outside j ji h

/-- Consequently no earlier square-shift divisor of quarter-odd binary order can
survive a chain whose prime terms have no return to the square shift. -/
theorem square_factor_order_gap {r p k : ℕ} (hr : r.Prime) (hr2 : 2<r) (hp : 1≤p)
    (square : r∣p^2+1) (phase : orderOf (2 : ZMod r)%8=4)
    (noReturn : ∀ j ≤ k, ¬(2^(j+1)*(p-1)+1)∣p^2+1)
    (run : ∀ j ≤ k, (2^(j+1)*(p-1)+1).Prime) : k+2 < orderOf (2 : ZMod r) := by
  exact chain_square_cutoff hr hr2 hp square phase run fun j hj eq => noReturn j hj (eq ▸ square)

/-- In two root residue classes the half-square shift has a prime that is
five modulo eight and occurs with odd multiplicity. -/
theorem chain_square_witness {p : ℕ} (res : p%8=3 ∨ p%8=5) :
    ∃ r ∈ ((p^2+1)/2).primeFactors, r%8=5 ∧ Odd (((p^2+1)/2).factorization r) := by
  let H := (p^2+1)/2
  change ∃ r ∈ H.primeFactors, r%8=5 ∧ Odd (H.factorization r)
  have table : ∀ t : Fin 16, t.val%8=3 ∨ t.val%8=5 → (t.val^2+1)%16=10 := by decide
  have pred : (p^2+1)%16=10 := by
    have small := table ⟨p%16,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
    exact Eq.trans ((((Nat.mod_modEq p 16).symm).pow 2).add_right 1) small
  have h5 : H%8=5 := by dsimp [H]; omega
  have hn : H≠0 := by omega
  have fac : H∣p^2+1 := ⟨2,by dsimp [H]; omega⟩
  by_contra no
  have every (r : ℕ) (rr : r∈H.primeFactors) : r^(H.factorization r) ≡ 1 [MOD 8] := by
    have rp := Nat.prime_of_mem_primeFactors rr
    let : Fact r.Prime := ⟨rp⟩
    have rd := Nat.dvd_of_mem_primeFactors rr
    have r2 : r≠2 := by intro eq; rw [eq] at rd; omega
    have odd := rp.mod_two_eq_one_iff_ne_two.mpr r2
    have val := (ZMod.natCast_eq_zero_iff (p^2+1) r).mpr (rd.trans fac)
    push_cast at val
    have four := ZMod.mod_four_ne_three_of_sq_eq_neg_one (show (p:ZMod r)^2= -1 by linear_combination val)
    by_cases regular : r%8=1
    · have a : r ≡ 1 [MOD 8] := regular
      simpa using a.pow (H.factorization r)
    · have five : r%8=5 := by omega
      obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp (fun o => no ⟨r,rr,five,o⟩)
      have a : r ≡ 5 [MOD 8] := five
      have sq : r^2 ≡ 1 [MOD 8] := (a.pow 2).trans (by decide)
      rw [show H.factorization r=2*k by omega,pow_mul]
      simpa using sq.pow k
  have all := Nat.ModEq.prod_one every
  rw [←Nat.prod_primeFactors_pow_factorization hn] at all
  change H%8=1 at all
  omega

/-- For roots congruent to three or five modulo eight, the exterior set itself
contains a prime of the square shift whose binary order exceeds the chain index
by more than two. Its multiplicity in the half-square shift is odd. -/
theorem chain_exterior_witness {p k : ℕ} {F : Finset ℕ} {e : ℕ → ℕ}
    (pp : p.Prime) (p2 : p≠2) (valid : ∀ r∈F, r.Prime)
    (outside : p^2+1 ∣ ∏ r∈F,r^(e r))
    (gap : ∀ r : ℕ, r.Prime → 2<r → r∣p^2+1 → orderOf (2:ZMod r)%8=4 →
      k+2<orderOf (2:ZMod r)) (res : p%8=3 ∨ p%8=5) :
    ∃ r∈F, r%8=5 ∧ Odd (((p^2+1)/2).factorization r) ∧ k+2<orderOf (2:ZMod r) := by
  obtain ⟨r,rf,r5,odd⟩ := chain_square_witness res
  have rp := Nat.prime_of_mem_primeFactors rf
  have even : 2∣p^2+1 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mpr
      (by rw [chain_prime_square_two pp p2])
  have rd : r∣p^2+1 :=
    (Nat.dvd_of_mem_primeFactors rf).trans (Nat.div_dvd_of_dvd even)
  obtain ⟨v,vF,drv⟩ := (rp.prime.dvd_finsetProd_iff _).mp (rd.trans outside)
  have ident := (Nat.prime_dvd_prime_iff_eq rp (valid v vF)).mp (rp.dvd_of_dvd_pow drv)
  exact ⟨r,ident ▸ vF,r5,odd,gap r rp (by omega) rd (chain_order_mod_eight rp r5)⟩

private theorem chain_half_period_valuation {a e : ℕ} (div : a ∣ 2*e) (miss : ¬a∣e) :
    a.factorization 2 = e.factorization 2+1 := by
  obtain ⟨v,hv⟩ := div
  have en : e≠0 := fun h => miss (h ▸ dvd_zero _)
  have an : a≠0 := by intro h; rw [h,zero_mul] at hv; omega
  have vn : v≠0 := by intro h; rw [h,mul_zero] at hv; omega
  have ov : ¬2∣v := by
    rintro ⟨d,hd⟩
    apply miss
    refine ⟨d,?_⟩
    rw [hd] at hv
    nlinarith only [hv]
  have eq := congrArg (fun x : ℕ => x.factorization 2) hv
  rw [Nat.factorization_mul (by decide : 2≠0) en, Nat.factorization_mul an vn,
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd ov,
    Nat.prime_two.factorization] at eq
  simpa [add_comm] using eq.symm

private theorem chain_donor_order {q r e : ℕ} (hq : q.Prime) (hq2 : 2<q) (hit : q∣1+r^e) :
    orderOf (r : ZMod q) ∣ q-1 ∧ (orderOf (r : ZMod q)).factorization 2=e.factorization 2+1 := by
  let : Fact q.Prime := ⟨hq⟩
  have en : e≠0 := by
    intro zero
    have d : q ∣ 2 := by simpa [zero] using hit
    exact (not_le_of_gt hq2) (Nat.le_of_dvd (by decide) d)
  have sum : 1+(r : ZMod q)^e=0 := by
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_zero_iff _ _).mpr hit
  have minus : (r : ZMod q)^e=-1 := by linear_combination sum
  have nz : (r : ZMod q)≠0 := by intro z; simp [z,zero_pow en] at minus
  have miss : ¬orderOf (r : ZMod q) ∣ e := by
    intro d
    have one := orderOf_dvd_iff_pow_eq_one.mp d
    have zero : (2 : ZMod q)=0 := by linear_combination minus-one
    exact (not_le_of_gt hq2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp zero))
  have div : orderOf (r : ZMod q) ∣ 2*e := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm,pow_mul,minus]; norm_num
  exact ⟨ZMod.orderOf_dvd_card_sub_one nz,chain_half_period_valuation div miss⟩

/-- The terminal donor has order dividing the root's group order whenever its
source exponent has no greater two-adic valuation than the root donor's. -/
theorem chain_terminal_descent {p C r s e f k : ℕ} (hp : p.Prime) (p2 : 2<p)
    (hC : C.Prime) (C2 : 2<C) (shift : C-1=2^(k+1)*(p-1))
    (hitp : p∣1+r^e) (hitC : C∣1+s^f) (dominates : f.factorization 2≤e.factorization 2) :
    (s : ZMod C)^(p-1)=1 := by
  obtain ⟨dp,vp⟩ := chain_donor_order hp p2 hitp
  obtain ⟨dc,vc⟩ := chain_donor_order hC C2 hitC
  have np : p-1≠0 := by omega
  have nc : C-1≠0 := by omega
  have op : orderOf (r : ZMod p)≠0 := by intro eq; rw [eq,zero_dvd_iff] at dp; exact np dp
  have oc : orderOf (s : ZMod C)≠0 := by intro eq; rw [eq,zero_dvd_iff] at dc; exact nc dc
  apply orderOf_dvd_iff_pow_eq_one.mp
  apply (Nat.factorization_le_iff_dvd oc np).mp
  intro l
  by_cases two : l=2
  · subst l
    have lower := (Nat.factorization_le_iff_dvd op np).mpr dp 2
    omega
  · have lower := (Nat.factorization_le_iff_dvd oc nc).mpr dc l
    simpa [shift,Nat.factorization_mul (show 2^(k+1)≠0 by positivity) np,
      Nat.prime_two.factorization_pow,Finsupp.single_apply,two,Ne.symm two] using lower

theorem chain_shared_descent {p C r e k : ℕ} (hp : p.Prime) (p2 : 2<p)
    (hC : C.Prime) (C2 : 2<C) (shift : C-1=2^(k+1)*(p-1))
    (hitp : p∣1+r^e) (hitC : C∣1+r^e) : (r : ZMod C)^(p-1)=1 :=
  chain_terminal_descent hp p2 hC C2 shift hitp hitC le_rfl

/-- Conversely, the reduced exterior coordinates reconstruct the full scalar
unitary balance after restoring the root square and the simple chain. -/
theorem chain_scalar_glue {M U p k : ℕ} (c : ℕ→ℕ)
    (shape : ∀ j, c j=2^(j+1)*(p-1)+1) (plo : 2≤p)
    (den : M/(M.gcd U)=2^k*(p^2+1)) (num : U/(M.gcd U)=p*c k) :
    2*(M*p^2*(∏ j∈range (k+1),c j)) =
    U*((1+p^2)*(∏ j∈range (k+1),(1+c j))) := by
  have dm := Nat.div_mul_cancel (Nat.gcd_dvd_left M U)
  have du := Nat.div_mul_cancel (Nat.gcd_dvd_right M U)
  rw [den] at dm
  rw [num] at du
  have outward : p*c k*M=2^k*(p^2+1)*U := by
    calc
      _ = p*c k*(2^k*(p^2+1)*(M.gcd U)) := by rw [dm]
      _ = 2^k*(p^2+1)*(p*c k*(M.gcd U)) := by ring
      _ = _ := by rw [du]
  let X := ∏ j∈range (k+1),c j
  let Y := ∏ j∈range (k+1),(1+c j)
  have telescope : Y*c k=2^(k+1)*p*X := chain_telescope c shape plo k
  apply Nat.eq_of_mul_eq_mul_right (show 0<c k by rw [shape]; omega)
  change 2*(M*p^2*X)*c k=U*((1+p^2)*Y)*c k
  calc
    _ = 2*p*X*(p*c k*M) := by ring
    _ = ((1+p^2)*U)*(2^(k+1)*p*X) := by rw [outward, pow_succ]; ring
    _ = _ := by rw [←telescope]; ring

/-- Positive distinct prime powers with a balanced shifted product give a
unitary perfect number. -/
theorem chain_perfect_rows (A : Finset ℕ) (e : ℕ→ℕ)
    (valid : ∀ r∈A,r.Prime ∧ 0<e r)
    (bal : (∏ r∈A,(1+r^(e r)))=2*(∏ r∈A,r^(e r))) :
    Erdos1052.IsUnitaryPerfect (∏ r∈A,r^(e r)) := by
  let n := ∏ r∈A,r^(e r)
  have nz (r : ℕ) (hr : r∈A) : 0<r^(e r) := pow_pos (valid r hr).1.pos _
  have npos : 0<n := prod_pos nz
  have fac (r : ℕ) (hr : r∈A) : n.factorization r=e r := by
    dsimp only [n]
    rw [Nat.factorization_prod_apply (fun s hs => (nz s hs).ne'),sum_eq_single_of_mem r hr]
    · exact Nat.factorization_pow_self (valid r hr).1
    · intro s hs ne
      rw [(valid s hs).1.factorization_pow]
      simp [ne]
  have support : n.primeFactors=A := by
    ext r
    constructor
    · intro hr
      obtain ⟨rp,d,_⟩ := Nat.mem_primeFactors.mp hr
      obtain ⟨s,hs,h⟩ := (rp.prime.dvd_finsetProd_iff _).mp d
      have eq := (Nat.prime_dvd_prime_iff_eq rp (valid s hs).1).mp (rp.dvd_of_dvd_pow h)
      exact eq ▸ hs
    · intro hr
      exact (valid r hr).1.mem_primeFactors ((dvd_pow_self r (valid r hr).2.ne').trans
        (dvd_prod_of_mem (fun s => s^(e s)) hr)) npos.ne'
  have u := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod npos.ne'
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_sum_proper_add npos.ne', support] at u
  have eq : (∏ r∈A,(1+r^n.factorization r))=2*n :=
    (prod_congr rfl (fun r hr => by rw [fac r hr])).trans bal
  rw [eq] at u
  change Erdos1052.IsUnitaryPerfect n
  exact ⟨by omega,npos⟩

/-- Restoring the square and the disjoint prime prefix to the exterior data
constructs an actual unitary perfect number. -/
theorem chain_restore_perfect {p k : ℕ} (F : Finset ℕ) (e c : ℕ→ℕ)
    (shape : ∀ j, c j=2^(j+1)*(p-1)+1) (pp : p.Prime) (po : p∉F)
    (valid : ∀ r∈F,r.Prime ∧ 0<e r)
    (primes : ∀ j ≤ k, (c j).Prime ∧ c j∉F)
    (den : let M:=∏ r∈F,r^(e r); let U:=∏ r∈F,(1+r^(e r)); M/(M.gcd U)=2^k*(p^2+1))
    (num : let M:=∏ r∈F,r^(e r); let U:=∏ r∈F,(1+r^(e r)); U/(M.gcd U)=p*c k) :
    Erdos1052.IsUnitaryPerfect ((∏ r∈F,r^(e r))*p^2*(∏ j∈range (k+1),c j)) := by
  let J := (range (k+1)).image c
  let A := insert p (J∪F)
  let E := fun r => if r=p then 2 else if r∈F then e r else 1
  have bigger (j : ℕ) : p<c j := shape j ▸ chain_larger pp.two_le j
  have inc : StrictMono c := strictMono_nat_of_lt_succ fun j => by
    have rootPos := pp.one_lt
    have pos : 0<2^(j+1)*(p-1) := Nat.mul_pos (by positivity) (by omega)
    simp only [shape, pow_succ 2 (j+1)]
    nlinarith
  have jinfo (r : ℕ) (hr : r∈J) : r.Prime ∧ r∉F ∧ r≠p := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
    obtain ⟨rp,ro⟩ := primes j (by simpa using hj)
    exact ⟨rp,ro,(bigger j).ne'⟩
  have pf : p∉J∪F := by
    intro h
    exact (mem_union.mp h).elim (fun hp => (jinfo p hp).2.2 rfl) po
  have dis : Disjoint J F := disjoint_left.mpr fun r hr => (jinfo r hr).2.1
  have vp : E p=2 := by simp [E]
  have vf (r : ℕ) (rf : r∈F) : E r=e r := by
    have ne : r≠p := fun eq => po (eq ▸ rf)
    simp [E,ne,rf]
  have vj (r : ℕ) (rj : r∈J) : E r=1 := by
    simp [E,(jinfo r rj).2.1,(jinfo r rj).2.2]
  have all (r : ℕ) (rr : r∈A) : r.Prime ∧ 0<E r := by
    rcases mem_insert.mp rr with rfl|other
    · exact ⟨pp,by rw [vp]; decide⟩
    rcases mem_union.mp other with jr|fr
    · exact ⟨(jinfo r jr).1,by rw [vj r jr]; decide⟩
    · exact ⟨(valid r fr).1,by rw [vf r fr]; exact (valid r fr).2⟩
  have split (f : ℕ→ℕ→ℕ) : (∏ r∈A,f r (E r)) =
      f p 2*((∏ j∈range (k+1),f (c j) 1)*(∏ r∈F,f r (e r))) := by
    have jprod : (∏ r∈J,f r (E r))=∏ j∈range (k+1),f (c j) 1 := by
      calc _ = ∏ r∈J,f r 1 := prod_congr rfl (fun r hr => by rw [vj r hr])
           _ = _ := prod_image inc.injective.injOn
    dsimp only [A]
    rw [prod_insert pf,prod_union dis,vp,jprod]
    congr 2
    apply prod_congr rfl
    exact fun r hr => by rw [vf r hr]
  have m := split (fun r a => r^a)
  have u := split (fun r a => 1+r^a)
  simp only [pow_one] at m u
  have build : (∏ r∈A,r^(E r))=(∏ r∈F,r^(e r))*p^2*(∏ j∈range (k+1),c j) := m.trans (by ring)
  rw [←build]
  apply chain_perfect_rows A E all
  rw [u,build]
  have g := chain_scalar_glue c shape pp.two_le den num
  exact (by simpa only [mul_assoc,mul_comm,mul_left_comm] using g.symm)

/-- Both reduced-numerator primes come from a single exterior row. -/
def H1 : Prop :=
  ∀ K z : ℕ, ∃ B : ℕ, ∀ (F : Finset ℕ) (e : ℕ → ℕ),
    let M := ∏ r∈F, r^(e r)
    let w := fun r : ℕ => 1+r^(e r)
    let U := ∏ r∈F, w r
    let g := M.gcd U
    let d := M/g
    let u := U/g
    let p := u.minFac
    let C := u/p
    let k := d.factorization 2-1
    let q := fun j : ℕ => 2^(j+1)*(p-1)+1
    let T := F.filter (fun r => r≠2 ∧ 2≤e r)
    let S := insert p T
    (∀ r∈F, r.Prime ∧ 0<e r) → p.Prime → 31≤p → p%15=1 → p∉F →
    z∈T → T.card<K →
    ¬ ((∀ r∈S, 128≤r ∧ S.card+3≤r) ∧
      ∏ r∈S, (((r:ℚ)+1)/((r:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) →
    d=2^k*(p^2+1) → u=p*C → C=q k →
    (∀ j≤k, (q j).Prime ∧ q j∉F ∧ ¬q j∣p^2+1) →
    ((1:ZMod z)-(p:ZMod z))^(orderOf (2:ZMod z))≠1 →
    (∀ r : ℕ, r.Prime → 2<r → r∣p^2+1 → orderOf (2:ZMod r)%8=4 → k+2<orderOf (2:ZMod r)) →
    (p%8=3 ∨ p%8=5 → ∃ r∈F, r%8=5 ∧ Odd (((p^2+1)/2).factorization r) ∧
      k+2<orderOf (2:ZMod r)) →
    (∀ r∈F, r≠2 → e r=1 → C∣w r → 4*C≤w r) →
    ∀ a∈F, p*C∣w a → ¬p^2∣w a → ¬C^2∣w a →
      (∀ r∈F, p∣w r ∨ C∣w r → r=a) →
      (a≠2 → 2*(p*C)∣w a) → a^(p-1) ≡ 1 [MOD C] → k≤B

/-- Different exterior rows supply the two reduced-numerator primes. -/
def H2 : Prop :=
  ∀ K z : ℕ, ∃ B : ℕ, ∀ (F : Finset ℕ) (e : ℕ → ℕ),
    let M := ∏ r∈F, r^(e r)
    let w := fun r : ℕ => 1+r^(e r)
    let U := ∏ r∈F, w r
    let g := M.gcd U
    let d := M/g
    let u := U/g
    let p := u.minFac
    let C := u/p
    let k := d.factorization 2-1
    let q := fun j : ℕ => 2^(j+1)*(p-1)+1
    let T := F.filter (fun r => r≠2 ∧ 2≤e r)
    let S := insert p T
    (∀ r∈F, r.Prime ∧ 0<e r) → p.Prime → 31≤p → p%15=1 → p∉F →
    z∈T → T.card<K →
    ¬ ((∀ r∈S, 128≤r ∧ S.card+3≤r) ∧
      ∏ r∈S, (((r:ℚ)+1)/((r:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) →
    d=2^k*(p^2+1) → u=p*C → C=q k →
    (∀ j≤k, (q j).Prime ∧ q j∉F ∧ ¬q j∣p^2+1) →
    ((1:ZMod z)-(p:ZMod z))^(orderOf (2:ZMod z))≠1 →
    (∀ r : ℕ, r.Prime → 2<r → r∣p^2+1 → orderOf (2:ZMod r)%8=4 → k+2<orderOf (2:ZMod r)) →
    (p%8=3 ∨ p%8=5 → ∃ r∈F, r%8=5 ∧ Odd (((p^2+1)/2).factorization r) ∧
      k+2<orderOf (2:ZMod r)) →
    (∀ r∈F, r≠2 → e r=1 → C∣w r → 4*C≤w r) →
    ∀ a∈F, ∀ b∈F, a≠b → p∣w a → C∣w b →
      ¬p^2∣w a → ¬C^2∣w b → ¬C∣w a → ¬p∣w b →
      (∀ r∈F, p∣w r → r=a) → (∀ r∈F, C∣w r → r=b) →
      ((e b).factorization 2≤(e a).factorization 2 → b^(p-1) ≡ 1 [MOD C]) → k≤B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  classical
  intro h₁ h₂ K z
  obtain ⟨B₁,bound₁⟩ := h₁ K z
  obtain ⟨B₂,bound₂⟩ := h₂ K z
  refine ⟨max z (max B₁ B₂),?_⟩
  intro n hn _ S hS bad size zS p pS pz pexp pl mod15 i _ startRun
  let q := fun j : ℕ => 2^(j+1)*(p-1)+1
  have sh (j : ℕ) : q j=2^(j+1)*(p-1)+1 := rfl
  obtain ⟨pp,p2,_⟩ := (hS p).mp pS
  obtain ⟨k,ik,run,stop⟩ := chain_maximal S q sh pp.two_le startRun
  let F := n.primeFactors \ insert p ((range (k+1)).image q)
  let e := n.factorization
  let w := fun r : ℕ => 1+r^(e r)
  let M := ∏ r∈F,r^(e r)
  let U := ∏ r∈F,w r
  let g := M.gcd U
  let C := q k
  let T := F.filter (fun r => r≠2 ∧ 2≤e r)
  have lay := chain_layout q sh hn.2.ne' pS hS run
  change (∀ r∈F,r.Prime ∧ 0<e r) ∧ p∉F ∧
    (∀ j≤k,(q j).Prime ∧ q j∉F ∧ e (q j)=1) ∧ T=S.erase p at lay
  obtain ⟨valid,pout,known,teq⟩ := lay
  have noRet : ∀ j≤k, ¬q j∣p^2+1 :=
    chain_no_square_return pp pl mod15 (fun j hj => (known j hj).1)
  have zT : z∈T := teq ▸ mem_erase.mpr ⟨pz.symm,zS⟩
  have zF : z∈F := (mem_filter.mp zT).1
  have z2 : 2<z := by
    have zz := (valid z zF).1.two_le
    have zz2 := ((hS z).mp zS).2.1
    omega
  by_cases hit : ((1:ZMod z)-(p:ZMod z))^(orderOf (2:ZMod z))=1
  · have lim := (chain_fixed_orbit (valid z zF).1 z2 (by omega) (fun j hj =>
      ⟨(known j hj).1,fun equal => (known j hj).2.1 (by rwa [show q j=z from equal])⟩) hit).2
    exact (show i≤z by omega).trans (le_max_left ..)
  have allsq (r : ℕ) (rp : r.Prime) (r2 : 2<r) (rd : r∣p^2+1)
      (ord : orderOf (2:ZMod r)%8=4) : k+2<orderOf (2:ZMod r) :=
    square_factor_order_gap rp r2 (by omega) rd ord noRet (fun j hj => (known j hj).1)
  have tsmall : T.card<K := by
    rw [teq,card_erase_of_mem pS]
    have := card_pos.mpr (show S.Nonempty from ⟨p,pS⟩)
    omega
  have seq : insert p T=S := teq ▸ insert_erase pS
  have res := chain_residual q sh hn pp pp.two_le pexp
    (fun j hj => ⟨(run j hj).1,(known j hj).2.2⟩)
  change 0<M ∧ 0<U ∧ 2^k*(p^2+1)*U=p*C*M ∧ p.Coprime M ∧ C.Coprime M at res
  obtain ⟨mpos,_,eqn,pm,cm⟩ := res
  have cap : C.Prime := (known k le_rfl).1
  have pc : p<C := chain_larger pp.two_le k
  have coords := chain_coordinates mpos pp p2 cap pc (noRet k le_rfl) pm cm eqn
  change M/g=2^k*(p^2+1) ∧ U/g=p*C ∧ (U/g).minFac=p ∧ (U/g)/p=C ∧
    (M/g).factorization 2=k+1 ∧ U.factorization p=1 ∧ U.factorization C=1 at coords
  obtain ⟨den,num,root,term,len,onep,onec⟩ := coords
  have ix : (M/g).factorization 2-1=k := by omega
  have denM : M/g ∣ M := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left M U)
  have outside : p^2+1∣M := (dvd_mul_left (p^2+1) (2^k)).trans (den ▸ denM)
  have witness := chain_exterior_witness (F:=F) (e:=e) pp p2 (fun r hr => (valid r hr).1) outside allsq
  have trace (j : ℕ) (hj : j≤k) : (q j).Prime ∧ q j∉F ∧ ¬q j∣p^2+1 :=
    ⟨(known j hj).1,(known j hj).2.1,noRet j hj⟩
  have endgap (r : ℕ) (hr : r∈F) (r2 : r≠2) (ex : e r=1) (dvd : C∣w r) : 4*C≤w r := by
    have wr : w r=r+1 := by simp only [w,ex,pow_one,Nat.add_comm]
    rw [wr] at dvd ⊢
    exact (terminal_simple_gap S q sh stop (fun s hs => ((hS s).mp hs).2.2)
      (mem_sdiff.mp hr).1 r2 ex dvd).2
  have shift : C-1=2^(k+1)*(p-1) := by simp [C,q]
  have congr (r : ℕ) (hh : (r:ZMod C)^(p-1)=1) : r^(p-1) ≡ 1 [MOD C] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_pow,Nat.cast_one] using hh)
  have rbad : ¬((∀ r∈insert p T,128≤r ∧ (insert p T).card+3≤r) ∧
    ∏r∈insert p T, (((r:ℚ)+1)/((r:ℚ)-2-((insert p T).card:ℚ)))≤2101/2097) :=
    seq ▸ bad
  have rawRoot := root
  have rawTerm := term
  have rawIx := ix
  dsimp only [g,U,M,w] at rawRoot rawTerm rawIx
  have split := chain_two_donors (F:=F) (w:=w) (fun r _ => by dsimp [w]; positivity)
    pp cap pc.ne onep onec
  obtain ⟨a,ha,b,hb,wa,wb,(⟨ab,joint⟩ | ⟨ab,ca,pb⟩)⟩ := split
  · subst b
    have bound := bound₁ F e
    change (∀ r∈F,r.Prime ∧ 0<e r) → _ at bound
    dsimp only at bound
    simp only [rawRoot,rawTerm,rawIx] at bound
    have loc (r : ℕ) (hr : r∈F) (mark : p∣w r ∨ C∣w r) : r=a :=
      mark.elim (wa.2.2 r hr) (wb.2.2 r hr)
    have low (a2 : a≠2) : 2*(p*C)∣w a :=
      chain_shared_even (valid a ha).1 a2 pp p2 cap (by omega) joint
    have bk := bound valid pp pl mod15 pout zT tsmall rbad den num rfl trace hit allsq witness endgap
      a ha joint wa.2.1 wb.2.1 loc low
      (congr a (chain_shared_descent pp (by omega) cap (by omega) shift wa.1 wb.1))
    exact ik.trans (bk.trans ((le_max_left _ _).trans (le_max_right _ _)))
  · have bound := bound₂ F e
    change (∀ r∈F,r.Prime ∧ 0<e r) → _ at bound
    dsimp only at bound
    simp only [rawRoot,rawTerm,rawIx] at bound
    have bk := bound valid pp pl mod15 pout zT tsmall rbad den num rfl trace hit allsq witness endgap
      a ha b hb ab wa.1 wb.1 wa.2.1 wb.2.1 ca pb wa.2.2 wb.2.2
      (fun h => congr b (chain_terminal_descent pp (by omega) cap (by omega) shift wa.1 wb.1 h))
    exact ik.trans (bk.trans ((le_max_right _ _).trans (le_max_right _ _)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1
