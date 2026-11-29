import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1

/-!
Replace every odd prime q by the factors of q+1, recording q in D and
counting terminal twos in F. The construction terminates because each
prime factor of q+1 is at most (q+1)/2. Multiplying the replacement
identities gives the product formula in the first hypothesis.

The second hypothesis concerns only an integer equation. For fixed k
and j its two coefficients are fixed, and every prime in d occurs at
most once beyond its multiplicity in B. In the proof, j measures the
difference between the terminal exponent and the numerator exponent
after clearing the denominator. The expansion test bounds j uniformly.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1

def H1 : Prop :=
  ∃ F D : ℕ →* ℕ, F 2 = 2 ∧ D 2 = 1 ∧
    (∀ q : ℕ, q.Prime → 3 ≤ q →
      F q = F (1+q) ∧ D q = q * D (1+q)) ∧
    ∀ n : ℕ, 0 < n → Odd (D n) ∧ ∃ a : ℕ, F n = 2^a ∧
      n * (∏ q ∈ (D n).primeFactors, (1+q)^(D n).factorization q) = 2^a * D n

def H2 : Prop :=
  ∀ k j B : ℕ, {p : ℕ | p.Prime ∧ Odd p ∧ ∃ d : ℕ, Odd d ∧
    (∀ r ∈ d.primeFactors, d.factorization r ≤ 1 + B.factorization r) ∧
    2^(2^k+1 : ℕ) * (2^((2^k)*p) + 1) *
      (∏ q ∈ d.primeFactors, (1+q)^d.factorization q) =
      (2^(2^k : ℕ)+1) * (2^j * 2^((2^k)*p)) * d}.Finite

-- The dominance and valuation arguments adapt the sibling Fermat-index reduction R4.H1.R1.
lemma expansion_dominates (f : ℕ →* ℕ) (h2 : f 2 = 2)
    (hs : ∀ q : ℕ, q.Prime → 3 ≤ q → f q = f (1+q)) (n : ℕ) : n ≤ f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 2
    · interval_cases n <;> simp [h2]
    by_cases hp : n.Prime
    · obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega)
      have he : 1+n = 2*(t+1) := by omega
      rw [hs n hp (by omega), he, map_mul, h2]
      have := ih (t+1) (by omega)
      omega
    · obtain ⟨d,hd,hd2,hdn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
      have he := Nat.mul_div_cancel' hd
      have hq := Nat.div_lt_self (show 0 < n by omega) (show 1 < d by omega)
      calc n = d*(n/d) := he.symm
           _ ≤ f d * f (n/d) := Nat.mul_le_mul (ih _ hdn) (ih _ hq)
           _ = f n := by rw [← map_mul, he]

lemma mark_test (D : ℕ →* ℕ) (hnz : ∀ n, n ≠ 0 → D n ≠ 0) (r : ℕ) :
    ∃ g : ℕ →* ℕ, ∀ n, n ≠ 0 → g n = 2 ^ (D n).factorization r := by
  let g (n : ℕ) := if n = 0 then 0 else 2 ^ (D n).factorization r
  refine ⟨{ toFun := g, map_one' := by simp [g], map_mul' := ?_ }, ?_⟩
  · intro a b
    by_cases ha : a = 0
    · simp [g,ha]
    by_cases hb : b = 0
    · simp [g,hb]
    simp [g,ha,hb,mul_ne_zero ha hb,Nat.factorization_mul (hnz _ ha) (hnz _ hb),pow_add]
  · intro n hn
    exact if_neg hn

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1.H1 := by
  intro hconstruct hfinite c hc _ k
  obtain ⟨F,D,hF2,hD2,hstep,hprod⟩ := hconstruct
  have hnz (n : ℕ) (hn : n ≠ 0) : D n ≠ 0 := (hprod n (Nat.pos_of_ne_zero hn)).1.pos.ne'
  have hdom := expansion_dominates F hF2 (fun q hq h => (hstep q hq h).1)
  let t := 2^k+1
  let A := 2 * F c
  apply ((Set.finite_Iic (A+1+t)).biUnion (fun j _ => hfinite k j (D c))).subset
  intro p hp
  obtain ⟨hprime,hodd,hexp,hmark⟩ := hp
  let N := 2^k*p
  let b := 2^(2^k : ℕ)+1
  let x := (2^N+1)/b
  have hdvd : b ∣ 2^N+1 := by
    simpa only [b,N,pow_mul,one_pow] using hodd.nat_add_dvd_pow_add_pow (2^(2^k : ℕ)) 1
  have hxb : x*b = 2^N+1 := Nat.div_mul_cancel hdvd
  have hx : 0 < x := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact Nat.succ_ne_zero (2^N) (by simpa only [hz, zero_mul] using hxb.symm)
  obtain ⟨hd,a,ha,he⟩ := hprod x hx
  have hlow : x ≤ 2^a := ha ▸ hdom x
  have hu : 2^a ≤ A*x := by
    rw [← ha]
    exact hexp F hF2 hdom (fun q hq h => (hstep q hq h).1.le)
  have hb : b ≤ 2^t := by
    dsimp [b,t]
    rw [pow_succ]
    have := Nat.two_pow_pos (2^k)
    omega
  have hN : N ≤ a+t := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add]
    exact (show 2^N ≤ x*b by omega).trans (Nat.mul_le_mul hlow hb)
  have hxub : x ≤ 2^(N+1) := by
    have hbpos : 0 < b := by dsimp [b]; positivity
    have := Nat.le_mul_of_pos_right x hbpos
    rw [pow_succ]
    have := Nat.two_pow_pos N
    omega
  have hau : a ≤ A+(N+1) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add]
    exact hu.trans (Nat.mul_le_mul ((show A < 2^A from Nat.lt_two_pow_self).le) hxub)
  let j := a+t-N
  have hj : j ≤ A+1+t := by dsimp [j]; omega
  have hjN : j+N = a+t := by dsimp [j]; omega
  refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hprime,hodd,D x,hd,?_,?_⟩⟩
  · intro r hr
    obtain ⟨g,hg⟩ := mark_test D hnz r
    have hg2 : g 2 = 1 := by simp [hg,hD2]
    have hgs (q : ℕ) (hq : q.Prime) (h : 3 ≤ q) :
        g q ≤ (if q = r then 2 else 1) * g (1+q) := by
      rw [hg _ hq.ne_zero,hg _ (by omega),(hstep q hq h).2,
        Nat.factorization_mul hq.ne_zero (hnz _ (by omega)),Finsupp.add_apply,pow_add]
      by_cases e : q = r
      · subst r; simp [hq.factorization_self]
      · simp [hq.factorization,e]
    have hbound : g x ≤ 2*g c := hmark r g hg2 (fun n h => by rw [hg _ h.ne']; positivity) hgs
    rw [hg _ hx.ne', hg _ hc.pos.ne', ← pow_succ'] at hbound
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by simpa [Nat.add_comm] using hbound)
  · change 2^t * (2^N+1) * _ = b * (2^j * 2^N) * D x
    have hshift : (2:ℕ)^j * 2^N = 2^a * 2^t := by
      rw [← pow_add, hjN, pow_add 2 a t]
    rw [← hxb, hshift]
    calc
      _ = b * 2^t * (x * (∏ q ∈ (D x).primeFactors, (1+q)^(D x).factorization q)) := by ac_rfl
      _ = _ := by rw [he]; ac_rfl

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1
