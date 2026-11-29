import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H1_R1

/-!
The nine prime factors forced by the binary exponent are distinct from further
repeated primes forced by the exponent of 10753. At its four possible dyadic
levels the repeated support has size at least eleven, eleven, twelve, or ten.
At each level explicit members of that support restrict the remaining problem.
The seed support, subset weight estimates, and small supplier argument are
from the parent reduction. Lucas certificates verify the prime candidates.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H1_R1_H2_R1

namespace Seed10753

theorem prime943629890113 : Nat.Prime 943629890113 := by
  refine lucas_primality 943629890113 (5:ZMod 943629890113) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 943629890113-1=2^6*3^2*7^1*13^1*29^1*347^1*1789^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h|h|h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 13)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 29)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 347)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 1789)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide

theorem prime1194059 : Nat.Prime 1194059 := by
  refine lucas_primality 1194059 (2:ZMod 1194059) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 1194059-1=2^1*31^1*19259^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 31)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 19259)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide

theorem prime159846290213 : Nat.Prime 159846290213 := by
  refine lucas_primality 159846290213 (2:ZMod 159846290213) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 159846290213-1=2^2*7^2*683^1*1194059^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 683)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime1194059).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide

theorem prime94712103416681612737 : Nat.Prime 94712103416681612737 := by
  refine lucas_primality 94712103416681612737 (13:ZMod 94712103416681612737) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 94712103416681612737-1=2^6*3^1*7^1*440863^1*159846290213^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 440863)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime159846290213).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide

theorem prime2582089 : Nat.Prime 2582089 := by
  refine lucas_primality 2582089 (7:ZMod 2582089) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 2582089-1=2^3*3^1*271^1*397^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 271)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 397)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide

theorem prime1105186439155899288481 : Nat.Prime 1105186439155899288481 := by
  refine lucas_primality 1105186439155899288481 (11:ZMod 1105186439155899288481) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 1105186439155899288481-1=2^5*3^1*5^1*37^1*443^1*2309^1*23561^1*2582089^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h|h|h|h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 37)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 443)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2309)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 23561)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime2582089).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide

theorem prime848783185271730653553409 : Nat.Prime 848783185271730653553409 := by
  refine lucas_primality 848783185271730653553409 (7:ZMod 848783185271730653553409) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 848783185271730653553409-1=2^8*3^1*1105186439155899288481^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime1105186439155899288481).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide

theorem prime4689743 : Nat.Prime 4689743 := by
  refine lucas_primality 4689743 (5:ZMod 4689743) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 4689743-1=2^1*31^1*75641^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 31)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 75641)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide

theorem prime1014089 : Nat.Prime 1014089 := by
  refine lucas_primality 1014089 (3:ZMod 1014089) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 1014089-1=2^3*126761^1 by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 126761)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide

theorem prime2028179 : Nat.Prime 2028179 := by
  refine lucas_primality 2028179 (2:ZMod 2028179) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 2028179-1=2^1*1014089^1 by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime1014089).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide

theorem prime688751432141593 : Nat.Prime 688751432141593 := by
  refine lucas_primality 688751432141593 (5:ZMod 688751432141593) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 688751432141593-1=2^3*3^1*17^1*832331^1*2028179^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 17)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 832331)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime2028179).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide

theorem prime40985831768074188385549 : Nat.Prime 40985831768074188385549 := by
  refine lucas_primality 40985831768074188385549 (2:ZMod 40985831768074188385549) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 40985831768074188385549-1=2^2*3^1*2203^1*2251^1*688751432141593^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2203)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2251)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime688751432141593).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide

theorem prime18821211271316252158058407414740520758529 : Nat.Prime 18821211271316252158058407414740520758529 := by
  refine lucas_primality 18821211271316252158058407414740520758529 (7:ZMod 18821211271316252158058407414740520758529) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 18821211271316252158058407414740520758529-1=2^8*3^2*43^1*988357^1*4689743^1*40985831768074188385549^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h|h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 43)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 988357)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime4689743).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime40985831768074188385549).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide

private theorem simple_factorization {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ n) (hnot : q ∉ S) :
    n.factorization q = 1 := by
  have hp := hq.factorization_pos_of_dvd hn hd
  have hlt : ¬ 2 ≤ n.factorization q :=
    fun h => hnot ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn).mpr h⟩)
  omega

private theorem no_repeated_small_supplier {n b q c : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmin : ∀ p ∈ S, 128 ≤ p) (hb : b.Prime) (hb2 : b ≠ 2) (hbd : b ∣ n) (hbmin : b < 128)
    (hq : q.Prime) (hqd : q ∣ n) (hqb : q ≠ b)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcmin : c < 128)
    (hsrc : c ∣ b + 1) (hdup : c ∣ q ^ n.factorization q + 1) : False := by
  let f := fun x : ℕ => 1 + x ^ n.factorization x
  have hbout : b ∉ S := fun hh => (not_le_of_gt hbmin) (hmin _ hh)
  have he := simple_factorization hn.2.ne' hS hb hb2 hbd hbout
  have hbmem := Nat.mem_primeFactors.mpr ⟨hb, hbd, hn.2.ne'⟩
  have hqmem := Finset.mem_erase.mpr ⟨hqb, Nat.mem_primeFactors.mpr ⟨hq, hqd, hn.2.ne'⟩⟩
  have hfirst : c ∣ f b := by simpa [f, he, add_comm] using hsrc
  have hsecond : c ∣ ∏ x ∈ n.primeFactors.erase b, f x :=
    (by simpa only [f, add_comm] using hdup : c ∣ f q).trans (Finset.dvd_prod_of_mem f hqmem)
  have hsq : c ^ 2 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, ← Finset.mul_prod_erase n.primeFactors f hbmem]
    simpa [pow_two] using mul_dvd_mul hfirst hsecond
  have hcop : (c ^ 2).Coprime 2 :=
    (hc.coprime_iff_not_dvd.mpr
      (fun h => hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h))).pow_left 2
  have hcn : c ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hsq
  exact (not_le_of_gt hcmin) (hmin _ ((hS c).mpr ⟨hc, hc2, hcn⟩))


theorem componentDvd {n q d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hc : d.Coprime 2) (hd : d∣1+q^n.factorization q) : d∣n := by
  apply hc.dvd_of_dvd_mul_left
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
  exact hd.trans (Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) hq)



theorem child {n p r d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (pn : p ∣ n) (rc : r.Coprime 2) (rd : r ∣ p^d+1)
    (hm : ∃ k, n.factorization p = d*(2*k+1)) : r ∣ n := by
  obtain ⟨k,hk⟩ := hm
  apply componentDvd hn (Nat.mem_primeFactors.mpr ⟨hp,pn,hn.2.ne'⟩) rc
  apply rd.trans
  have ext := (show Odd (2*k+1) from ⟨k,rfl⟩).nat_add_dvd_pow_add_pow (p^d) 1
  simpa only [one_pow,←pow_mul,←hk,Nat.add_comm 1 (p^n.factorization p)] using ext

theorem odd_dvd {p r e : ℕ} (dr : r ∣ p+1) (od : Odd e) : r ∣ p^e+1 := by
  apply dr.trans
  simpa only [one_pow] using od.nat_add_dvd_pow_add_pow p 1

theorem even_from_gap {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (gap : ¬r∣n) (rc : r.Coprime 2) (dr : r∣p+1) :
    Even (n.factorization p) := by
  by_contra ev
  have odd := Nat.not_even_iff_odd.mp ev
  apply gap
  apply componentDvd hn (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩) rc
  simpa only [Nat.add_comm 1] using odd_dvd dr odd

theorem even_from_five {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) (hm : ∀ p∈S, 128 ≤ p)
    (h19 : 19 ∣ n) (hp : p.Prime) (hd : p∣n) (ne : p≠19) (dr : 5∣p+1) :
    Even (n.factorization p) := by
  by_contra ev
  exact no_repeated_small_supplier hn hs hm (by norm_num : Nat.Prime 19) (by decide) h19
    (by decide) hp hd ne (by norm_num : Nat.Prime 5) (by decide) (by decide)
    (by decide) (odd_dvd dr (Nat.not_even_iff_odd.mp ev))

theorem t3 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hd : 10753∣n)
    (he : n.factorization 10753 % 16 = 8) (h211 : ¬211∣n) (h10861 : ¬10861∣n) :
    (943629890113 ∣ n ∧ Even (n.factorization 943629890113)) ∧ (94712103416681612737 ∣ n ∧ Even (n.factorization 94712103416681612737)) := by
  have split : ∃ k, n.factorization 10753 = 8*(2*k+1) := ⟨n.factorization 10753 / 16,by omega⟩
  have hv0 : 943629890113∣n := child hn (by norm_num : Nat.Prime 10753) hd (by decide) (by decide) split
  have hv1 : 94712103416681612737∣n := child hn (by norm_num : Nat.Prime 10753) hd (by decide) (by decide) split
  constructor
  · exact ⟨hv0,even_from_gap hn prime943629890113 hv0 h211 (by decide) (by decide)⟩
  · exact ⟨hv1,even_from_gap hn prime94712103416681612737 hv1 h10861 (by decide) (by decide)⟩

theorem t4 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hd : 10753∣n)
    (he : n.factorization 10753 % 32 = 16) (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) (hm : ∀ p∈S, 128≤p) (h19 : 19∣n) :
    (848783185271730653553409 ∣ n ∧ Even (n.factorization 848783185271730653553409)) ∧ (18821211271316252158058407414740520758529 ∣ n ∧ Even (n.factorization 18821211271316252158058407414740520758529)) := by
  have split : ∃ k, n.factorization 10753 = 16*(2*k+1) := ⟨n.factorization 10753 / 32,by omega⟩
  have hv0 : 848783185271730653553409∣n := child hn (by norm_num : Nat.Prime 10753) hd (by decide) (by decide) split
  have hv1 : 18821211271316252158058407414740520758529∣n := child hn (by norm_num : Nat.Prime 10753) hd (by decide) (by decide) split
  constructor
  · exact ⟨hv0,even_from_five hn hs hm h19 prime848783185271730653553409 hv0 (by decide) (by decide)⟩
  · exact ⟨hv1,even_from_five hn hs hm h19 prime18821211271316252158058407414740520758529 hv1 (by decide) (by decide)⟩
end Seed10753

namespace SupportBounds

theorem exclude_weights {S : Finset ℕ} (fixed : 10753 ∈ S)
    (sub : ∀ T : Finset ℕ, T ⊆ S →
      ∏ p ∈ T, (((p:ℚ)+1)/((p:ℚ)-2-9)) ≤ 2101/2097) :
    10861 ∉ S ∧ 5431 ∉ S := by
  constructor
  · intro h
    have v := sub {10753,10861} (by simp [Finset.insert_subset_iff,fixed,h])
    norm_num [Finset.prod_insert, Finset.prod_singleton] at v
  · intro h
    have v := sub {10753,5431} (by simp [Finset.insert_subset_iff,fixed,h])
    norm_num [Finset.prod_insert, Finset.prod_singleton] at v

theorem excluded_10861 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (bad1 : 10861 ∉ S) (bad2 : 5431 ∉ S) (bad97 : ¬97 ∣ n) : ¬10861 ∣ n := by
  have child (p c : ℕ) (hp : p.Prime) (hp2 : p≠2) (pn : p∣n) (ns : p∉S)
      (cop : c.Coprime 2) (div : c ∣ p+1) : c ∣ n := by
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' pn
    have hlt : ¬2 ≤ n.factorization p := fun h =>
      ns ((hs p).mpr ⟨hp,hp2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    have he : n.factorization p=1 := by omega
    have hmem := Nat.mem_primeFactors.mpr ⟨hp,pn,hn.2.ne'⟩
    apply cop.dvd_of_dvd_mul_left
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    apply dvd_trans _ (Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r) hmem)
    simpa only [he,pow_one,Nat.add_comm 1] using div
  intro hd
  have h5431 := child 10861 5431 (by norm_num) (by decide) hd bad1 (by decide) (by decide)
  exact bad97 (child 5431 97 (by norm_num) (by decide) h5431 bad2 (by decide) (by decide))

end SupportBounds

namespace SupportBounds

theorem at_least_eleven {S : Finset ℕ}
    (support : ({10753, 48919385089, 59649589127497217, 39257233394241687553, 5704689200685129054721, 328516339886958171419482857961643272193, 12914340854285079433782775726161803964147713, 77338582801985556033595814340666648061420033, 229129451218312636212271855141890456413162628857895305855807471764733953} : Finset ℕ) ⊆ S)
    (extras : (943629890113 ∈ S ∧ 94712103416681612737 ∈ S) ∨
      (848783185271730653553409 ∈ S ∧ 18821211271316252158058407414740520758529 ∈ S)) :
    11 ≤ S.card := by
  let T : Finset ℕ := {10753, 48919385089, 59649589127497217, 39257233394241687553, 5704689200685129054721, 328516339886958171419482857961643272193, 12914340854285079433782775726161803964147713, 77338582801985556033595814340666648061420033, 229129451218312636212271855141890456413162628857895305855807471764733953}
  have grow (u v : ℕ) (hu : u∈S) (hv : v∈S) (big : (insert u (insert v T)).card=11) :
      11 ≤ S.card := by
    rw [←big]
    exact Finset.card_le_card (Finset.insert_subset hu (Finset.insert_subset hv support))
  rcases extras with ⟨hu,hv⟩|⟨hu,hv⟩
  · exact grow _ _ hu hv (by decide)
  · exact grow _ _ hu hv (by decide)

end SupportBounds

namespace Lit10753

theorem prime992448001 : Nat.Prime 992448001 := by
  refine lucas_primality 992448001 (7:ZMod 992448001) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 992448001-1=2^9*3^2*5^3*1723^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 1723)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide

theorem prime8721133447937 : Nat.Prime 8721133447937 := by
  refine lucas_primality 8721133447937 (3:ZMod 8721133447937) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 8721133447937-1=2^8*7^2*13^1*29^1*433^1*4259^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h|h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 13)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 29)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 433)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 4259)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide

theorem prime4988814880513 : Nat.Prime 4988814880513 := by
  refine lucas_primality 4988814880513 (10:ZMod 4988814880513) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 4988814880513-1=2^8*3^1*29^1*181^1*439^1*2819^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h|h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 29)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 181)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 439)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2819)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide

theorem prime2494407440257 : Nat.Prime 2494407440257 := by
  refine lucas_primality 2494407440257 (5:ZMod 2494407440257) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 2494407440257-1=2^7*3^1*29^1*181^1*439^1*2819^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h|h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 29)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 181)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 439)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2819)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide

theorem prime54675539 : Nat.Prime 54675539 := by
  refine lucas_primality 54675539 (2:ZMod 54675539) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 54675539-1=2^1*71^1*385039^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 71)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 385039)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide


theorem component_dvd {n b q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : b.Prime) (hbn : b ∣ n) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ b ^ n.factorization b + 1) : q ∣ n := by
  have hm : b ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hb, hbn, h.2.ne'⟩
  have ht : q ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
    exact (by simpa [Nat.add_comm] using hd : q ∣ 1 + b ^ n.factorization b).trans
      (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hm)
  exact (hq.dvd_mul.mp ht).resolve_left
    (fun hd2 => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2))

theorem lift_odd_dvd {b d e q : ℕ} (hr : e % (2 * d) = d) (hq : q ∣ b ^ d + 1) :
    q ∣ b ^ e + 1 := by
  have he : e = d * (2 * (e / (2 * d)) + 1) := by
    have hh := Nat.div_add_mod e (2 * d)
    rw [hr] at hh
    nlinarith only [hh]
  have ht := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1
    (n := 2 * (e / (2 * d)) + 1) ⟨_, rfl⟩
  rw [one_pow, ← pow_mul, ← he] at ht
  exact hq.trans ht

lemma even_member {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ x, x∈S ↔ x.Prime ∧ x≠2 ∧ x^2∣n) (hp : p.Prime) (hp2 : p≠2)
    (pn : p∣n) (he : Even (n.factorization p)) : p∈S := by
  have pos := hp.factorization_pos_of_dvd hn.2.ne' pn
  obtain ⟨k,hk⟩ := he
  exact (hs _).mpr ⟨hp,hp2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩

private lemma odd_child {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime)
    (pn : p∣n) (hq : q.Prime) (hq2 : q≠2) (div : q∣p+1)
    (odd : ¬Even (n.factorization p)) : q∣n := by
  refine component_dvd hn hp pn hq hq2 (lift_odd_dvd (d:=1) ?_ (by simpa using div))
  rw [Nat.even_iff] at odd
  omega

/-- Three fresh repeated primes occur at dyadic level 5. -/
theorem level5 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ x, x∈S ↔ x.Prime ∧ x≠2 ∧ x^2∣n) (hold : ({10753,48919385089,59649589127497217,39257233394241687553,
  5704689200685129054721,328516339886958171419482857961643272193,
  12914340854285079433782775726161803964147713,77338582801985556033595814340666648061420033,
  229129451218312636212271855141890456413162628857895305855807471764733953} : Finset ℕ) ⊆ S)
    (exactLevel : n.factorization 10753 % 64 = 32) (ban : ¬13∣n)
    (charge : ∀ p : ℕ, p.Prime → p≠2 → p≠5 → p∣n → p%3=2 → p∈S) :
    ∃ r : ℕ, r.Prime ∧ r%3=2 ∧ r∉insert 992448001 (insert 8721133447937 ({10753,48919385089,59649589127497217,39257233394241687553,
  5704689200685129054721,328516339886958171419482857961643272193,
  12914340854285079433782775726161803964147713,77338582801985556033595814340666648061420033,
  229129451218312636212271855141890456413162628857895305855807471764733953} : Finset ℕ)) ∧
      r∈S ∧ 992448001∈S ∧ 8721133447937∈S ∧ 12 ≤ S.card := by
  let old : Finset ℕ := {10753,48919385089,59649589127497217,39257233394241687553,
  5704689200685129054721,328516339886958171419482857961643272193,
  12914340854285079433782775726161803964147713,77338582801985556033595814340666648061420033,
  229129451218312636212271855141890456413162628857895305855807471764733953}
  have seed : Nat.Prime 10753 ∧ 10753 ≠ 2 ∧ 10753^2 ∣ n := (hs 10753).mp (hold (by decide +kernel))
  have div (p : ℕ) (hp : p.Prime) (hp2 : p≠2) (d : p∣10753^32+1) : p∣n :=
    component_dvd hn seed.1 ((dvd_pow_self 10753 (by decide : 2≠0)).trans seed.2.2)
      hp hp2 (lift_odd_dvd (b:=10753) (d:=32) exactLevel d)
  have hd1 := div 992448001 prime992448001 (by decide) (by decide +kernel)
  have h1 : 992448001∈S := by
    apply even_member hn hs prime992448001 (by decide) hd1
    by_contra he
    exact ban (odd_child hn prime992448001 hd1 (by norm_num : Nat.Prime 13) (by decide) (by decide) he)
  have h2 := charge 8721133447937 prime8721133447937 (by decide) (by decide)
    (div _ prime8721133447937 (by decide) (by decide +kernel)) (by decide)
  let C : ℕ := 58970929986175911786083256309261886972738237074317109154821998774359496947014181176920921326890458747660033
  let augmented := insert 992448001 (insert 8721133447937 old)
  obtain ⟨r,hp,hd,hr⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 C (by decide +kernel)
  have r2 : r≠2 := fun e => (by decide +kernel : ¬2∣C) (e ▸ hd)
  have r5 : r≠5 := fun e => (by decide +kernel : ¬5∣C) (e ▸ hd)
  have cop : ∀ y ∈ augmented, ¬ y∣C := by decide +kernel
  have fresh : r ∉ augmented := fun e => cop r e hd
  have mem := charge r hp r2 r5 (div r hp r2 (hd.trans (by decide +kernel : C∣10753^32+1))) hr
  have subs : augmented ⊆ S := Finset.insert_subset h1 (Finset.insert_subset h2 hold)
  have card := Finset.card_le_card (Finset.insert_subset mem subs)
  rw [Finset.card_insert_of_notMem fresh, show augmented.card = 11 by decide +kernel] at card
  exact ⟨r,hp,hr,fresh,mem,h1,h2,card⟩

/-- In the exact level-6 case one of two explicit new primes has even exponent. -/
theorem level6 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ x, x∈S ↔ x.Prime ∧ x≠2 ∧ x^2∣n) (hold : ({10753,48919385089,59649589127497217,39257233394241687553,
  5704689200685129054721,328516339886958171419482857961643272193,
  12914340854285079433782775726161803964147713,77338582801985556033595814340666648061420033,
  229129451218312636212271855141890456413162628857895305855807471764733953} : Finset ℕ) ⊆ S)
    (exactLevel : n.factorization 10753 % 128 = 64)
    (charge : ∀ p : ℕ, p.Prime → p≠2 → p≠5 → p∣n → p%3=2 → p∈S)
    (weight : 11 ≤ S.card → ∀ T : Finset ℕ, T ⊆ S →
      ∏ x ∈ T, (((x:ℚ)+1)/((x:ℚ)-2-11)) ≤ 2101/2097) :
    ∃ r, (r=4988814880513 ∨ r=2494407440257) ∧ Even (n.factorization r) ∧ r ∈ S ∧
      10 ≤ S.card := by
  let old : Finset ℕ := {10753,48919385089,59649589127497217,39257233394241687553,
  5704689200685129054721,328516339886958171419482857961643272193,
  12914340854285079433782775726161803964147713,77338582801985556033595814340666648061420033,
  229129451218312636212271855141890456413162628857895305855807471764733953}
  have seed : Nat.Prime 10753 ∧ 10753 ≠ 2 ∧ 10753^2 ∣ n := (hs 10753).mp (hold (by decide +kernel))
  have hd1 := component_dvd hn seed.1 ((dvd_pow_self 10753 (by decide : 2≠0)).trans seed.2.2)
    prime4988814880513 (by decide) (lift_odd_dvd (b:=10753) (d:=64) exactLevel (by decide +kernel))
  have step (r : ℕ) (cases : r=4988814880513 ∨ r=2494407440257) (hp : r.Prime) (r2 : r≠2)
      (rn : r∣n) (he : Even (n.factorization r)) :
      ∃ r, (r=4988814880513 ∨ r=2494407440257) ∧ Even (n.factorization r) ∧ r∈S ∧ 10 ≤ S.card := by
    have mem := even_member hn hs hp r2 rn he
    have fresh : r∉old := by rcases cases with rfl|rfl <;> decide +kernel
    have card := Finset.card_le_card (Finset.insert_subset mem hold)
    rw [Finset.card_insert_of_notMem fresh,show old.card = 9 by decide +kernel] at card
    exact ⟨r,cases,he,mem,card⟩
  by_cases he : Even (n.factorization 4988814880513)
  · exact step _ (.inl rfl) prime4988814880513 (by decide) hd1 he
  have hd2 := odd_child hn prime4988814880513 hd1 prime2494407440257 (by decide) (by decide) he
  apply step _ (.inr rfl) prime2494407440257 (by decide) hd2
  by_contra ho
  have m1 : 22811∈S := charge _ (by norm_num) (by decide) (by decide)
    (odd_child hn prime2494407440257 hd2 (by norm_num) (by decide) (by decide) ho) (by decide)
  have m2 : 54675539∈S := charge _ prime54675539 (by decide) (by decide)
    (odd_child hn prime2494407440257 hd2 prime54675539 (by decide) (by decide) ho) (by decide)
  have subs := Finset.insert_subset m1 (Finset.insert_subset m2 hold)
  have card := Finset.card_le_card subs
  rw [show (insert 22811 (insert 54675539 old)).card = 11 by decide +kernel] at card
  have w := weight card {10753,22811} (Finset.insert_subset (hold (by decide +kernel)) (Finset.singleton_subset_iff.mpr m1))
  norm_num [Finset.prod_insert] at w

end Lit10753

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ T : Finset ℕ, S ⊆ T → (∀ p ∈ T, p.Prime ∧ 128 ≤ p ∧ T.card + 3 ≤ p) →
      (∏ p ∈ T, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (T.card : ℚ)))) ≤ 2101 / 2097 →
      (∃ p ∈ T, p ∣ 2 ^ padicValNat 2 n + 1 ∧ p % 3 = 2) ∧
      ∀ p ∈ T, p % 3 = 2 → Even (n.factorization p)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 896 ≤ padicValNat 2 n →
    2501 / 2500 < (∏ p ∈ S, (1 + 5 / (p : ℚ))) → S.card ≤ 20 → 10753 ∈ S →
    10753 ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n % 256 = 128 →
    59649589127497217 ∈ S → 16 ∣ n.factorization 59649589127497217 →
    n.factorization 59649589127497217 % 128 ≠ 64 →
    n.factorization 59649589127497217 % 256 ≠ 128 →
    5704689200685129054721 ∈ S → 8 ∣ n.factorization 5704689200685129054721 →
    9 ≤ S.card → S.card ≤ 17 → padicValNat 2 n % 1792 = 896 →
    ¬ 5 ∣ padicValNat 2 n → ¬ 9 ∣ padicValNat 2 n → ¬ 19 ∣ padicValNat 2 n →
    n.factorization 10753 % 16 = 8 → 11 ≤ S.card →
    943629890113 ∈ S → Even (n.factorization 943629890113) → 94712103416681612737 ∈ S → Even (n.factorization 94712103416681612737) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ T : Finset ℕ, S ⊆ T → (∀ p ∈ T, p.Prime ∧ 128 ≤ p ∧ T.card + 3 ≤ p) →
      (∏ p ∈ T, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (T.card : ℚ)))) ≤ 2101 / 2097 →
      (∃ p ∈ T, p ∣ 2 ^ padicValNat 2 n + 1 ∧ p % 3 = 2) ∧
      ∀ p ∈ T, p % 3 = 2 → Even (n.factorization p)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 896 ≤ padicValNat 2 n →
    2501 / 2500 < (∏ p ∈ S, (1 + 5 / (p : ℚ))) → S.card ≤ 20 → 10753 ∈ S →
    10753 ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n % 256 = 128 →
    59649589127497217 ∈ S → 16 ∣ n.factorization 59649589127497217 →
    n.factorization 59649589127497217 % 128 ≠ 64 →
    n.factorization 59649589127497217 % 256 ≠ 128 →
    5704689200685129054721 ∈ S → 8 ∣ n.factorization 5704689200685129054721 →
    9 ≤ S.card → S.card ≤ 17 → padicValNat 2 n % 1792 = 896 →
    ¬ 5 ∣ padicValNat 2 n → ¬ 9 ∣ padicValNat 2 n → ¬ 19 ∣ padicValNat 2 n →
    n.factorization 10753 % 32 = 16 → 11 ≤ S.card →
    848783185271730653553409 ∈ S → Even (n.factorization 848783185271730653553409) → 18821211271316252158058407414740520758529 ∈ S → Even (n.factorization 18821211271316252158058407414740520758529) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ T : Finset ℕ, S ⊆ T → (∀ p ∈ T, p.Prime ∧ 128 ≤ p ∧ T.card + 3 ≤ p) →
      (∏ p ∈ T, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (T.card : ℚ)))) ≤ 2101 / 2097 →
      (∃ p ∈ T, p ∣ 2 ^ padicValNat 2 n + 1 ∧ p % 3 = 2) ∧
      ∀ p ∈ T, p % 3 = 2 → Even (n.factorization p)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 896 ≤ padicValNat 2 n →
    2501 / 2500 < (∏ p ∈ S, (1 + 5 / (p : ℚ))) → S.card ≤ 20 → 10753 ∈ S →
    10753 ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n % 256 = 128 →
    59649589127497217 ∈ S → 16 ∣ n.factorization 59649589127497217 →
    n.factorization 59649589127497217 % 128 ≠ 64 →
    n.factorization 59649589127497217 % 256 ≠ 128 →
    5704689200685129054721 ∈ S → 8 ∣ n.factorization 5704689200685129054721 →
    9 ≤ S.card → S.card ≤ 17 → padicValNat 2 n % 1792 = 896 →
    ¬ 5 ∣ padicValNat 2 n → ¬ 9 ∣ padicValNat 2 n → ¬ 19 ∣ padicValNat 2 n →
    n.factorization 10753 % 64 = 32 → 12 ≤ S.card → 992448001 ∈ S → 8721133447937 ∈ S →
    (∃ r ∈ S, r % 3 = 2 ∧ r ≠ 992448001 ∧ r ≠ 8721133447937) →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ T : Finset ℕ, S ⊆ T → (∀ p ∈ T, p.Prime ∧ 128 ≤ p ∧ T.card + 3 ≤ p) →
      (∏ p ∈ T, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (T.card : ℚ)))) ≤ 2101 / 2097 →
      (∃ p ∈ T, p ∣ 2 ^ padicValNat 2 n + 1 ∧ p % 3 = 2) ∧
      ∀ p ∈ T, p % 3 = 2 → Even (n.factorization p)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 896 ≤ padicValNat 2 n →
    2501 / 2500 < (∏ p ∈ S, (1 + 5 / (p : ℚ))) → S.card ≤ 20 → 10753 ∈ S →
    10753 ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n % 256 = 128 →
    59649589127497217 ∈ S → 16 ∣ n.factorization 59649589127497217 →
    n.factorization 59649589127497217 % 128 ≠ 64 →
    n.factorization 59649589127497217 % 256 ≠ 128 →
    5704689200685129054721 ∈ S → 8 ∣ n.factorization 5704689200685129054721 →
    9 ≤ S.card → S.card ≤ 17 → padicValNat 2 n % 1792 = 896 →
    ¬ 5 ∣ padicValNat 2 n → ¬ 9 ∣ padicValNat 2 n → ¬ 19 ∣ padicValNat 2 n →
    n.factorization 10753 % 128 = 64 → 10 ≤ S.card →
    (∃ r ∈ S, (r = 4988814880513 ∨ r = 2494407440257) ∧ Even (n.factorization r)) →
    padicValNat 2 n ≤ A

private lemma four_levels (e : ℕ) (h : 8 ∣ e ∧ e % 256 ≠ 128 ∧ ¬256 ∣ e) :
    e % 16 = 8 ∨ e % 32 = 16 ∨ e % 64 = 32 ∨ e % 128 = 64 := by
  obtain ⟨h1,h2,h3⟩ := h
  omega

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H1_R1 (subset_weight charge_repeats half_order_896_restrictions)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H1_R1.H2 := by
  rintro ⟨A1,b1⟩ ⟨A2,b2⟩ ⟨A3,b3⟩ ⟨A4,b4⟩
  refine ⟨max (max A1 A2) (max A3 A4),?_⟩
  intro n hn hnsq S hs hm hw h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
      h223 h991 h1783 ha hthick hcard hr hseed hmod hF he16 he128 he256 hF2 he8 h9 h17 hres ha5 ha9 ha19 hcase
  have support := (half_order_896_restrictions hn hs hm hw hsmall h5 h19 hr hF hF2 hres).1
  have min128 := fun q hq => (hm q hq).1
  have dom := fun q hq => (hm q hq).2
  have charge (p : ℕ) := charge_repeats (p:=p) hn hs min128 h5
  have source := (dvd_pow_self 10753 (by decide : 2≠0)).trans ((hs 10753).mp hr).2.2
  have levels : n.factorization 10753 % 16 = 8 ∨ n.factorization 10753 % 32 = 16 ∨
      n.factorization 10753 % 64 = 32 ∨ n.factorization 10753 % 128 = 64 := by
    exact four_levels _ hcase
  rcases levels with lev|lev|lev|lev
  · obtain ⟨w1,w2⟩ := SupportBounds.exclude_weights hr
      (fun T hT => subset_weight hT h9 dom hw)
    have no97 : ¬97 ∣ n := by
      intro hd
      have hit := hsmall 97 (by norm_num) hd (by decide)
      norm_num at hit
    have no211 : ¬211 ∣ n := by
      intro hd
      have hit := hsmall 211 (by norm_num) hd (by decide)
      norm_num at hit
    have no10861 := SupportBounds.excluded_10861 hn hs w1 w2 no97
    obtain ⟨⟨d1,e1⟩,⟨d2,e2⟩⟩ := Seed10753.t3 hn source lev no211 no10861
    have m1 := Lit10753.even_member hn hs Seed10753.prime943629890113 (by decide) d1 e1
    have m2 := Lit10753.even_member hn hs Seed10753.prime94712103416681612737 (by decide) d2 e2
    have card := SupportBounds.at_least_eleven support (Or.inl ⟨m1,m2⟩)
    exact (b1 n hn hnsq S hs hm hw h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
      h223 h991 h1783 ha hthick hcard hr hseed hmod hF he16 he128 he256 hF2 he8 h9 h17 hres ha5 ha9 ha19 lev card m1 e1 m2 e2).trans ((le_max_left _ _).trans (le_max_left _ _))
  · obtain ⟨⟨d1,e1⟩,⟨d2,e2⟩⟩ := Seed10753.t4 hn source lev hs min128 h19
    have m1 := Lit10753.even_member hn hs Seed10753.prime848783185271730653553409 (by decide) d1 e1
    have m2 := Lit10753.even_member hn hs Seed10753.prime18821211271316252158058407414740520758529 (by decide) d2 e2
    have card := SupportBounds.at_least_eleven support (Or.inr ⟨m1,m2⟩)
    exact (b2 n hn hnsq S hs hm hw h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
      h223 h991 h1783 ha hthick hcard hr hseed hmod hF he16 he128 he256 hF2 he8 h9 h17 hres ha5 ha9 ha19 lev card m1 e1 m2 e2).trans ((le_max_right _ _).trans (le_max_left _ _))
  · have no13 : ¬13 ∣ n := by
      intro hd
      have hit := hsmall 13 (by norm_num) hd (by decide)
      norm_num at hit
    obtain ⟨r,_,rc,fresh,mem,m1,m2,card⟩ := Lit10753.level5 hn hs support lev no13 charge
    have ne1 : r ≠ 992448001 := fun h => fresh (Finset.mem_insert.mpr (.inl h))
    have ne2 : r ≠ 8721133447937 := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (.inl h)))
    exact (b3 n hn hnsq S hs hm hw h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
      h223 h991 h1783 ha hthick hcard hr hseed hmod hF he16 he128 he256 hF2 he8 h9 h17 hres ha5 ha9 ha19 lev card m1 m2 ⟨r,mem,rc,ne1,ne2⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · obtain ⟨r,cases,even,mem,card⟩ := Lit10753.level6 hn hs support lev charge
      (fun h11 T hT => subset_weight hT h11 dom hw)
    exact (b4 n hn hnsq S hs hm hw h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
      h223 h991 h1783 ha hthick hcard hr hseed hmod hF he16 he128 he256 hF2 he8 h9 h17 hres ha5 ha9 ha19 lev card ⟨r,mem,cases,even⟩).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H1_R1_H2_R1
