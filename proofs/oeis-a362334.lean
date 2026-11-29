import OMAStatements.S_oeis_a362334

/-!
A counterexample to the first inequality in OEIS A362334. At the witness below,
n and (n + 1)/2 are prime. The two odd neighbors of 2n each have many distinct
small prime factors, which give an upper bound for their totients.
-/

namespace A362334Proof

/- The repeated-squaring Lucas certificate checker is adapted from the repository proof
   of `oeis-a402459.R1.H1`. All arithmetic checks reduce in the kernel. -/
private def residue (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, e =>
    if e = 0 then 1 % m
    else ((residue m a k (e / 2)) ^ 2 * (if e % 2 = 1 then a else 1)) % m

private lemma cast_residue (m a : ℕ) : ∀ k e, e < 2 ^ k →
    (residue m a k e : ZMod m) = (a : ZMod m) ^ e := by
  intro k
  induction k with
  | zero =>
    intro e he
    have hz : e = 0 := by simpa using he
    simp [residue, hz, ZMod.natCast_mod]
  | succ k ih =>
    intro e he
    rw [pow_succ] at he
    have hd : e / 2 < 2 ^ k := by omega
    by_cases hz : e = 0
    · simp [residue, hz, ZMod.natCast_mod]
    rw [residue, if_neg hz, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih _ hd, ← pow_mul]
    by_cases h : e % 2 = 1
    · rw [if_pos h, ← pow_succ, show e / 2 * 2 + 1 = e by omega]
    · rw [if_neg h, Nat.cast_one, mul_one, show e / 2 * 2 = e by omega]

private lemma certify (p a : ℕ) (fs : List ℕ) (hfs : ∀ q ∈ fs, q.Prime)
    (h : fs.prod = p - 1 ∧ p - 1 < 2 ^ 128 ∧ residue p a 128 (p - 1) = 1 ∧
      fs.all (fun q => decide (residue p a 128 ((p - 1) / q) % p ≠ 1 % p)) = true) :
    p.Prime := by
  rcases h with ⟨hprod, hbound, hfull, hparts⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← cast_residue _ _ _ _ hbound, hfull, Nat.cast_one]
  · intro q hq hd
    rw [← hprod] at hd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    have eq := (Nat.prime_dvd_prime_iff_eq hq (hfs r hr)).mp hqr
    subst r
    have hn := of_decide_eq_true ((List.all_eq_true.mp hparts) q hr)
    intro one
    apply hn
    apply (ZMod.natCast_eq_natCast_iff' _ 1 p).mp
    rw [cast_residue _ _ _ _ ((Nat.div_le_self _ q).trans_lt hbound), one, Nat.cast_one]

private theorem prime1002077 : Nat.Prime 1002077 := by
  apply certify 1002077 2 [2, 2, 379, 661] ?_ (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> norm_num

private theorem prime2379865321 : Nat.Prime 2379865321 := by
  apply certify 2379865321 13 [2, 2, 2, 3, 3, 3, 5, 7, 7, 44971] ?_ (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime28806181361 : Nat.Prime 28806181361 := by
  apply certify 28806181361 3 [2, 2, 2, 2, 5, 11, 4561, 7177] ?_ (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime184647622524011 : Nat.Prime 184647622524011 := by
  apply certify 184647622524011 2 [2, 5, 641, 28806181361] ?_ (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> first | exact prime28806181361 | norm_num

theorem primeN : Nat.Prime 95115423529155146975568222527593 := by
  apply certify 95115423529155146975568222527593 5
    [2, 2, 2, 3, 3, 3, 1002077, 2379865321, 184647622524011] ?_ (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime1002077 | exact prime2379865321 | exact prime184647622524011 | norm_num

theorem primeQ : Nat.Prime 47557711764577573487784111263797 := by
  apply certify 47557711764577573487784111263797 5
    [2, 2, 3, 3, 3, 1002077, 2379865321, 184647622524011] ?_ (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime1002077 | exact prime2379865321 | exact prime184647622524011 | norm_num

/-- Compute the totient of the squarefree part whose primes are given. -/
private theorem totient_prime_product (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p)
    (hc : ps.Pairwise Nat.Coprime) :
    Nat.totient ps.prod = (ps.map (· - 1)).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hcop, htail⟩ := List.pairwise_cons.mp hc
    have hp' : p.Prime := hp _ List.mem_cons_self
    have hps : ∀ q ∈ ps, Nat.Prime q := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    rw [List.prod_cons, Nat.totient_mul (Nat.coprime_list_prod_right_iff.mpr hcop),
      Nat.totient_prime hp', ih hps htail]
    rfl

/-- The coprime cofactor can be bounded without factoring it. -/
private theorem bound_from_primes (ps : List ℕ) (r : ℕ) (hp : ∀ p ∈ ps, Nat.Prime p)
    (hc : ps.Pairwise Nat.Coprime) (hr : ps.prod.Coprime r) :
    Nat.totient (ps.prod * r) ≤ (ps.map (· - 1)).prod * r := by
  rw [Nat.totient_mul hr, totient_prime_product ps hp hc]
  exact Nat.mul_le_mul_left _ (Nat.totient_le r)

theorem oddBound : Nat.totient 190230847058310293951136445055185 +
    Nat.totient 190230847058310293951136445055187 < 190230847058310293951136445055184 := by
  have hu := bound_from_primes [5, 7, 11, 17, 23, 37, 41, 47, 61, 71, 73]
    56059468030168943 (by decide) (by decide) (by decide)
  have hv := bound_from_primes [3, 13, 19, 29, 31, 43, 53, 59, 67, 79]
    401240544603351941 (by decide) (by decide) (by decide)
  change Nat.totient 190230847058310293951136445055185 ≤ 94864776541715674406108528640000 at hu
  change Nat.totient 190230847058310293951136445055187 ≤ 94948259900986488320898290196480 at hv
  omega

open OMA.S_oeis_a362334

/-- For odd primes n and q with n + 1 = 2q, the two totients at even
arguments are φ(2n) = n − 1 and φ(2n + 2) = 2(q − 1). -/
private theorem evenValue {n q : ℕ} (hn : n.Prime) (hq : q.Prime)
    (hon : Odd n) (hoq : Odd q) (h : n + 1 = 2 * q) :
    a (2 * n) = n - 1 + 2 * (q - 1) := by
  unfold a
  rw [show 2 * n + 2 = 2 * (2 * q) by omega, Nat.totient_two_mul_of_odd hon,
    Nat.totient_prime hn, Nat.totient_two_mul_of_even (even_two_mul q),
    Nat.totient_two_mul_of_odd hoq, Nat.totient_prime hq]

private abbrev witness : ℕ := 95115423529155146975568222527593

end A362334Proof

open A362334Proof OMA.S_oeis_a362334 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a362334.main) := by
  intro h
  have he : a (2 * witness) = 190230847058310293951136445055184 :=
    evenValue primeN primeQ (by decide) (by decide) (by decide)
  have hle := (h witness (by decide)).1
  rw [he, show 2 * witness - 1 = 190230847058310293951136445055185 by decide, a,
    show 190230847058310293951136445055185 + 2 = 190230847058310293951136445055187 by decide] at hle
  exact (Nat.not_le.mpr oddBound) hle
