import OMAStatements.S_oeis_a015126
namespace Trial015126


def target : ℕ := 75058848464896
def oddWitness : ℕ := 151221503489655
def evenWitness : ℕ := 150126286864384

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 10000 in
lemma prime17477 : Nat.Prime 17477 := by norm_num

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 10000 in
lemma evenWitness_totient : Nat.totient evenWitness = target := by
  have hc : Nat.Coprime ((2 : ℕ) ^ 33) 17477 := by norm_num
  rw [show evenWitness = (2 : ℕ) ^ 33 * 17477 by norm_num [evenWitness]]
  rw [Nat.totient_mul hc, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega),
    Nat.totient_prime prime17477]
  norm_num [target]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 10000 in
lemma oddWitness_totient : Nat.totient oddWitness = target := by
  rw [show oddWitness = (((3 * 5 * 17 * 137) * 257 ^ 2) * 65537 : ℕ) by norm_num [oddWitness]]
  rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 * 5 * 17 * 137 * 257 ^ 2) 65537)]
  rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 * 5 * 17 * 137) (257 ^ 2))]
  rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 * 5 * 17) 137)]
  rw [Nat.totient_mul (by norm_num : Nat.Coprime (3 * 5) 17)]
  rw [Nat.totient_mul (by norm_num : Nat.Coprime 3 5)]
  rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 257) (by omega)]
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3),
    Nat.totient_prime (by norm_num : Nat.Prime 5),
    Nat.totient_prime (by norm_num : Nat.Prime 17),
    Nat.totient_prime (by norm_num : Nat.Prime 137),
    Nat.totient_prime (by norm_num : Nat.Prime 65537)]
  norm_num [target]



def tp (p e : ℕ) : ℕ := if e = 0 then 1 else p ^ (e - 1) * (p - 1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 10000 in
lemma exponent_bound {n p t b : ℕ} (hn : n ≠ 0)
    (hphi : Nat.totient n = t) (hnot : ¬ p ^ b ∣ t) : n.factorization p ≤ b := by
  by_contra h
  have he : b + 1 ≤ n.factorization p := by omega
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors
    (Finsupp.mem_support_iff.2 (by omega : n.factorization p ≠ 0))
  have hd : p ^ (b + 1) ∣ n := (hp.pow_dvd_iff_le_factorization hn).2 he
  have ht := Nat.totient_dvd_of_dvd hd
  rw [Nat.totient_prime_pow_succ hp, hphi] at ht
  exact hnot (dvd_trans (dvd_mul_right _ _) ht)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 10000 in
lemma prod_repr {n : ℕ} {s : Finset ℕ} (hn : n ≠ 0)
    (hs : n.factorization.support ⊆ s) :
    n = ∏ p ∈ s, p ^ n.factorization p := by
  exact (Nat.prod_factorization_pow_eq_self hn).symm.trans
    (Finsupp.prod_of_support_subset _ hs (fun p e => p ^ e) (by simp))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 10000 in
lemma totient_repr {n : ℕ} {s : Finset ℕ} (hn : n ≠ 0)
    (hs : n.factorization.support ⊆ s) :
    Nat.totient n = ∏ p ∈ s, tp p (n.factorization p) := by
  rw [Nat.totient_eq_prod_factorization hn]
  calc
    _ = n.factorization.prod tp := by
      apply Finsupp.prod_congr
      intro p hp
      simp only [Finsupp.mem_support_iff] at hp
      simp [tp, hp]
    _ = _ := Finsupp.prod_of_support_subset _ hs _ (by simp [tp])
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 10000 in
lemma finite_certificate : ∀ (a b : Fin 2) (c : Fin 3) (d : Fin 2) (e : Fin 3)
    (f g h i : Fin 2),
    tp 3 a * tp 5 b * tp 17 c * tp 137 d * tp 257 e *
      tp 17477 f * tp 65537 g * tp 557057 h * tp 2281701377 i = 75058848464896 →
    (a.val = 1 ∧ b.val = 1 ∧ c.val = 1 ∧ d.val = 1 ∧ e.val = 2 ∧
      f.val = 0 ∧ g.val = 1 ∧ h.val = 0 ∧ i.val = 0) := by
  decide +kernel


/- An elementary complete divisor decomposition of the target totient. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 10000 in
lemma divisor_target_form {d : ℕ} (hd : d ∣ 75058848464896) :
    ∃ a b c : ℕ, a ≤ 34 ∧ (b = 1 ∨ b = 17) ∧ (c = 1 ∨ c = 257) ∧
      d = 2^a*b*c := by
  have hd' : d ∣ (2^34 * 17) * 257 := by norm_num at ⊢; exact hd
  obtain ⟨x, c, hx, hc, hdc⟩ := exists_dvd_and_dvd_of_dvd_mul hd'
  obtain ⟨u, b, hu, hb, hxb⟩ := exists_dvd_and_dvd_of_dvd_mul hx
  obtain ⟨a, ha, hua⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  refine ⟨a, b, c, ha, (Nat.dvd_prime (by norm_num : Nat.Prime 17)).mp hb,
    (Nat.dvd_prime (by norm_num : Nat.Prime 257)).mp hc, ?_⟩
  rw [hdc, hxb, hua]

def eligible : Finset ℕ := {3, 5, 17, 137, 257, 17477, 65537, 557057, 2281701377}

private def candidate (a : Fin 35) (b c : Bool) : ℕ :=
  2 ^ a.val * (if b then 17 else 1) * (if c then 257 else 1) + 1

-- Each row lists proper factors by the exponent of 2 in the predecessor.
-- A zero entry marks 2 or a candidate already in the eligible set.
private def candidateFactors : Bool → Bool → List ℕ
  | false, false =>
    [0, 0, 0, 3, 0, 3, 5, 3, 0, 3, 5, 3, 17, 3,
     5, 3, 0, 3, 5, 3, 17, 3, 5, 3, 97, 3, 5, 3,
     17, 3, 5, 3, 641, 3, 5]
  | false, true =>
    [2, 5, 3, 11, 3, 5, 3, 67, 3, 5, 3, 7, 3, 5,
     3, 1123, 3, 5, 3, 17, 3, 5, 3, 7, 3, 5, 3, 17,
     3, 5, 3, 1031, 3, 5, 3]
  | true, false =>
    [2, 5, 3, 0, 3, 5, 3, 7, 3, 5, 3, 37, 3, 5,
     3, 0, 3, 5, 3, 7, 3, 5, 3, 9871, 3, 5, 3, 0,
     3, 5, 3, 7, 3, 5, 3]
  | true, true =>
    [2, 3, 0, 3, 5, 3, 13, 3, 5, 3, 443, 3, 5, 3,
     11, 3, 5, 3, 13, 3, 5, 3, 23, 3, 5, 3, 79, 3,
     5, 3, 13, 3, 5, 3, 11]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem candidateCertificate : ∀ (a : Fin 35) (b c : Bool),
    let p := candidate a b c
    let d := (candidateFactors b c)[a.val]?.getD 0
    p = 2 ∨ p ∈ eligible ∨ (1 < d ∧ d < p ∧ d ∣ p) := by
  decide +kernel

theorem prime_predecessor_dvd_target {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hd : p - 1 ∣ 75058848464896) : p ∈ eligible := by
  obtain ⟨a, b, c, ha, hb, hc, heq⟩ := divisor_target_form hd
  obtain ⟨x, rfl⟩ : ∃ x : Bool, b = (if x then 17 else 1) := by
    rcases hb with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y : Bool, c = (if y then 257 else 1) := by
    rcases hc with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  let i : Fin 35 := ⟨a, by omega⟩
  have hpos := hp.one_lt
  have he : p = candidate i x y := by
    dsimp [candidate, i]
    omega
  have h := candidateCertificate i x y
  dsimp only at h
  rw [← he] at h
  rcases h with h | h | ⟨h1, h2, h3⟩
  · exact (hp2 h).elim
  · exact h
  · rcases hp.eq_one_or_self_of_dvd _ h3 with h | h <;> omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 10000 in
lemma odd_inverse_support {n : ℕ} (hodd : Odd n) (hphi : Nat.totient n = target) :
    n.factorization.support ⊆ eligible := by
  intro p hmem
  have hp := Nat.prime_of_mem_primeFactors hmem
  have hd := Nat.dvd_of_mem_primeFactors hmem
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    have he : Even n := even_iff_two_dvd.mpr hd
    exact (Nat.not_even_iff_odd.mpr hodd) he
  have hpred := Nat.totient_dvd_of_dvd hd
  rw [Nat.totient_prime hp, hphi] at hpred
  exact prime_predecessor_dvd_target hp hp2 hpred

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 10000 in
lemma unique_odd_inverse {n : ℕ} (hodd : Odd n) (hphi : Nat.totient n = target) :
    n = oddWitness := by
  have hn : n ≠ 0 := by intro h; subst n; norm_num at hodd
  have hs := odd_inverse_support hodd hphi
  have h3 := exponent_bound hn hphi (by norm_num [target] : ¬ (3 : ℕ)^1 ∣ target)
  have h5 := exponent_bound hn hphi (by norm_num [target] : ¬ (5 : ℕ)^1 ∣ target)
  have h17 := exponent_bound hn hphi (by norm_num [target] : ¬ (17 : ℕ)^2 ∣ target)
  have h137 := exponent_bound hn hphi (by norm_num [target] : ¬ (137 : ℕ)^1 ∣ target)
  have h257 := exponent_bound hn hphi (by norm_num [target] : ¬ (257 : ℕ)^2 ∣ target)
  have h17477 := exponent_bound hn hphi (by norm_num [target] : ¬ (17477 : ℕ)^1 ∣ target)
  have h65537 := exponent_bound hn hphi (by norm_num [target] : ¬ (65537 : ℕ)^1 ∣ target)
  have h557057 := exponent_bound hn hphi (by norm_num [target] : ¬ (557057 : ℕ)^1 ∣ target)
  have h2281701377 := exponent_bound hn hphi (by norm_num [target] : ¬ (2281701377 : ℕ)^1 ∣ target)
  have ht := (totient_repr hn hs).symm.trans hphi
  simp [eligible] at ht
  have hcert := finite_certificate
    ⟨n.factorization 3, by omega⟩ ⟨n.factorization 5, by omega⟩
    ⟨n.factorization 17, by omega⟩ ⟨n.factorization 137, by omega⟩
    ⟨n.factorization 257, by omega⟩ ⟨n.factorization 17477, by omega⟩
    ⟨n.factorization 65537, by omega⟩ ⟨n.factorization 557057, by omega⟩
    ⟨n.factorization 2281701377, by omega⟩ (by simpa only [mul_assoc, target] using ht)
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩ := hcert
  simp only at ha hb hc hd he hf hg hh hi
  have hnprod := prod_repr hn hs
  norm_num [eligible, ha,hb,hc,hd,he,hf,hg,hh,hi] at hnprod
  change n = 151221503489655
  exact hnprod


end Trial015126

open Trial015126

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 10000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a015126.main) := by
  intro hall
  have ho := hall oddWitness (by norm_num [oddWitness] : Odd oddWitness)
  have hf : Nat.totient (OMA.S_oeis_a015126.aSeq oddWitness) = Nat.totient oddWitness :=
    Nat.find_spec (⟨oddWitness, rfl⟩ : ∃ k : ℕ, Nat.totient k = Nat.totient oddWitness)
  have hu := unique_odd_inverse ho (hf.trans oddWitness_totient)
  have hle : OMA.S_oeis_a015126.aSeq oddWitness ≤ evenWitness :=
    Nat.find_min' (⟨oddWitness, rfl⟩ : ∃ k : ℕ, Nat.totient k = Nat.totient oddWitness)
      (evenWitness_totient.trans oddWitness_totient.symm)
  rw [hu] at hle
  norm_num [oddWitness, evenWitness] at hle
