import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R2.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R2.H1
-- Credit: @usjpin
-- uses note #240624

/-! Mod-3 forcing in the coprime squarefree prime-power core.

Write r for the prime of d and T for the canonical closure of the seed u = 2^a+1.
If r is not 3 then 3 lies in T: for odd a the prime 3 divides u, and for even a the seed
satisfies u = 2 mod 3, so it has a prime factor w = 2 mod 3, w lies in T and 3 divides 1+w.
The factor 4/3 of the prime 3 then forces 2^(k+1) < 3d. So for every d prime to 3 with
3d at most 2^(k+1) (d = 5, 17, 19, 37, 41, 67, 71, 73, 79, 83, 131, ...) the set is empty.
This is proved below, together with these consequences of the square obstruction at 3:
exactly (a+1) mod 2 primes of T are 2 mod 3, odd a satisfy a = 1 mod 6, the classes with
2-adic valuation v(a) = 2 (seed 17) and v(a) = 4 (seed 65537) are empty, v(a) = 3 needs
r = 11 or 43 (chain 257, 43, 11, 3), and v(a) = 5 needs r = 107 (chain 641, 107).
For a = 2 mod 4 the primes 3 and 5 give 2^(k+2) < 5d, and for a = 6 mod 12 the primes
3, 5, 7, 13 give 2^(k+6) < 65d unless r = 7.
For r = 3 we have d = 3^e with e at least 2 (e = 1 is the Graham-reducible d = 3), a is even,
between 1 and e primes of T are 2 mod 3, and the analogous bounds hold.
The odd multiples of 42, 72, 74 and 78 are excluded by the forced-pair certificates of
@ChristFollower873461 (note #240624). Data: for a up to 150 the balance holds only for
a in {7, 8, 13, 16, 19}, with (a, d) = (7, 11), (8, 9), (8, 11), (8, 43), (13, 683),
(16, 81), (19, 43691): each d has its own exponents.

H1 is the remaining case r = 3. H2 is the remaining case r different from 3 with
2^(k+1) < 3d. Both carry the constraints proved here. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R1

def H1 : Prop :=
  ∀ e k : ℕ, 2 ≤ e → 3 ^ e < 2 ^ k → 2 ^ k < 2 * 3 ^ e →
    {a : ℕ | let u := 2^a+1
      let P := fun x : ℕ => x.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ 3 ^ e)
      let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
      let T := step^[a] (P u)
      max 5 k ≤ a ∧ a % 24 ≠ 12 ∧ a % 2 = 0 ∧
      (a % 4 = 2 → 3 * 2 ^ k < 5 * 3 ^ e) ∧ (a % 12 = 6 → 48 * 2 ^ k < 65 * 3 ^ e) ∧
      (∀ b ∈ ({42, 72, 74, 78} : Finset ℕ), ¬ (b ∣ a ∧ Odd (a / b))) ∧
      1 ≤ (T.filter (fun z => z % 3 = 2)).card ∧ (T.filter (fun z => z % 3 = 2)).card ≤ e ∧
      u.Coprime (3 ^ e) ∧ Squarefree u ∧
      u*(∏ z ∈ T, (1+z)) = 2^(a+1-k)*3^e*(∏ z ∈ T, z)}.Finite

def H2 : Prop :=
  ∀ d k : ℕ, Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    d.primeFactors.card = 1 → ¬ 3 ∣ d → 2 ^ (k + 1) < 3 * d →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    {a : ℕ | let u := 2^a+1
      let P := fun x : ℕ => x.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ d)
      let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
      let T := step^[a] (P u)
      max 5 k ≤ a ∧ (a % 2 = 1 → a % 6 = 1) ∧ a % 8 ≠ 4 ∧ a % 32 ≠ 16 ∧
      (a % 16 = 8 → 11 ∣ d ∨ 43 ∣ d) ∧ (a % 64 = 32 → 107 ∣ d) ∧
      (a % 4 = 2 → 2 ^ (k + 2) < 5 * d) ∧ (a % 12 = 6 → 7 ∣ d ∨ 2 ^ (k + 6) < 65 * d) ∧
      (∀ b ∈ ({42, 72, 74, 78} : Finset ℕ), ¬ (b ∣ a ∧ Odd (a / b))) ∧
      3 ∈ T ∧ (T.filter (fun z => z % 3 = 2)).card = (a + 1) % 2 ∧
      u.Coprime d ∧ Squarefree u ∧
      u*(∏ z ∈ T, (1+z)) = 2^(a+1-k)*d*(∏ z ∈ T, z)}.Finite

lemma iter_spec {d : ℕ} {P : ℕ → Finset ℕ} (hP : ∀ x, ∀ p ∈ P x, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d)
    (u : ℕ) : ∀ n : ℕ, ∀ p ∈ (fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z)))^[n] (P u),
      p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d := by
  intro n
  induction n with
  | zero => exact hP u
  | succ n ih =>
    intro p hp
    rw [Function.iterate_succ_apply'] at hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact ih p hp
    · obtain ⟨z, -, hz⟩ := Finset.mem_biUnion.mp hp
      exact hP _ p hz

lemma filter_spec (d x : ℕ) : ∀ p ∈ x.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ d),
    p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d := by
  intro p hp
  obtain ⟨hpf, hp2, hpd⟩ := Finset.mem_filter.mp hp
  exact ⟨Nat.prime_of_mem_primeFactors hpf, hp2, hpd⟩

lemma sub_prod {u h d : ℕ} {S T : Finset ℕ} (hS : S ⊆ T) (hpos : ∀ z ∈ T, 0 < z)
    (bal : u * (∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T, z)) :
    u * (∏ z ∈ S, (1+z)) ≤ 2^h*d*(∏ z ∈ S, z) := by
  have e1 : (∏ z ∈ T \ S, (1+z)) * (∏ z ∈ S, (1+z)) = ∏ z ∈ T, (1+z) := Finset.prod_sdiff hS
  have e2 : (∏ z ∈ T \ S, z) * (∏ z ∈ S, z) = ∏ z ∈ T, z := Finset.prod_sdiff hS
  have hle : (∏ z ∈ T \ S, z) ≤ ∏ z ∈ T \ S, (1+z) :=
    Finset.prod_le_prod' (fun i _ => by omega)
  have hp : 0 < ∏ z ∈ T \ S, z :=
    Finset.prod_pos (fun z hz => hpos z (Finset.mem_sdiff.mp hz).1)
  apply Nat.le_of_mul_le_mul_right _ hp
  calc u * (∏ z ∈ S, (1+z)) * (∏ z ∈ T \ S, z)
      ≤ u * (∏ z ∈ S, (1+z)) * (∏ z ∈ T \ S, (1+z)) := Nat.mul_le_mul_left _ hle
    _ = u * (∏ z ∈ T, (1+z)) := by rw [← e1]; ring
    _ = 2^h*d*(∏ z ∈ T, z) := bal
    _ = 2^h*d*(∏ z ∈ S, z) * (∏ z ∈ T \ S, z) := by rw [← e2]; ring

lemma ratio_bound {a k d A B : ℕ} (hk : k ≤ a) (hA : 0 < A)
    (h : (2^a+1) * A ≤ 2^(a+1-k)*d*B) : A * 2^k < 2 * B * d := by
  have e : 2^(a+1-k) * 2^k = 2 * 2^a := by
    rw [← pow_add, show a+1-k+k = a+1 by omega, pow_succ]; ring
  have h2 : (2^a+1) * A * 2^k ≤ 2^(a+1-k)*d*B * 2^k := Nat.mul_le_mul_right _ h
  have h3 : 2^(a+1-k)*d*B * 2^k = (2 * B * d) * 2^a := by
    calc 2^(a+1-k)*d*B * 2^k = (2^(a+1-k) * 2^k) * (d * B) := by ring
      _ = (2 * 2^a) * (d * B) := by rw [e]
      _ = (2 * B * d) * 2^a := by ring
  have hk0 : 0 < 2^k := by positivity
  have h4 : (A * 2^k) * 2^a < (2^a+1) * A * 2^k := by
    have : (2^a+1) * A * 2^k = (A * 2^k) * 2^a + A * 2^k := by ring
    rw [this]; have : 0 < A * 2^k := Nat.mul_pos hA hk0; omega
  have h5 : (A * 2^k) * 2^a < (2 * B * d) * 2^a := by
    calc (A * 2^k) * 2^a < (2^a+1) * A * 2^k := h4
      _ ≤ 2^(a+1-k)*d*B * 2^k := h2
      _ = (2 * B * d) * 2^a := h3
  exact Nat.lt_of_mul_lt_mul_right h5

lemma pow_mod_period {m c : ℕ} (hc : 2^c % m = 1) (a : ℕ) : 2^a % m = 2^(a % c) % m := by
  conv_lhs => rw [← Nat.div_add_mod a c, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, hc, one_pow, ← Nat.mul_mod, one_mul]

lemma flow' {u h d : ℕ} {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d)
    (bal : u * (∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T, z))
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpd : ¬ p ∣ d) :
    p ∈ T ↔ p ∣ u ∨ ∃ z ∈ T, p < z ∧ p ∣ 1+z :=
  OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2.flow (fun z hz => ⟨(ht z hz).1, (ht z hz).2.1⟩)
    bal hp hp2 hpd

lemma mem_of_dvd_u {u h d : ℕ} {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d)
    (bal : u * (∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T, z)) (hodd : u % 2 = 1) (hcop : u.Coprime d)
    {w : ℕ} (hw : w.Prime) (hwu : w ∣ u) : w ∈ T := by
  have hw2 : w ≠ 2 := by rintro rfl; omega
  have hwd : ¬ w ∣ d := fun hh => by
    have hg := Nat.dvd_gcd hwu hh
    rw [hcop.gcd_eq_one] at hg
    exact hw.one_lt.ne' (Nat.dvd_one.mp hg)
  exact (flow' ht bal hw hw2 hwd).mpr (Or.inl hwu)

lemma exists_two_mod3 {u h d : ℕ} {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d)
    (bal : u * (∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T, z)) (hodd : u % 2 = 1) (hcop : u.Coprime d)
    (hu : u % 3 = 2) : ∃ w ∈ T, w % 3 = 2 := by
  obtain ⟨w, hw, hwu, hw3⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052.exists_prime_mod3 u hu
  exact ⟨w, mem_of_dvd_u ht bal hodd hcop hw hwu, hw3⟩

lemma three_mem {u h d : ℕ} {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d)
    (bal : u * (∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T, z)) (hodd : u % 2 = 1) (hcop : u.Coprime d)
    (hu : u % 3 = 0 ∨ u % 3 = 2) (h3 : ¬ 3 ∣ d) : 3 ∈ T := by
  rcases hu with hu | hu
  · exact (flow' ht bal Nat.prime_three (by decide) h3).mpr (Or.inl (Nat.dvd_of_mod_eq_zero hu))
  · obtain ⟨w, hwT, hw3⟩ := exists_two_mod3 ht bal hodd hcop hu
    have hw2 : w ≠ 2 := (ht w hwT).2.1
    exact (flow' ht bal Nat.prime_three (by decide) h3).mpr (Or.inr ⟨w, hwT, by omega, by omega⟩)

lemma nine_obstruction {u h d : ℕ} {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d)
    (bal : u * (∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T, z)) (h3 : ¬ 3 ∣ d)
    (hsq : 3^2 ∣ u * (∏ z ∈ T, (1+z))) : False :=
  h3 (OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2.square_obstruction (fun x hx => (ht x hx).1)
    Nat.prime_three (by decide) bal hsq)

lemma none_two_mod3 {u h d : ℕ} {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d)
    (bal : u * (∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T, z)) (h3 : ¬ 3 ∣ d) (hu : 3 ∣ u)
    {z : ℕ} (hz : z ∈ T) (hz3 : z % 3 = 2) : False := by
  apply nine_obstruction ht bal h3
  have h1 : 3 ∣ 1 + z := by omega
  have h2 : (1 + z) ∣ ∏ x ∈ T, (1+x) := Finset.dvd_prod_of_mem (fun x => 1+x) hz
  rw [pow_two]
  exact Nat.mul_dvd_mul hu (h1.trans h2)

lemma uniq_two_mod3 {u h d : ℕ} {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d)
    (bal : u * (∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T, z)) (h3 : ¬ 3 ∣ d)
    {z z' : ℕ} (hz : z ∈ T) (hz3 : z % 3 = 2) (hz' : z' ∈ T) (hz3' : z' % 3 = 2) : z = z' := by
  by_contra hne
  apply nine_obstruction ht bal h3
  have hsub : ({z, z'} : Finset ℕ) ⊆ T := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hz
    · rw [Finset.mem_singleton.mp hx]; exact hz'
  have h2 : (∏ x ∈ ({z, z'} : Finset ℕ), (1+x)) ∣ ∏ x ∈ T, (1+x) :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  rw [Finset.prod_pair hne] at h2
  have h1 : 3 * 3 ∣ (1 + z) * (1 + z') := Nat.mul_dvd_mul (by omega) (by omega)
  rw [pow_two]
  exact (h1.trans h2).trans (dvd_mul_left _ _)

lemma card_two_mod3 {u h d : ℕ} {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d)
    (bal : u * (∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T, z)) (hodd : u % 2 = 1) (hcop : u.Coprime d)
    (h3 : ¬ 3 ∣ d) (a : ℕ) (hua : u % 3 = if a % 2 = 0 then 2 else 0) :
    (T.filter (fun z => z % 3 = 2)).card = (a + 1) % 2 := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · rw [ha, if_pos rfl] at hua
    obtain ⟨w, hwT, hw3⟩ := exists_two_mod3 ht bal hodd hcop hua
    rw [show (a + 1) % 2 = 1 by omega]
    apply Finset.card_eq_one.mpr
    refine ⟨w, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hwT, hw3⟩, ?_⟩⟩
    intro z hz
    obtain ⟨hzT, hz3⟩ := Finset.mem_filter.mp hz
    exact uniq_two_mod3 ht bal h3 hzT hz3 hwT hw3
  · rw [ha, if_neg (by decide)] at hua
    rw [show (a + 1) % 2 = 0 by omega, Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨hzT, hz3⟩ := Finset.mem_filter.mp hz
    exact none_two_mod3 ht bal h3 (Nat.dvd_of_mod_eq_zero hua) hzT hz3

lemma u_mod3 (a : ℕ) : (2^a+1) % 3 = if a % 2 = 0 then 2 else 0 := by
  have h := pow_mod_period (m := 3) (c := 2) (by norm_num) a
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · rw [ha] at h; rw [if_pos ha]; norm_num at h; omega
  · rw [ha] at h; rw [if_neg (by omega)]; norm_num at h; omega

lemma u_odd {a : ℕ} (ha : a ≠ 0) : (2^a+1) % 2 = 1 := by
  have : 2 ∣ 2^a := dvd_pow_self 2 ha
  omega

lemma bound3 {a k d : ℕ} {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d)
    (bal : (2^a+1) * (∏ z ∈ T, (1+z)) = 2^(a+1-k)*d*(∏ z ∈ T, z)) (hk : k ≤ a)
    (h3 : 3 ∈ T) : 2^(k+1) < 3*d := by
  have hb := sub_prod (Finset.singleton_subset_iff.mpr h3) (fun z hz => (ht z hz).1.pos) bal
  rw [Finset.prod_singleton, Finset.prod_singleton] at hb
  have := ratio_bound (d := d) (A := 4) (B := 3) hk (by norm_num) (by linarith)
  rw [pow_succ]
  omega

lemma bound5 {a k d : ℕ} {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d)
    (bal : (2^a+1) * (∏ z ∈ T, (1+z)) = 2^(a+1-k)*d*(∏ z ∈ T, z)) (hk : k ≤ a)
    (h5 : 5 ∈ T) : 3 * 2^k < 5*d := by
  have hb := sub_prod (Finset.singleton_subset_iff.mpr h5) (fun z hz => (ht z hz).1.pos) bal
  rw [Finset.prod_singleton, Finset.prod_singleton] at hb
  have := ratio_bound (d := d) (A := 6) (B := 5) hk (by norm_num) (by linarith)
  omega

lemma bound35 {a k d : ℕ} {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d)
    (bal : (2^a+1) * (∏ z ∈ T, (1+z)) = 2^(a+1-k)*d*(∏ z ∈ T, z)) (hk : k ≤ a)
    (h3 : 3 ∈ T) (h5 : 5 ∈ T) : 2^(k+2) < 5*d := by
  have hsub : ({3, 5} : Finset ℕ) ⊆ T := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h3
    · rw [Finset.mem_singleton.mp hx]; exact h5
  have hb := sub_prod hsub (fun z hz => (ht z hz).1.pos) bal
  have h35 : (3:ℕ) ≠ 5 := by norm_num
  rw [Finset.prod_pair h35, Finset.prod_pair h35] at hb
  have := ratio_bound (d := d) (A := 24) (B := 15) hk (by norm_num) (by linarith)
  have hp : 2^(k+2) = 4 * 2^k := by ring
  omega

lemma five_dvd {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 2^a+1 := by
  have h := pow_mod_period (m := 5) (c := 4) (by norm_num) a
  rw [ha] at h
  norm_num at h
  omega

lemma count_two_mod3_le {u h e : ℕ} {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ 3^e)
    (he : 1 ≤ e) (bal : u * (∏ z ∈ T, (1+z)) = 2^h*3^e*(∏ z ∈ T, z)) :
    (T.filter (fun z => z % 3 = 2)).card ≤ e := by
  have h1 : 3 ^ (T.filter (fun z => z % 3 = 2)).card ∣ ∏ z ∈ T.filter (fun z => z % 3 = 2), (1+z) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun z hz => by
      show 3 ∣ 1 + z
      have := (Finset.mem_filter.mp hz).2
      omega)
  have h2 : (∏ z ∈ T.filter (fun z => z % 3 = 2), (1+z)) ∣ ∏ z ∈ T, (1+z) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have h3 : 3 ^ (T.filter (fun z => z % 3 = 2)).card ∣ 3^e * (2^h * ∏ z ∈ T, z) := by
    have hre : 3^e * (2^h * ∏ z ∈ T, z) = u * (∏ z ∈ T, (1+z)) := by rw [bal]; ring
    rw [hre]
    exact (h1.trans h2).trans (dvd_mul_left _ _)
  have hcop : Nat.Coprime (3 ^ (T.filter (fun z => z % 3 = 2)).card) (2^h * ∏ z ∈ T, z) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.pow_right h ((Nat.coprime_primes Nat.prime_three Nat.prime_two).mpr (by decide))
    · apply Nat.Coprime.prod_right
      intro z hz
      apply (Nat.coprime_primes Nat.prime_three (ht z hz).1).mpr
      intro h3z
      exact (ht z hz).2.2 (by rw [← h3z]; exact dvd_pow_self 3 (by omega))
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp (hcop.dvd_of_dvd_mul_right h3)

lemma forbid_classes {a h d : ℕ} {T : Finset ℕ}
    (ht : ∀ x ∈ T, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ d) (hd : d ≠ 0) (hone : d.primeFactors.card = 1)
    (hc : (2^a+1).Coprime d)
    (bal : (2^a+1)*(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T, z)) :
    ∀ b ∈ ({42,72,74,78} : Finset ℕ), ¬ (b ∣ a ∧ Odd (a / b)) := by
  rintro b hb ⟨hba, hodd⟩
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hone
  have seed : 2^b+1 ∣ 2^a+1 := by
    have ha : a = b * (a / b) := (Nat.mul_div_cancel' hba).symm
    rw [ha, pow_mul]
    simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow (2^b) 1
  have force (s p : ℕ) (hs : s.Prime) (hs2 : s ≠ 2) (hsb : s ∣ 2^b+1)
      (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p^2 ∣ 1+s) : p = r := by
    have hsu := hsb.trans seed
    have hsd : ¬s ∣ d := fun hh => by
      have hg := Nat.dvd_gcd hsu hh
      rw [hc.gcd_eq_one] at hg
      exact hs.one_lt.ne' (Nat.dvd_one.mp hg)
    have hpd := (OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2.forced_pair
      (fun x hx => ⟨(ht x hx).1, (ht x hx).2.1⟩) bal hs hs2 hsu hp hp2 hpq).resolve_left hsd
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd⟩
    rw [hr] at hmem
    exact Finset.mem_singleton.mp hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · have := force 14449 5 (by norm_num) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide)
    have := force 14449 17 (by norm_num) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide)
    omega
  · have := force 97 7 (by norm_num) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide)
    have := force 577 17 (by norm_num) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide)
    omega
  · have := force 149 5 (by norm_num) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide)
    have := force 593 3 (by norm_num) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide)
    omega
  · have := force 53 3 (by norm_num) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide)
    have := force 1249 5 (by norm_num) (by decide) (by decide +kernel) (by norm_num) (by decide) (by decide)
    omega

lemma mod_dvd {a m c b : ℕ} (hc : 2^c % m = 1) (hb : a % c = b) (hm : (2^b + 1) % m = 0) :
    m ∣ 2^a+1 := by
  have h := pow_mod_period hc a
  rw [hb] at h
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, h, ← Nat.add_mod]
  exact hm

lemma pair_dvd {T : Finset ℕ} {x y : ℕ} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y) :
    (1+x)*(1+y) ∣ ∏ z ∈ T, (1+z) := by
  have hsub : ({x, y} : Finset ℕ) ⊆ T := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hx
    · rw [Finset.mem_singleton.mp hw]; exact hy
  have h2 := Finset.prod_dvd_prod_of_subset _ _ (fun z => 1+z) hsub
  rwa [Finset.prod_pair hxy] at h2

lemma kill_v2_two {a h d : ℕ} {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d)
    (bal : (2^a+1) * (∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T, z)) (hcop : (2^a+1).Coprime d)
    (h3 : ¬ 3 ∣ d) (ha : a % 8 = 4) : False := by
  have h17 : 17 ∣ 2^a+1 := mod_dvd (c := 8) (by norm_num) ha (by norm_num)
  have hT := mem_of_dvd_u ht bal (u_odd (by omega)) hcop (by norm_num) h17
  apply nine_obstruction ht bal h3
  exact (show 3^2 ∣ 1 + 17 by norm_num).trans
    ((Finset.dvd_prod_of_mem (fun x => 1+x) hT).trans (dvd_mul_left _ _))

lemma kill_v2_four {a h d : ℕ} {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d)
    (bal : (2^a+1) * (∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T, z)) (hcop : (2^a+1).Coprime d)
    (h3 : ¬ 3 ∣ d) (ha : a % 32 = 16) : False := by
  have h17 : 65537 ∣ 2^a+1 := mod_dvd (c := 32) (by norm_num) ha (by norm_num)
  have hT := mem_of_dvd_u ht bal (u_odd (by omega)) hcop (by norm_num) h17
  apply nine_obstruction ht bal h3
  exact (show 3^2 ∣ 1 + 65537 by norm_num).trans
    ((Finset.dvd_prod_of_mem (fun x => 1+x) hT).trans (dvd_mul_left _ _))

lemma kill_v2_three {a h d : ℕ} {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d)
    (bal : (2^a+1) * (∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T, z)) (hcop : (2^a+1).Coprime d)
    (h3 : ¬ 3 ∣ d) (ha : a % 16 = 8) : 11 ∣ d ∨ 43 ∣ d := by
  by_contra hn
  push_neg at hn
  have h257 : 257 ∣ 2^a+1 := mod_dvd (c := 16) (by norm_num) ha (by norm_num)
  have hT := mem_of_dvd_u ht bal (u_odd (by omega)) hcop (by norm_num) h257
  have h43 : 43 ∈ T := (flow' ht bal (by norm_num) (by decide) hn.2).mpr
    (Or.inr ⟨257, hT, by norm_num, by norm_num⟩)
  have h11 : 11 ∈ T := (flow' ht bal (by norm_num) (by decide) hn.1).mpr
    (Or.inr ⟨43, h43, by norm_num, by norm_num⟩)
  apply nine_obstruction ht bal h3
  exact (show 3^2 ∣ (1 + 257) * (1 + 11) by norm_num).trans
    ((pair_dvd hT h11 (by norm_num)).trans (dvd_mul_left _ _))

lemma kill_v2_five {a h d : ℕ} {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d)
    (bal : (2^a+1) * (∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T, z)) (hcop : (2^a+1).Coprime d)
    (h3 : ¬ 3 ∣ d) (ha : a % 64 = 32) : 107 ∣ d := by
  by_contra hn
  have h641 : 641 ∣ 2^a+1 := mod_dvd (c := 64) (by norm_num) ha (by norm_num)
  have hT := mem_of_dvd_u ht bal (u_odd (by omega)) hcop (by norm_num) h641
  have h107 : 107 ∈ T := (flow' ht bal (by norm_num) (by decide) hn).mpr
    (Or.inr ⟨641, hT, by norm_num, by norm_num⟩)
  apply nine_obstruction ht bal h3
  exact (show 3^2 ∣ 1 + 107 by norm_num).trans
    ((Finset.dvd_prod_of_mem (fun x => 1+x) h107).trans (dvd_mul_left _ _))

lemma bound_6_12 {a k d : ℕ} {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d)
    (bal : (2^a+1) * (∏ z ∈ T, (1+z)) = 2^(a+1-k)*d*(∏ z ∈ T, z)) (hk : k ≤ a)
    (hcop : (2^a+1).Coprime d) (h3T : 3 ∈ T) (ha : a % 12 = 6) :
    7 ∣ d ∨ 2 ^ (k + 6) < 65 * d := by
  by_cases h7 : 7 ∣ d
  · exact Or.inl h7
  right
  have hodd := u_odd (a := a) (by omega)
  have h5 := mem_of_dvd_u ht bal hodd hcop Nat.prime_five (five_dvd (by omega))
  have h13 := mem_of_dvd_u ht bal hodd hcop (by norm_num)
    (mod_dvd (c := 12) (by norm_num) ha (by norm_num) : 13 ∣ 2^a+1)
  have h7T : 7 ∈ T := (flow' ht bal (by norm_num) (by decide) h7).mpr
    (Or.inr ⟨13, h13, by norm_num, by norm_num⟩)
  have hsub : ({3, 5, 7, 13} : Finset ℕ) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hb := sub_prod hsub (fun z hz => (ht z hz).1.pos) bal
  have e1 : ∏ z ∈ ({3, 5, 7, 13} : Finset ℕ), (1+z) = 2688 := by decide +kernel
  have e2 : ∏ z ∈ ({3, 5, 7, 13} : Finset ℕ), z = 1365 := by decide +kernel
  rw [e1, e2] at hb
  have := ratio_bound (A := 2688) (B := 1365) hk (by norm_num) hb
  have hp : 2^(k+6) = 64 * 2^k := by ring
  omega

lemma bound_6_12_three {a k e : ℕ} {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ 3^e)
    (bal : (2^a+1) * (∏ z ∈ T, (1+z)) = 2^(a+1-k)*3^e*(∏ z ∈ T, z)) (hk : k ≤ a)
    (hcop : (2^a+1).Coprime (3^e)) (ha : a % 12 = 6) :
    48 * 2 ^ k < 65 * 3 ^ e := by
  have hodd := u_odd (a := a) (by omega)
  have h7 : ¬ 7 ∣ 3^e := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_three).mp
      ((by norm_num : Nat.Prime 7).dvd_of_dvd_pow h)
    omega
  have h5 := mem_of_dvd_u ht bal hodd hcop Nat.prime_five (five_dvd (by omega))
  have h13 := mem_of_dvd_u ht bal hodd hcop (by norm_num)
    (mod_dvd (c := 12) (by norm_num) ha (by norm_num) : 13 ∣ 2^a+1)
  have h7T : 7 ∈ T := (flow' ht bal (by norm_num) (by decide) h7).mpr
    (Or.inr ⟨13, h13, by norm_num, by norm_num⟩)
  have hsub : ({5, 7, 13} : Finset ℕ) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hb := sub_prod hsub (fun z hz => (ht z hz).1.pos) bal
  have e1 : ∏ z ∈ ({5, 7, 13} : Finset ℕ), (1+z) = 672 := by decide +kernel
  have e2 : ∏ z ∈ ({5, 7, 13} : Finset ℕ), z = 455 := by decide +kernel
  rw [e1, e2] at hb
  have := ratio_bound (A := 672) (B := 455) hk (by norm_num) hb
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2.H1 := by
  intro h1 h2 d k hd hgt hlt h2d hcard hres
  by_cases h3 : 3 ∣ d
  · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
    have h3mem : 3 ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, by omega⟩
    have hr3 : r = 3 := by
      rw [hr] at h3mem
      exact (Finset.mem_singleton.mp h3mem).symm
    have hdeq : d = 3 ^ d.primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun {p} hp hpd => by
        have hm : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
        rw [hr, hr3] at hm
        exact Finset.mem_singleton.mp hm)
    obtain ⟨e, rfl⟩ : ∃ e, d = 3 ^ e := ⟨_, hdeq⟩
    have he : 2 ≤ e := by
      by_contra hlt2
      have he1 : e = 0 ∨ e = 1 := by omega
      rcases he1 with rfl | rfl
      · simp at hgt
      · have hk : k = 2 := by
          rcases k with _ | _ | _ | k
          · simp at hlt
          · simp at hlt
          · rfl
          · have := Nat.one_le_two_pow (n := k)
            simp only [pow_succ, pow_one] at h2d
            omega
        subst hk
        apply hres
        exact ⟨{3}, Finset.singleton_subset_iff.mpr
          (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, by norm_num, by norm_num⟩), by norm_num⟩
    apply (h1 e k he hlt h2d).subset
    intro a ha
    obtain ⟨ha5, h24, hcop, hsq, hbal⟩ := ha
    have hk : k ≤ a := (le_max_right 5 k).trans ha5
    have ha0 : a ≠ 0 := by have := (le_max_left 5 k).trans ha5; omega
    have ht := iter_spec (filter_spec (3^e)) (2^a+1) a
    have hodd := u_odd ha0
    have hmod3 := u_mod3 a
    have heven : a % 2 = 0 := by
      by_contra hne
      rw [if_neg hne] at hmod3
      have h3u : 3 ∣ 2^a+1 := Nat.dvd_of_mod_eq_zero hmod3
      have h3d : 3 ∣ 3^e := dvd_pow_self 3 (by omega)
      have hg := Nat.dvd_gcd h3u h3d
      rw [hcop.gcd_eq_one] at hg
      omega
    refine ⟨ha5, h24, heven, ?_, ?_, ?_, ?_, ?_, hcop, hsq, hbal⟩
    · intro ha4
      exact bound5 ht hbal hk (mem_of_dvd_u ht hbal hodd hcop Nat.prime_five (five_dvd ha4))
    · intro ha12
      exact bound_6_12_three ht hbal hk hcop ha12
    · exact forbid_classes ht (by positivity) hcard hcop hbal
    · rw [if_pos heven] at hmod3
      obtain ⟨w, hwT, hw3⟩ := exists_two_mod3 ht hbal hodd hcop hmod3
      exact Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨w, Finset.mem_filter.mpr ⟨hwT, hw3⟩⟩)
    · exact count_two_mod3_le ht (by omega) hbal
  · have key : ∀ a ∈ {a : ℕ | let u := 2^a+1
        let P := fun x : ℕ => x.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ d)
        let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
        let T := step^[a] (P u)
        max 5 k ≤ a ∧ a%24 ≠ 12 ∧ u.Coprime d ∧ Squarefree u ∧
        u*(∏ z ∈ T, (1+z)) = 2^(a+1-k)*d*(∏ z ∈ T, z)}, 2 ^ (k + 1) < 3 * d := by
      intro a ha
      obtain ⟨ha5, h24, hcop, hsq, hbal⟩ := ha
      have hk : k ≤ a := (le_max_right 5 k).trans ha5
      have ha0 : a ≠ 0 := by have := (le_max_left 5 k).trans ha5; omega
      have ht := iter_spec (filter_spec d) (2^a+1) a
      have hodd := u_odd ha0
      have hmod3 := u_mod3 a
      have hu3 : (2^a+1) % 3 = 0 ∨ (2^a+1) % 3 = 2 := by split_ifs at hmod3 <;> omega
      exact bound3 ht hbal hk (three_mem ht hbal hodd hcop hu3 h3)
    by_cases hk3 : 2 ^ (k + 1) < 3 * d
    · apply (h2 d k hd hgt hlt h2d hcard h3 hk3 hres).subset
      intro a ha
      obtain ⟨ha5, h24, hcop, hsq, hbal⟩ := ha
      have hk : k ≤ a := (le_max_right 5 k).trans ha5
      have ha0 : a ≠ 0 := by have := (le_max_left 5 k).trans ha5; omega
      have ht := iter_spec (filter_spec d) (2^a+1) a
      have hodd := u_odd ha0
      have hmod3 := u_mod3 a
      have hu3 : (2^a+1) % 3 = 0 ∨ (2^a+1) % 3 = 2 := by split_ifs at hmod3 <;> omega
      have h3T := three_mem ht hbal hodd hcop hu3 h3
      refine ⟨ha5, ?_, fun h => kill_v2_two ht hbal hcop h3 h, fun h => kill_v2_four ht hbal hcop h3 h,
        fun h => kill_v2_three ht hbal hcop h3 h, fun h => kill_v2_five ht hbal hcop h3 h, ?_,
        fun h => bound_6_12 ht hbal hk hcop h3T h, forbid_classes ht (by omega) hcard hcop hbal,
        h3T, card_two_mod3 ht hbal hodd hcop h3 a hmod3, hcop, hsq, hbal⟩
      · intro hao
        rw [if_neg (by omega)] at hmod3
        have h9 := pow_mod_period (m := 9) (c := 6) (by norm_num) a
        have hcases : a % 6 = 1 ∨ a % 6 = 3 ∨ a % 6 = 5 := by omega
        rcases hcases with h | h | h
        · exact h
        · exfalso
          rw [h] at h9
          norm_num at h9
          have h9u : 3 * 3 ∣ 2^a+1 := by omega
          exact (Nat.squarefree_iff_prime_squarefree.mp hsq 3 Nat.prime_three) h9u
        · exfalso
          rw [h] at h9
          norm_num at h9
          have hq : ((2^a+1)/3) % 3 = 2 := by omega
          obtain ⟨w, hw, hwq, hw3⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052.exists_prime_mod3 _ hq
          have hwu : w ∣ 2^a+1 := hwq.trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero hmod3))
          exact none_two_mod3 ht hbal h3 (Nat.dvd_of_mod_eq_zero hmod3)
            (mem_of_dvd_u ht hbal hodd hcop hw hwu) hw3
      · intro ha4
        exact bound35 ht hbal hk h3T (mem_of_dvd_u ht hbal hodd hcop Nat.prime_five (five_dvd ha4))
    · apply Set.Finite.subset (Set.finite_empty)
      intro a ha
      exact absurd (key a ha) hk3

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R1
