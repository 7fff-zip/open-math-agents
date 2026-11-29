import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1
import Mathlib

/- The phase a=832 mod 1664 forces r=137089 and the exact three-prime
repeated kernel. The off-phase case and this single kernel remain open.
Seed forcing is from the registered ancestor (#48008). Component and
binary Lucas helpers reuse the merged F7 reductions. The prior general
decomposition is #55987; its 237-phase companion omits phase 832. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1_H2_R2

open Erdos1052 OMA.R_Erdos1052_erdos_1052_R1
/- Binary Lucas helpers and component rules reuse the merged F7 source.
   The phase-832 kernel classification below is the new claim under test. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma odd_multiple_factor {b d m : ℕ} (hd : m % (2 * d) = d) :
    b ^ d + 1 ∣ b ^ m + 1 := by
  have he : m = d * (2 * (m / (2 * d)) + 1) := by
    have hr := Nat.div_add_mod m (2 * d)
    rw [hd] at hr
    linarith
  have hf := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 (show Odd (2 * (m / (2*d)) + 1) from ⟨_, rfl⟩)
  rwa [one_pow, ← pow_mul, ← he] at hf

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma component_divisor {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : d.Coprime 2)
    (h : d ∣ p ^ n.factorization p + 1) : d ∣ n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  apply hd.dvd_of_dvd_mul_left
  rw [← hs]
  exact (show d ∣ 1 + p ^ n.factorization p by simpa [add_comm] using h).trans
    (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma required_divisor {n p d q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Coprime 2)
    (hqd : q ∣ p ^ d + 1) (he : n.factorization p % (2*d) = d) : q ∣ n :=
  component_divisor hn hp hpn hq (hqd.trans (odd_multiple_factor he))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma lucas_certificate {p a : ℕ} (factors : List (ℕ × ℕ))
    (hf : (factors.map (fun f => f.1 ^ f.2)).prod = p-1)
    (hprime : ∀ f ∈ factors, Nat.Prime f.1)
    (hfull : (a : ZMod p) ^ (p-1) = 1)
    (hpart : ∀ f ∈ factors, (a : ZMod p) ^ ((p-1)/f.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) hfull
  intro q hq hqd
  rw [← hf] at hqd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
  obtain ⟨f,hf',rfl⟩ := List.mem_map.mp hx
  have heq := (Nat.prime_dvd_prime_iff_eq hq (hprime f hf')).mp (hq.dvd_of_dvd_pow hqx)
  rw [heq]
  exact hpart f hf'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma next_prime {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hs : ¬ p^2 ∣ n)
    (hq : q.Coprime 2) (hdiv : q ∣ p+1) : q ∣ n := by
  have hn0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have hpos := hp.factorization_pos_of_dvd hn0 hpn
  have hlt := mt (hp.pow_dvd_iff_le_factorization hn0).mpr hs
  have he : n.factorization p = 1 := by omega
  exact component_divisor hn hp hpn hq (by simpa only [he, pow_one] using hdiv)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem zmod_pow_foldl {m a : ℕ} : ∀ (bits : List Bool) (acc e : ℕ),
    (a : ZMod m) ^ e = (acc : ZMod m) →
    (a : ZMod m) ^ (bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) e) =
      ((bits.foldl (fun x b => if b then (x * x % m) * a % m else x * x % m) acc : ℕ) : ZMod m)
  | [], _, _, h => h
  | false :: bs, acc, e, h => by
    simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
    refine zmod_pow_foldl bs (acc * acc % m) (2 * e) ?_
    rw [show 2 * e = e + e by omega, pow_add, h, ZMod.natCast_mod, Nat.cast_mul]
  | true :: bs, acc, e, h => by
    simp only [List.foldl_cons, ↓reduceIte]
    refine zmod_pow_foldl bs ((acc * acc % m) * a % m) (2 * e + 1) ?_
    rw [show 2 * e + 1 = e + e + 1 by omega, pow_succ, pow_add, h]
    simp only [ZMod.natCast_mod, Nat.cast_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := fun h' =>
  h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using h'))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem zmod_pow_val_bits {p a e r : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) 0 = e)
    (hr : bits.foldl (fun x b => if b then (x * x % p) * a % p else x * x % p) 1 = r) :
    (a : ZMod p) ^ e = ((r : ℕ) : ZMod p) := by
  have h := zmod_pow_foldl (m := p) (a := a) bits 1 0 (by simp)
  rw [he, hr] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem zmod_pow_one_bits {p a e : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) 0 = e)
    (hr : bits.foldl (fun x b => if b then (x * x % p) * a % p else x * x % p) 1 = 1) :
    (a : ZMod p) ^ e = 1 := by
  simpa using zmod_pow_val_bits (p := p) (a := a) (e := e) (r := 1) bits he hr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem zmod_pow_ne_one_bits {p a e : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x b => if b then 2 * x + 1 else 2 * x) 0 = e)
    (hr : bits.foldl (fun x b => if b then (x * x % p) * a % p else x * x % p) 1 % p ≠ 1 % p) :
    (a : ZMod p) ^ e ≠ 1 := by
  have h := zmod_pow_foldl (m := p) (a := a) bits 1 0 (by simp)
  rw [he] at h
  rw [h]
  exact zmod_ne_one hr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma prime_67280421310721 : Nat.Prime 67280421310721 := by
  apply lucas_certificate (a:=3) [(2,8), (5,1), (47,1), (373,1), (2998279,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (3 : ZMod 67280421310721) ^ 67280421310720 = 1
    exact zmod_pow_one_bits (p:=67280421310721) (a:=3) (e:=67280421310720)
      [true, true, true, true, false, true, false, false, true, true, false, false, false, false, true, true, true, true, false, false, false, true, true, false, false, true, true, true, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false] (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl
    · change (3 : ZMod 67280421310721) ^ 33640210655360 ≠ 1
      exact zmod_pow_ne_one_bits (p:=67280421310721) (a:=3) (e:=33640210655360)
        [true, true, true, true, false, true, false, false, true, true, false, false, false, false, true, true, true, true, false, false, false, true, true, false, false, true, true, true, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false] (by decide) (by decide)
    · change (3 : ZMod 67280421310721) ^ 13456084262144 ≠ 1
      exact zmod_pow_ne_one_bits (p:=67280421310721) (a:=3) (e:=13456084262144)
        [true, true, false, false, false, false, true, true, true, true, false, false, true, true, true, true, true, true, false, true, false, false, false, true, true, true, true, true, false, true, false, true, true, true, false, true, false, false, false, false, false, false, false, false] (by decide) (by decide)
    · change (3 : ZMod 67280421310721) ^ 1431498325760 ≠ 1
      exact zmod_pow_ne_one_bits (p:=67280421310721) (a:=3) (e:=1431498325760)
        [true, false, true, false, false, true, true, false, true, false, true, false, false, true, false, true, true, true, true, true, true, false, false, true, false, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false] (by decide) (by decide)
    · change (3 : ZMod 67280421310721) ^ 180376464640 ≠ 1
      exact zmod_pow_ne_one_bits (p:=67280421310721) (a:=3) (e:=180376464640)
        [true, false, true, false, false, true, true, true, true, true, true, true, true, true, false, true, false, false, false, true, true, false, false, true, true, false, true, true, false, true, false, false, false, false, false, false, false, false] (by decide) (by decide)
    · change (3 : ZMod 67280421310721) ^ 22439680 ≠ 1
      exact zmod_pow_ne_one_bits (p:=67280421310721) (a:=3) (e:=22439680)
        [true, false, true, false, true, false, true, true, false, false, true, true, false, false, true, true, true, false, false, false, false, false, false, false, false] (by decide) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma phase_seed {a c : ℕ} (h : a%(2*c)=c) : 2^c+1 ∣ 2^a+1 := by
  have he : a=c*(2*(a/(2*c))+1) := by
    calc
      a = a%(2*c)+(2*c)*(a/(2*c)) := (Nat.mod_add_div ..).symm
      _ = _ := by rw [h]; ring
  have ho : Odd (2*(a/(2*c))+1) := ⟨a/(2*c),by ring⟩
  rw [he]
  simpa only [pow_mul,one_pow] using ho.nat_add_dvd_pow_add_pow (2^c) 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma phase64 {a : ℕ} (h : a%1664=832) : a%128=64 := by omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma member_budget {S : Finset ℕ} (adm : ∀ z ∈ S, S.card+3 ≤ z)
    (fat : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    {q : ℕ} (hq : q∈S) : 2101*S.card+6299 ≤ 4*q := by
  have den (z : ℕ) (hz : z∈S) : 0 < (z:ℚ)-2-(S.card:ℚ) := by
    have hh : (S.card:ℚ)+3 ≤ z := by exact_mod_cast adm z hz
    linarith
  have one (z : ℕ) (hz : z∈S) : 1 ≤ ((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)) := by
    apply (le_div_iff₀ (den z hz)).mpr
    have hc : (0:ℚ) ≤ S.card := Nat.cast_nonneg _
    linarith
  have single : ((q:ℚ)+1)/((q:ℚ)-2-(S.card:ℚ)) ≤
      ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) := by
    calc
      _ = ∏ z∈({q}:Finset ℕ), (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) := by simp
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le
        (Finset.singleton_subset_iff.mpr hq)
        (fun z hz => (by norm_num : (0:ℚ)≤1).trans (one z ((Finset.singleton_subset_iff.mpr hq) hz)))
        (fun z hz _ => one z hz)
  have upper := single.trans fat
  have linear := (div_le_iff₀ (den q hq)).mp upper
  have result : (2101:ℚ)*S.card+6299 ≤ 4*(q:ℚ) := by nlinarith
  exact_mod_cast result

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem phase_kernel {n r : ℕ} {S : Finset ℕ}
    (hn : IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (big : ∀ z∈S, 128≤z ∧ S.card+3≤z)
    (fat : ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (h5 : 5∣n) (h4 : 4∣padicValNat 2 n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (rlt : r<250100) (hr : r∈S) (hoff : ¬r∣2^(padicValNat 2 n)+1)
    (phase : padicValNat 2 n %1664=832) :
    r=137089 ∧ S=({137089,3329,67280421310721}:Finset ℕ) := by
  have ha : 0<padicValNat 2 n := by
    by_contra h
    have zero : padicValNat 2 n=0 := by omega
    simp only [zero,Nat.zero_mod] at phase
    contradiction
  have h64 := phase64 phase
  have qseed : 3329∣2^(padicValNat 2 n)+1 :=
    (by rw [←Nat.one_shiftLeft]; decide : 3329∣2^832+1).trans (phase_seed phase)
  have Qseed : 67280421310721∣2^(padicValNat 2 n)+1 :=
    (by decide : 67280421310721∣2^64+1).trans (phase_seed h64)
  have qS : 3329∈S :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1.NovemberThickFermat.seed_mem
      hn hS (fun z hz => (big z hz).1) h5 ha h4 3329 (by norm_num) (by decide) qseed
  have QS : 67280421310721∈S :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1.NovemberThickFermat.seed_mem
      hn hS (fun z hz => (big z hz).1) h5 ha h4 _ prime_67280421310721 (by decide) Qseed
  have rq : r≠3329 := by intro e; apply hoff; simpa only [e] using qseed
  have rQ : r≠67280421310721 := by intro e; apply hoff; simpa only [e] using Qseed
  have cardle : S.card≤3 := by
    have b := member_budget (fun z hz => (big z hz).2) fat qS
    clear * - b
    omega
  have sub : ({r,3329,67280421310721}:Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact hr
    · exact qS
    · exact QS
  have setcard : ({r,3329,67280421310721}:Finset ℕ).card=3 := by simp [rq,rQ]
  have seteq : S=({r,3329,67280421310721}:Finset ℕ) :=
    (Finset.eq_of_subset_of_card_le sub (by rw [setcard]; exact cardle)).symm
  have rne13709 : r≠13709 := by
    intro e
    have h := fat
    rw [seteq,e] at h
    norm_num at h
  have nsq {p : ℕ} (pp : p.Prime) (p2 : p≠2) (outside : p∉S) : ¬p^2∣n := by
    intro hd
    exact outside ((hS p).mpr ⟨pp,p2,hd⟩)
  have h2 : 2∣n := dvd_of_one_le_padicValNat ha
  have Pseed : 274177∣2^(padicValNat 2 n)+1 :=
    (by decide : 274177∣2^64+1).trans (phase_seed h64)
  have Pn : 274177∣n := component_divisor hn Nat.prime_two h2 (by decide)
    (by simpa only [Nat.factorization_def _ Nat.prime_two] using Pseed)
  have Pr : (274177:ℕ)≠r := ne_of_gt (rlt.trans_le (by decide : 250100≤274177))
  have Pout : 274177∉S := by simp [seteq,Pr]
  have r1n : 137089∣n := next_prime hn (by norm_num : Nat.Prime 274177) Pn
    (nsq (by norm_num) (by decide) Pout) (by decide) (by decide)
  have req : r=137089 := by
    by_contra hne
    have out1 : 137089∉S := by simp [seteq,Ne.symm hne]
    have h13709 : 13709∣n := next_prime hn (by norm_num : Nat.Prime 137089) r1n
      (nsq (by norm_num) (by decide) out1) (by decide) (by decide)
    have out2 : 13709∉S := by simp [seteq,Ne.symm rne13709]
    have h457 : 457∣n := next_prime hn (by norm_num : Nat.Prime 13709) h13709
      (nsq (by norm_num) (by decide) out2) (by decide) (by decide)
    have bad := small 457 (by norm_num) h457 (by decide)
    norm_num at bad
  exact ⟨req,by simpa only [req] using seteq⟩


/-- Uniform bound away from the classified phase. -/
def H1 : Prop :=
  ∀ r : ℕ, r < 250100 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 7 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    let D := n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧ r ∣ p^(n.factorization p % (r-1))+1
    (2 ≤ D.card ∧ D.card ≤ n.factorization r ∧ (∀ p ∈ D, ¬ r ∣ n.factorization p) ∧
      n.factorization r = ∑ p ∈ D, padicValNat r (p^(r-1)-1)) → let a := padicValNat 2 n
    ((2^a+1).primeFactors.filter (fun q => q%3=2)).card ≤ 6 →
    a%8192 ≠ 4096 → a%24800 ≠ 12400 → a%49280 ≠ 24640 → a%1664 ≠ 832 → a ≤ A

/-- Uniform bound in the one fixed repeated kernel. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 7 → 137089 ∈ S →
    (¬ 137089 ∣ 2 ^ padicValNat 2 n + 1) →
    let D := n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ 137089 ∧ 137089 ∣ p^(n.factorization p % (137089-1))+1
    (2 ≤ D.card ∧ D.card ≤ n.factorization 137089 ∧ (∀ p ∈ D, ¬ 137089 ∣ n.factorization p) ∧
      n.factorization 137089 = ∑ p ∈ D, padicValNat 137089 (p^(137089-1)-1)) → let a := padicValNat 2 n
    ((2^a+1).primeFactors.filter (fun q => q%3=2)).card ≤ 6 →
    a%8192 ≠ 4096 → a%24800 ≠ 12400 → a%49280 ≠ 24640 → a%1664 = 832 → S=({137089,3329,67280421310721}:Finset ℕ) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1.H2 := by
  intro hOff hOn r rlt
  obtain ⟨A,hA⟩ := hOff r rlt
  obtain ⟨B,hB⟩ := hOn
  refine ⟨max A B, ?_⟩
  intro n hn nonSquare S hS big fat h4 h3 h5 h7 h19 univ_prop h16 no32 h31 small h223 h991 h1783 h48 thick card hr hoff
  dsimp only
  intro donor seedcard no8192 no24800 no49280
  by_cases phase : padicValNat 2 n %1664=832
  · obtain ⟨req,kernel⟩ := phase_kernel hn hS big fat h5 h4 small rlt hr hoff phase
    subst r
    exact (hB n hn nonSquare S hS big fat h4 h3 h5 h7 h19 univ_prop h16 no32 h31 small h223 h991 h1783 h48 thick card hr hoff donor seedcard no8192 no24800 no49280 phase kernel).trans (Nat.le_max_right A B)
  · exact (hA n hn nonSquare S hS big fat h4 h3 h5 h7 h19 univ_prop h16 no32 h31 small h223 h991 h1783 h48 thick card hr hoff donor seedcard no8192 no24800 no49280 phase).trans (Nat.le_max_left A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1_H2_R2
