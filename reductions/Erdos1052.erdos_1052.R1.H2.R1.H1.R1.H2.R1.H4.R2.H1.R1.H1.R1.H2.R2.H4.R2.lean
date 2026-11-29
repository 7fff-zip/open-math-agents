import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2
import Mathlib

/-! # Binary roots in the fixed-companion balance
The first source equation alone forces the odd part of the binary exponent to have
no prime divisor below 241. When the odd part is prime the whole binary-root
abundancy tends to one. For a composite odd part we prove the same effective
estimate for each multiplicative-order class and exhibit nonempty classes at
all prime-power divisors.

Credit: @perturbedmuffin. @RGerhardt-Pressmind introduced the two exact
balances and treated the companion-index windows through 2000 in PR #62857.
@CBaquero (8cad6e7e7d) used Cunningham tables to reach 151 under a unitary
perfection hypothesis in a related branch. FactorDB supplied candidate
factors for the present sieve, verified by division and Lucas certificates.
The list-based Lucas criterion follows Asher Lanzone (ee294cc191).
The half-order argument follows @proxical and the finite product-loss induction
is due to @hkvst. All bounds below concern the raw first balance.
-/
-- uses note #330641

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H4_R2

/-- Every binary root has order 2a in the prime-index case. -/
def H1 : Prop :=
  ∀ (j e : ℕ) (V : Finset ℕ) (w : ℕ×ℕ), ∃ A : ℕ, ∀ (a : ℕ) (U : Finset ℕ),
    let d := (257^j).log2
    let R := U∪V
    a%16=8 → d≤a → 488≤a → 0<e → 1024∣e → j≤e →
    320≤j → Disjoint U V → 607∉R → 991∉R →
    1783∉R → 4111∈R → (7927∈R ∨ 8191∈R) →
    (∀r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
    j=1+∑r∈U,(r+1).factorization 257 → w∈({(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)} : Finset (ℕ×ℕ)) →
    (2^a+1)*2^w.1*(∏r∈U,(r+1))=2^(a-d)*257^j*w.2*(∏r∈U,r) →
    (257^e+1)*2^(26-w.1)*(∏r∈V,(r+1))=2^(d+1)*257^(e-j)*(33572107/w.2)*(∏r∈V,r) →
    let m := a/8
    let B := U.filter (fun r => r∣2^a+1)
    let L := (6*a+1).log2
    m.Prime → 241 ≤ m → (∀r∈B, orderOf (2:ZMod r)=2*a ∧ 6*a∣r-1) →
    B.card*L≤a → (6*L-1)*(∏r∈B,(r+1))≤6*L*(∏r∈B,r) → a≤A

/-- Composite indices have primitive roots at each prime power and effective abundance bounds at every order. -/
def H2 : Prop :=
  ∀ (j e : ℕ) (V : Finset ℕ) (w : ℕ×ℕ), ∃ A : ℕ, ∀ (a : ℕ) (U : Finset ℕ),
    let d := (257^j).log2
    let R := U∪V
    a%16=8 → d≤a → 488≤a → 0<e → 1024∣e → j≤e →
    320≤j → Disjoint U V → 607∉R → 991∉R →
    1783∉R → 4111∈R → (7927∈R ∨ 8191∈R) →
    (∀r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
    j=1+∑r∈U,(r+1).factorization 257 → w∈({(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)} : Finset (ℕ×ℕ)) →
    (2^a+1)*2^w.1*(∏r∈U,(r+1))=2^(a-d)*257^j*w.2*(∏r∈U,r) →
    (257^e+1)*2^(26-w.1)*(∏r∈V,(r+1))=2^(d+1)*257^(e-j)*(33572107/w.2)*(∏r∈V,r) →
    let m := a/8
    let B := U.filter (fun r => r∣2^a+1)
    ¬m.Prime → 464648≤a → (∀l, l.Prime → l∣m → 241≤l) →
    (∀r∈B, ∃ t, t∣m ∧ 241≤t ∧ orderOf (2:ZMod r)=16*t ∧ 48*t∣r-1 ∧ r∣2^(8*t)+1) →
    (∀l h, l.Prime → 0<h → l^h∣m → ∃r∈B, orderOf (2:ZMod r)=16*l^h) →
    (∀t, 0<t →
      let C := B.filter (fun r => orderOf (2:ZMod r)=16*t)
      let L := (48*t+1).log2
      C.card*L≤8*t ∧ (6*L-1)*(∏r∈C,(r+1))≤6*L*(∏r∈C,r)) → a≤A

open Finset Polynomial
private theorem prime_residue {m : ℕ} (hm : m % 3 = 2) :
    ∃ p, p.Prime ∧ p ∣ m ∧ p % 3 = 2 := by
  induction m using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p,hp,dvd_refl _,hm⟩
  | mul a b ia ib =>
    have h : a % 3 = 2 ∨ b % 3 = 2 := by
      rw [Nat.mul_mod] at hm
      by_contra! h
      have ha : a % 3 = 0 ∨ a % 3 = 1 := by omega
      have hb : b % 3 = 0 ∨ b % 3 = 1 := by omega
      rcases ha with ha|ha <;> rcases hb with hb|hb <;> simp_all
    rcases h with h|h
    · obtain ⟨p,hp,hpa,hp3⟩ := ia h
      exact ⟨p,hp,hpa.trans (dvd_mul_right ..),hp3⟩
    · obtain ⟨p,hp,hpb,hp3⟩ := ib h
      exact ⟨p,hp,hpb.trans (dvd_mul_left ..),hp3⟩

private theorem lucas {p : ℕ} (g : ZMod p) (L : List (ℕ × ℕ))
    (fac : p - 1 = (L.map (fun f => f.1 ^ f.2)).prod)
    (unit : g ^ (p - 1) = 1)
    (factors : ∀ f ∈ L, Nat.Prime f.1 ∧ g ^ ((p - 1) / f.1) ≠ 1) : Nat.Prime p := by
  apply lucas_primality p g unit
  intro q hq hd
  rw [fac] at hd
  obtain ⟨_, hm, hd⟩ := hq.prime.dvd_prod_iff.mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hprime, hpow⟩ := factors f hf
  rwa [(Nat.prime_dvd_prime_iff_eq hq hprime).mp (hq.dvd_of_dvd_pow hd)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc4278255361 : Nat.Prime 4278255361 := by
  apply lucas (23 : ZMod 4278255361) [(2,8),(3,1),(5,1),(17,1),(65537,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc2139127681 : Nat.Prime 2139127681 := by
  apply lucas (14 : ZMod 2139127681) [(2,7),(3,1),(5,1),(17,1),(65537,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc115903 : Nat.Prime 115903 := by
  apply lucas (3 : ZMod 115903) [(2,1),(3,2),(47,1),(137,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc22253377 : Nat.Prime 22253377 := by
  apply lucas (5 : ZMod 22253377) [(2,6),(3,1),(115903,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨pc115903,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc78919881726271091143763623681 : Nat.Prime 78919881726271091143763623681 := by
  apply lucas (47 : ZMod 78919881726271091143763623681) [(2,8),(3,2),(5,1),(7,1),(13,1),(17,1),(97,1),(193,1),(241,1),(673,1),(65537,1),(22253377,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨pc22253377,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc39459940863135545571881811841 : Nat.Prime 39459940863135545571881811841 := by
  apply lucas (23 : ZMod 39459940863135545571881811841) [(2,7),(3,2),(5,1),(7,1),(13,1),(17,1),(97,1),(193,1),(241,1),(673,1),(65537,1),(22253377,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨pc22253377,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc19729970431567772785940905921 : Nat.Prime 19729970431567772785940905921 := by
  apply lucas (22 : ZMod 19729970431567772785940905921) [(2,6),(3,2),(5,1),(7,1),(13,1),(17,1),(97,1),(193,1),(241,1),(673,1),(65537,1),(22253377,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨pc22253377,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc9864985215783886392970452961 : Nat.Prime 9864985215783886392970452961 := by
  apply lucas (22 : ZMod 9864985215783886392970452961) [(2,5),(3,2),(5,1),(7,1),(13,1),(17,1),(97,1),(193,1),(241,1),(673,1),(65537,1),(22253377,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨pc22253377,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc286297736737 : Nat.Prime 286297736737 := by
  apply lucas (7 : ZMod 286297736737) [(2,5),(3,1),(11,1),(79,2),(43441,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc2607359 : Nat.Prime 2607359 := by
  apply lucas (29 : ZMod 2607359) [(2,1),(13,1),(17,2),(347,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc15751691 : Nat.Prime 15751691 := by
  apply lucas (2 : ZMod 15751691) [(2,1),(5,1),(17,1),(92657,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc3508428556083287152033 : Nat.Prime 3508428556083287152033 := by
  apply lucas (5 : ZMod 3508428556083287152033) [(2,5),(3,1),(71,1),(83,1),(151,1),(2607359,1),(15751691,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨pc2607359,by reduce_mod_char; decide⟩
  · exact ⟨pc15751691,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc203617 : Nat.Prime 203617 := by
  apply lucas (13 : ZMod 203617) [(2,5),(3,2),(7,1),(101,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc1489441 : Nat.Prime 1489441 := by
  apply lucas (11 : ZMod 1489441) [(2,5),(3,1),(5,1),(29,1),(107,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc744721 : Nat.Prime 744721 := by
  apply lucas (33 : ZMod 744721) [(2,4),(3,1),(5,1),(29,1),(107,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc356299 : Nat.Prime 356299 := by
  apply lucas (2 : ZMod 356299) [(2,1),(3,1),(43,1),(1381,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc4443181 : Nat.Prime 4443181 := by
  apply lucas (10 : ZMod 4443181) [(2,2),(3,1),(5,1),(7,1),(71,1),(149,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc33137243899 : Nat.Prime 33137243899 := by
  apply lucas (2 : ZMod 33137243899) [(2,1),(3,1),(11,1),(113,1),(4443181,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨pc4443181,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc17547835073985096343806660481 : Nat.Prime 17547835073985096343806660481 := by
  apply lucas (11 : ZMod 17547835073985096343806660481) [(2,7),(3,2),(5,1),(109,1),(881,1),(2687,1),(356299,1),(33137243899,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨pc356299,by reduce_mod_char; decide⟩
  · exact ⟨pc33137243899,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc17504303 : Nat.Prime 17504303 := by
  apply lucas (5 : ZMod 17504303) [(2,1),(229,1),(38219,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc934309676929 : Nat.Prime 934309676929 := by
  apply lucas (11 : ZMod 934309676929) [(2,7),(3,1),(139,1),(17504303,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨pc17504303,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc286314449 : Nat.Prime 286314449 := by
  apply lucas (3 : ZMod 286314449) [(2,4),(7,4),(29,1),(257,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc17599749180031 : Nat.Prime 17599749180031 := by
  apply lucas (3 : ZMod 17599749180031) [(2,1),(3,2),(5,1),(683,1),(286314449,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨pc286314449,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc255373980342366346612993 : Nat.Prime 255373980342366346612993 := by
  apply lucas (5 : ZMod 255373980342366346612993) [(2,8),(3,3),(73,1),(149,1),(193,1),(17599749180031,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨pc17599749180031,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc127686990171183173306497 : Nat.Prime 127686990171183173306497 := by
  apply lucas (5 : ZMod 127686990171183173306497) [(2,7),(3,3),(73,1),(149,1),(193,1),(17599749180031,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨pc17599749180031,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc2024020769633129857 : Nat.Prime 2024020769633129857 := by
  apply lucas (5 : ZMod 2024020769633129857) [(2,7),(3,1),(83,1),(157,1),(907,1),(20897,1),(21341,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc13762841 : Nat.Prime 13762841 := by
  apply lucas (12 : ZMod 13762841) [(2,3),(5,1),(7,1),(13,1),(19,1),(199,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc67878331813 : Nat.Prime 67878331813 := by
  apply lucas (5 : ZMod 67878331813) [(2,2),(3,2),(137,1),(13762841,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨pc13762841,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc1849934249 : Nat.Prime 1849934249 := by
  apply lucas (3 : ZMod 1849934249) [(2,3),(199,1),(397,1),(2927,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc509071 : Nat.Prime 509071 := by
  apply lucas (6 : ZMod 509071) [(2,1),(3,1),(5,1),(71,1),(239,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc981444652784527 : Nat.Prime 981444652784527 := by
  apply lucas (5 : ZMod 981444652784527) [(2,1),(3,1),(7,1),(937,1),(48989,1),(509071,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨pc509071,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc128272710617725286334033004951 : Nat.Prime 128272710617725286334033004951 := by
  apply lucas (3 : ZMod 128272710617725286334033004951) [(2,1),(3,2),(5,2),(157,1),(1849934249,1),(981444652784527,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨pc1849934249,by reduce_mod_char; decide⟩
  · exact ⟨pc981444652784527,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem pc109857033950628973150800380121227622775122904993 : Nat.Prime 109857033950628973150800380121227622775122904993 := by
  apply lucas (5 : ZMod 109857033950628973150800380121227622775122904993) [(2,5),(3,1),(167,1),(787,1),(67878331813,1),(128272710617725286334033004951,1)] (by decide +kernel) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨by norm_num1,by reduce_mod_char; decide⟩
  · exact ⟨pc67878331813,by reduce_mod_char; decide⟩
  · exact ⟨pc128272710617725286334033004951,by reduce_mod_char; decide⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem sieve {a b j w v : ℕ} (U : Finset ℕ) (ha : a%16=8) (hw : v∣33572107)
    (hu : ∀p∈U, 607≤p ∧ p.Prime ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1)
    (bal : (2^a+1)*2^w*(∏r∈U,(r+1))=2^b*257^j*v*(∏r∈U,r)) :
    ∀ l∈({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,257,263,269,271,277,283,307,317,331,337,347}:Finset ℕ), ¬l∣a/8 := by
  intro l mem dl
  let N := 2^b*257^j*v*(∏r∈U,r)
  have reach {p : ℕ} (pr : Nat.Prime p) (exc : ¬p∣2*257*33572107) (h : p∣N) : p∈U := by
    have cut : ¬p∣2^b*257^j*v := by
      intro pp
      rcases pr.dvd_mul.mp pp with pp|pp
      · rcases pr.dvd_mul.mp pp with pp|pp
        · exact exc (((pr.dvd_of_dvd_pow pp).trans (dvd_mul_right ..)).trans (dvd_mul_right ..))
        · exact exc (((pr.dvd_of_dvd_pow pp).trans (dvd_mul_left ..)).trans (dvd_mul_right ..))
      · exact exc ((pp.trans hw).trans (dvd_mul_left ..))
    obtain ⟨p',pm,dp⟩ := (pr.prime.dvd_finsetProd_iff _).mp ((pr.dvd_mul.mp h).resolve_left cut)
    exact ((Nat.prime_dvd_prime_iff_eq pr (hu p' pm).2.1).mp dp) ▸ pm
  have ban {m : ℕ} (cop : m.Coprime (2*257*33572107)) (md : m%3=2) (d : m∣N) : False := by
    obtain ⟨p,pr,pm,p3⟩ := prime_residue md
    have nc := pr.coprime_iff_not_dvd.mp (cop.coprime_dvd_left pm)
    exact (hu p (reach pr nc (pm.trans d))).2.2.1 (by omega)
  have child {p m : ℕ} (pm : p∈U) (div : m∣p+1) : m∣N := by
    change m∣2^b*257^j*v*(∏r∈U,r)
    rw [←bal]
    exact (div.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) pm)).trans (dvd_mul_left ..)
  obtain ⟨t,ht⟩ := dl
  have ou : Odd (a/8) := Nat.odd_iff.mpr (by omega)
  have ot := (Nat.odd_mul.mp (ht ▸ ou)).2
  have ea : a=8*l*t := by
    calc
      _ = 8*(a/8) := by omega
      _ = _ := by rw [ht]; ring
  have seed {m : ℕ} (div : m∣2^(8*l)+1) : m∣N := by
    change m∣2^b*257^j*v*(∏r∈U,r)
    rw [←bal]
    apply ((div.trans ?_).trans (dvd_mul_right ..)).trans (dvd_mul_right ..)
    rw [ea,pow_mul 2 (8*l) t]
    simpa only [one_pow] using ot.nat_add_dvd_pow_add_pow ((2:ℕ)^(8*l)) 1
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h0 := reach (by norm_num1) (by decide +kernel : ¬ 97∣2*257*33572107) (seed (by decide +kernel : 97∣2^(8*3)+1))
    exact (by decide : ¬607≤97) (hu 97 h0).1
  · have h0 := reach pc4278255361 (by decide +kernel : ¬ 4278255361∣2*257*33572107) (seed (by decide +kernel : 4278255361∣2^(8*5)+1))
    have h1 := reach pc2139127681 (by decide +kernel : ¬ 2139127681∣2*257*33572107) (child h0 (by decide +kernel : 2139127681∣4278255361+1))
    exact ban (m:=101) (by decide +kernel) (by decide +kernel) (child h1 (by decide +kernel : 101∣2139127681+1))
  · exact ban (m:=5153) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 5153∣2^(8*7)+1))
  · exact ban (m:=119782433) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 119782433∣2^(8*11)+1))
  · have h0 := reach pc78919881726271091143763623681 (by decide +kernel : ¬ 78919881726271091143763623681∣2*257*33572107) (seed (by decide +kernel : 78919881726271091143763623681∣2^(8*13)+1))
    have h1 := reach pc39459940863135545571881811841 (by decide +kernel : ¬ 39459940863135545571881811841∣2*257*33572107) (child h0 (by decide +kernel : 39459940863135545571881811841∣78919881726271091143763623681+1))
    have h2 := reach pc19729970431567772785940905921 (by decide +kernel : ¬ 19729970431567772785940905921∣2*257*33572107) (child h1 (by decide +kernel : 19729970431567772785940905921∣39459940863135545571881811841+1))
    have h3 := reach pc9864985215783886392970452961 (by decide +kernel : ¬ 9864985215783886392970452961∣2*257*33572107) (child h2 (by decide +kernel : 9864985215783886392970452961∣19729970431567772785940905921+1))
    exact ban (m:=11) (by decide +kernel) (by decide +kernel) (child h3 (by decide +kernel : 11∣9864985215783886392970452961+1))
  · exact ban (m:=2368179743873) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 2368179743873∣2^(8*17)+1))
  · exact ban (m:=69394460463940481) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 69394460463940481∣2^(8*19)+1))
  · exact ban (m:=549675408461419937) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 549675408461419937∣2^(8*23)+1))
  · exact ban (m:=929) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 929∣2^(8*29)+1))
  · have h0 := reach (by norm_num1) (by decide +kernel : ¬ 8929∣2*257*33572107) (seed (by decide +kernel : 8929∣2^(8*31)+1))
    exact (hu 8929 h0).2.2.2.1 (by decide +kernel)
  · exact ban (m:=80513) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 80513∣2^(8*37)+1))
  · exact ban (m:=18093927039368350337) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 18093927039368350337∣2^(8*41)+1))
  · have h0 := reach (by norm_num1) (by decide +kernel : ¬ 4129∣2*257*33572107) (seed (by decide +kernel : 4129∣2^(8*43)+1))
    exact (hu 4129 h0).2.2.2.1 (by decide +kernel)
  · exact ban (m:=3308801) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 3308801∣2^(8*47)+1))
  · exact ban (m:=1697) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 1697∣2^(8*53)+1))
  · exact ban (m:=25342605037666235678081) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 25342605037666235678081∣2^(8*59)+1))
  · exact ban (m:=1035817877926014488587133818491976759389034764353) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 1035817877926014488587133818491976759389034764353∣2^(8*61)+1))
  · exact ban (m:=4289) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 4289∣2^(8*67)+1))
  · exact ban (m:=80377573236449) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 80377573236449∣2^(8*71)+1))
  · exact ban (m:=32871186029052837857) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 32871186029052837857∣2^(8*73)+1))
  · have h0 := reach pc286297736737 (by decide +kernel : ¬ 286297736737∣2*257*33572107) (seed (by decide +kernel : 286297736737∣2^(8*79)+1))
    have h1 := reach (by norm_num1) (by decide +kernel : ¬ 13∣2*257*33572107) (child h0 (by decide +kernel : 13∣286297736737+1))
    exact (by decide : ¬607≤13) (hu 13 h1).1
  · have h0 := reach pc3508428556083287152033 (by decide +kernel : ¬ 3508428556083287152033∣2*257*33572107) (seed (by decide +kernel : 3508428556083287152033∣2^(8*83)+1))
    exact ban (m:=12062621) (by decide +kernel) (by decide +kernel) (child h0 (by decide +kernel : 12062621∣3508428556083287152033+1))
  · exact ban (m:=59170049) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 59170049∣2^(8*89)+1))
  · exact ban (m:=2125457487809) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 2125457487809∣2^(8*97)+1))
  · have h0 := reach pc203617 (by decide +kernel : ¬ 203617∣2*257*33572107) (seed (by decide +kernel : 203617∣2^(8*101)+1))
    have h1 := reach (by norm_num1) (by decide +kernel : ¬ 61∣2*257*33572107) (child h0 (by decide +kernel : 61∣203617+1))
    exact (by decide : ¬607≤61) (hu 61 h1).1
  · exact ban (m:=38525979266360291610293571395929675314692801) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 38525979266360291610293571395929675314692801∣2^(8*103)+1))
  · have h0 := reach pc1489441 (by decide +kernel : ¬ 1489441∣2*257*33572107) (seed (by decide +kernel : 1489441∣2^(8*107)+1))
    have h1 := reach pc744721 (by decide +kernel : ¬ 744721∣2*257*33572107) (child h0 (by decide +kernel : 744721∣1489441+1))
    exact ban (m:=11) (by decide +kernel) (by decide +kernel) (child h1 (by decide +kernel : 11∣744721+1))
  · have h0 := reach pc17547835073985096343806660481 (by decide +kernel : ¬ 17547835073985096343806660481∣2*257*33572107) (seed (by decide +kernel : 17547835073985096343806660481∣2^(8*109)+1))
    exact ban (m:=11) (by decide +kernel) (by decide +kernel) (child h0 (by decide +kernel : 11∣17547835073985096343806660481+1))
  · exact ban (m:=3617) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 3617∣2^(8*113)+1))
  · exact ban (m:=131101681409) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 131101681409∣2^(8*127)+1))
  · exact ban (m:=1211489) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 1211489∣2^(8*131)+1))
  · exact ban (m:=1188755858465841569) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 1188755858465841569∣2^(8*137)+1))
  · have h0 := reach pc934309676929 (by decide +kernel : ¬ 934309676929∣2*257*33572107) (seed (by decide +kernel : 934309676929∣2^(8*139)+1))
    exact (hu 934309676929 h0).2.2.2.1 (by decide +kernel)
  · have h0 := reach pc255373980342366346612993 (by decide +kernel : ¬ 255373980342366346612993∣2*257*33572107) (seed (by decide +kernel : 255373980342366346612993∣2^(8*149)+1))
    have h1 := reach pc127686990171183173306497 (by decide +kernel : ¬ 127686990171183173306497∣2*257*33572107) (child h0 (by decide +kernel : 127686990171183173306497∣255373980342366346612993+1))
    have h2 := reach (by norm_num1) (by decide +kernel : ¬ 13∣2*257*33572107) (child h1 (by decide +kernel : 13∣127686990171183173306497+1))
    exact (by decide : ¬607≤13) (hu 13 h2).1
  · exact ban (m:=201946428339028176403778430547534026202276951089975513820806356307878704961) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 201946428339028176403778430547534026202276951089975513820806356307878704961∣2^(8*151)+1))
  · have h0 := reach pc2024020769633129857 (by decide +kernel : ¬ 2024020769633129857∣2*257*33572107) (seed (by decide +kernel : 2024020769633129857∣2^(8*157)+1))
    exact ban (m:=167) (by decide +kernel) (by decide +kernel) (child h0 (by decide +kernel : 167∣2024020769633129857+1))
  · exact ban (m:=41729) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 41729∣2^(8*163)+1))
  · have h0 := reach pc109857033950628973150800380121227622775122904993 (by decide +kernel : ¬ 109857033950628973150800380121227622775122904993∣2*257*33572107) (seed (by decide +kernel : 109857033950628973150800380121227622775122904993∣2^(8*167)+1))
    exact (hu 109857033950628973150800380121227622775122904993 h0).2.2.2.2 (by decide +kernel)
  · exact ban (m:=112392313590113) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 112392313590113∣2^(8*173)+1))
  · exact ban (m:=493203713) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 493203713∣2^(8*179)+1))
  · exact ban (m:=314001128134468111824455232504871308929) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 314001128134468111824455232504871308929∣2^(8*181)+1))
  · exact ban (m:=6113) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 6113∣2^(8*191)+1))
  · exact ban (m:=31564691484812973455619452714322119681) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 31564691484812973455619452714322119681∣2^(8*193)+1))
  · exact ban (m:=991350861792566307250964128183884784577) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 991350861792566307250964128183884784577∣2^(8*197)+1))
  · exact ban (m:=8909085368189713346067815097224179431329) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 8909085368189713346067815097224179431329∣2^(8*199)+1))
  · exact ban (m:=94529) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 94529∣2^(8*211)+1))
  · exact ban (m:=784961) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 784961∣2^(8*223)+1))
  · exact ban (m:=50849) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 50849∣2^(8*227)+1))
  · exact ban (m:=175697857409) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 175697857409∣2^(8*229)+1))
  · exact ban (m:=7457) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 7457∣2^(8*233)+1))
  · exact ban (m:=7649) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 7649∣2^(8*239)+1))
  · exact ban (m:=278174343833594068481) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 278174343833594068481∣2^(8*257)+1))
  · exact ban (m:=58913) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 58913∣2^(8*263)+1))
  · exact ban (m:=71469409281476993) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 71469409281476993∣2^(8*269)+1))
  · exact ban (m:=731920514270015831393) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 731920514270015831393∣2^(8*271)+1))
  · exact ban (m:=17729) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 17729∣2^(8*277)+1))
  · exact ban (m:=21163672769) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 21163672769∣2^(8*283)+1))
  · exact ban (m:=95096321) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 95096321∣2^(8*307)+1))
  · exact ban (m:=40577) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 40577∣2^(8*317)+1))
  · exact ban (m:=275393) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 275393∣2^(8*331)+1))
  · exact ban (m:=59741803560483780592286849) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 59741803560483780592286849∣2^(8*337)+1))
  · exact ban (m:=826484815160392955864414742678250969029857) (by decide +kernel) (by decide +kernel) (seed (by decide +kernel : 826484815160392955864414742678250969029857∣2^(8*347)+1))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem all_large {a b j w v : ℕ} (U : Finset ℕ) (ha : a%16=8) (hw : v∣33572107)
    (hu : ∀p∈U, 607≤p ∧ p.Prime ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1)
    (bal : (2^a+1)*2^w*(∏r∈U,(r+1))=2^b*257^j*v*(∏r∈U,r)) :
    ∀ l, l.Prime → l∣a/8 → 241≤l := by
  intro l lp dv
  by_contra! sm
  have ou : Odd (a/8) := Nat.odd_iff.mpr (by omega)
  have l2 : l≠2 := fun eq => (Nat.not_even_iff_odd.mpr ou) (even_iff_two_dvd.mpr (eq ▸ dv))
  have tab : ∀ x : Fin 241, x.val.Prime → x.val≠2 → x.val∈({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,257,263,269,271,277,283,307,317,331,337,347}:Finset ℕ) := by decide +kernel
  exact sieve U ha hw hu bal l (tab ⟨l,sm⟩ lp l2) dv

lemma binary_half_order {b e q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (he : 0 < e)
    (hd : q ∣ b ^ e + 1) :
    ∃ k : ℕ, 0 < k ∧ k ∣ e ∧ Odd (e / k) ∧
      orderOf (b : ZMod q) = 2 * k ∧ 2 * k ∣ q - 1 ∧ q ∣ b ^ k + 1 := by
  let : Fact q.Prime := ⟨qp⟩
  let x : ZMod q := b
  have hneg : x ^ e = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h
    change (b : ZMod q) ^ e = -1
    linear_combination h
  have nx : x ≠ 0 := by
    intro h
    simp [h, zero_pow he.ne'] at hneg
  let k := Nat.gcd (orderOf x) e
  have hk : 0 < k := Nat.gcd_pos_of_pos_right _ he
  have kde : k ∣ e := Nat.gcd_dvd_right _ _
  have kdo : k ∣ orderOf x := Nat.gcd_dvd_left _ _
  have quotient : orderOf x / k = 2 := by
    rw [show orderOf x / k = orderOf (x ^ e) from (orderOf_pow' x he.ne').symm]
    exact (CharP.orderOf_eq_two_iff q q2).mpr hneg
  have ord : orderOf x = 2 * k := by
    calc
      _ = orderOf x / k * k := (Nat.div_mul_cancel kdo).symm
      _ = _ := by rw [quotient]
  have lower : x ^ k = -1 := (CharP.orderOf_eq_two_iff q q2).mp
    ((orderOf_pow_of_dvd hk.ne' kdo).trans quotient)
  have hodd : Odd (e / k) := by
    have h := hneg
    rw [← Nat.mul_div_cancel' kde, pow_mul, lower] at h
    have : (-1 : ZMod q) ≠ 1 := by
      let : Fact (2 < q) := ⟨lt_of_le_of_ne qp.two_le (Ne.symm q2)⟩
      exact ZMod.neg_one_ne_one
    exact (neg_one_pow_eq_neg_one_iff_odd this).mp h
  refine ⟨k, hk, kde, hodd, ord, ord ▸ ZMod.orderOf_dvd_card_sub_one nx, ?_⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  change x ^ k + 1 = 0
  rw [lower, neg_add_cancel]

private theorem product_loss {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) (d : ℕ)
    (hfd : ∀ z ∈ s, d ≤ f z + 1) (hcard : s.card ≤ d) :
    (d - s.card) * (∏ z ∈ s, (1 + f z)) ≤ d * ∏ z ∈ s, f z := by
  induction s using Finset.induction with
  | empty => simp
  | insert z t hz ih =>
    have hct : t.card + 1 ≤ d := by simpa [Finset.card_insert_of_notMem hz] using hcard
    have hf := hfd z (Finset.mem_insert_self _ _)
    have ht := ih (fun i hi => hfd i (Finset.mem_insert_of_mem hi)) (by omega)
    rw [Finset.card_insert_of_notMem hz, Finset.prod_insert hz, Finset.prod_insert hz]
    have hdiff : d - t.card = (d - (t.card + 1)) + 1 := by omega
    have hstep : (d - (t.card + 1)) * (1 + f z) ≤ f z * (d - t.card) := by
      rw [hdiff]
      have : d - (t.card + 1) ≤ f z := by omega
      nlinarith only [this]
    calc
      _ = ((d - (t.card + 1)) * (1 + f z)) * ∏ i ∈ t, (1 + f i) := by ring
      _ ≤ (f z * (d - t.card)) * ∏ i ∈ t, (1 + f i) := Nat.mul_le_mul_right _ hstep
      _ = f z * ((d - t.card) * ∏ i ∈ t, (1 + f i)) := by ring
      _ ≤ f z * (d * ∏ i ∈ t, f i) := Nat.mul_le_mul_left _ ht
      _ = _ := by ring

theorem mass_of_roots (a : ℕ) (ap : 0<a) (B : Finset ℕ)
    (primes : ∀r∈B, r.Prime ∧ r∣2^a+1) (size : ∀r∈B, 6*a+1≤r) :
    let L := (6*a+1).log2
    B.card*L≤a ∧ (6*L-1)*(∏r∈B,(r+1)) ≤ 6*L*(∏r∈B,r) := by
  intro L
  have sub : B⊆(2^a+1).primeFactors := by
    intro r h
    obtain ⟨pr,dv⟩ := primes r h
    exact Nat.mem_primeFactors.mpr ⟨pr,dv,by positivity⟩
  have dc : (∏r∈B,r)∣2^a+1 := (prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd _)
  have low : (6*a+1)^B.card≤2^a+1 := by
    rw [←prod_const (b:=6*a+1)]
    exact (prod_le_prod' size).trans (Nat.le_of_dvd (by positivity) dc)
  have power : 2^L≤6*a+1 := (Nat.le_log2 (by omega : 6*a+1≠0)).mp (le_refl _)
  have wt : B.card*L≤a := by
    have lo := (Nat.pow_le_pow_left power B.card).trans low
    rw [←pow_mul,mul_comm L] at lo
    have pos : 1<2^a := Nat.one_lt_two_pow ap.ne'
    have bound : 2^(B.card*L)<2^(a+1) := by rw [pow_succ]; omega
    exact Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ (by decide : 1<(2:ℕ))).mp bound)
  refine ⟨wt,?_⟩
  by_cases be : B.Nonempty
  · have bp : 0<B.card := card_pos.mpr be
    have Lp : 1≤L := (Nat.le_log2 (by omega : 6*a+1≠0)).mpr (by dsimp;omega)
    have w : B.card≤6*L*B.card := by nlinarith [Nat.mul_le_mul_left B.card Lp]
    have loss := product_loss B id (6*L*B.card) (by
      intro r hr; have := size r hr; change 6*L*B.card≤r+1
      rw [Nat.mul_assoc, Nat.mul_comm L]; omega) w
    have ef : 6*L*B.card-B.card=(6*L-1)*B.card := by rw [Nat.sub_mul,one_mul]
    rw [ef] at loss
    apply Nat.le_of_mul_le_mul_right (c:=B.card) _ bp
    simpa only [id_eq,Nat.add_comm,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using loss
  · rw [Finset.not_nonempty_iff_eq_empty.mp be]
    simp
theorem root_mass {a l : ℕ} (U : Finset ℕ) (ha : a=8*l) (lp : l.Prime) (ll : 241≤l)
    (prime : ∀p∈U, 607≤p ∧ p.Prime ∧ ¬3∣p+1) :
    let B := U.filter (fun r => r∣2^a+1)
    let L := (6*a+1).log2
    (∀r∈B, orderOf (2:ZMod r)=2*a ∧ 6*a∣r-1) ∧ B.card*L≤a ∧
      (6*L-1)*(∏r∈B,(r+1)) ≤ 6*L*(∏r∈B,r) := by
  intro B L
  have ap : 0<a := by omega
  have ord (r : ℕ) (hr : r∈B) : orderOf (2:ZMod r)=2*a ∧ 6*a∣r-1 := by
    obtain ⟨mem,root⟩ := mem_filter.mp hr
    obtain ⟨big,rp,mod3⟩ := prime r mem
    obtain ⟨k,kp,ka,od,ord,kd,kr⟩ := binary_half_order rp (by omega) ap root
    have c8 : Nat.Coprime 8 (a/k) := (Nat.coprime_two_left.mpr od).pow_left 3
    have div : 8∣k := c8.dvd_of_dvd_mul_right (by rw [Nat.mul_div_cancel' ka,ha]; exact dvd_mul_right ..)
    obtain ⟨s,es⟩ := div
    have sl : s∣l := (Nat.mul_dvd_mul_iff_left (by decide : 0<8)).mp (by simpa [es,ha] using ka)
    rcases lp.eq_one_or_self_of_dvd s sl with e1|el
    · have ke : k=8 := by simp [es,e1]
      have rd : r∣257 := by simpa only [ke,show (2:ℕ)^8+1=257 by decide] using kr
      have := Nat.le_of_dvd (by decide : 0<257) rd
      omega
    · have ke : k=a := by rw [es,el,ha]
      have rz : r%3≠0 := fun h => (by omega : r≠3)
        ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) rp).mp (Nat.dvd_iff_mod_eq_zero.mpr h)).symm
      have rd3 : 3∣r-1 := by omega
      have cp : Nat.Coprime 3 (2*a) := by
        rw [ha,←Nat.mul_assoc]
        exact (show Nat.Coprime 3 16 by decide).mul_right ((Nat.coprime_primes (by decide) lp).mpr (by omega))
      exact ⟨ke ▸ ord, by simpa [← Nat.mul_assoc] using cp.mul_dvd_of_dvd_of_dvd rd3 (ke ▸ kd)⟩
  have size (r : ℕ) (hr : r∈B) : 6*a+1≤r := by
    have big := (prime r (mem_filter.mp hr).1).1
    have := Nat.le_of_dvd (by omega : 0<r-1) (ord r hr).2
    omega
  exact ⟨ord,mass_of_roots a ap B (fun r h => ⟨(prime r (mem_filter.mp h).1).2.1,(mem_filter.mp h).2⟩) size⟩

theorem strata {a : ℕ} (U : Finset ℕ) (ha : a%16=8) (prime : ∀p∈U, 607≤p ∧ p.Prime ∧ ¬3∣p+1)
    (large : ∀ l, l.Prime → l∣a/8 → 241≤l) :
    let B := U.filter (fun r => r∣2^a+1)
    (∀r∈B, ∃ d, d∣a/8 ∧ 241≤d ∧ orderOf (2:ZMod r)=16*d ∧ 48*d∣r-1 ∧ r∣2^(8*d)+1) ∧
    ∀d, 0<d →
      let C := B.filter (fun r => orderOf (2:ZMod r)=16*d)
      let L := (48*d+1).log2
      C.card*L≤8*d ∧ (6*L-1)*(∏r∈C,(r+1))≤6*L*(∏r∈C,r) := by
  intro B
  have ea : a=8*(a/8) := by omega
  have classify {r : ℕ} (hr : r∈B) :
      ∃d, d∣a/8 ∧ 241≤d ∧ orderOf (2:ZMod r)=16*d ∧ 48*d∣r-1 ∧ r∣2^(8*d)+1 := by
    obtain ⟨mem,root⟩ := mem_filter.mp hr
    obtain ⟨big,rp,mod3⟩ := prime r mem
    obtain ⟨k,kp,ka,od,ord,kd,kr⟩ := binary_half_order rp (by omega) (by omega : 0<a) root
    have c8 : Nat.Coprime 8 (a/k) := (Nat.coprime_two_left.mpr od).pow_left 3
    have dd : 8∣a := ⟨a/8,ea⟩
    have div : 8∣k := c8.dvd_of_dvd_mul_right (by rwa [Nat.mul_div_cancel' ka])
    obtain ⟨d,ex⟩ := div
    have du : d∣a/8 := (Nat.mul_dvd_mul_iff_left (by decide : 0<8)).mp
      (by rwa [←ea,←ex])
    have d1 : d≠1 := by
      intro e
      have ke : k=8 := by simp [ex,e]
      have rd : r∣257 := by simpa only [ke,show (2:ℕ)^8+1=257 by decide] using kr
      have := Nat.le_of_dvd (by decide : 0<257) rd
      omega
    obtain ⟨l,lp,ld⟩ := Nat.exists_prime_and_dvd d1
    have dl := (large l lp (ld.trans du)).trans (Nat.le_of_dvd (by omega : 0<d) ld)
    have rz : r%3≠0 := fun h => (by omega : r≠3)
        ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) rp).mp (Nat.dvd_iff_mod_eq_zero.mpr h)).symm
    have n3 : ¬3∣d := fun h => (by decide : ¬241≤3) (large 3 Nat.prime_three (h.trans du))
    have cp : Nat.Coprime 3 (2*k) := by
      rw [ex,←Nat.mul_assoc]; exact (show Nat.Coprime 3 16 by decide).mul_right (Nat.prime_three.coprime_iff_not_dvd.mpr n3)
    have cd := cp.mul_dvd_of_dvd_of_dvd (by omega : 3∣r-1) kd
    exact ⟨d,du,dl,by simpa [ex,←Nat.mul_assoc] using ord,by simpa [ex,←Nat.mul_assoc] using cd,ex ▸ kr⟩
  refine ⟨fun _ h => classify h,?_⟩
  intro d dp C L
  have props (r : ℕ) (hr : r∈C) : r.Prime ∧ r∣2^(8*d)+1 ∧ (6*(8*d)+1≤r) := by
    obtain ⟨br,order⟩ := mem_filter.mp hr
    obtain ⟨z,_,_,eq,dd,src⟩ := classify br
    have hd : z=d := by omega
    have hrU := prime r (mem_filter.mp br).1
    have zpos : 0<r-1 := by have := hrU.1; omega
    have bnd := Nat.le_of_dvd zpos dd
    exact ⟨hrU.2.1,hd ▸ src,by omega⟩
  have b := mass_of_roots (8*d) (by omega) C (fun r h => ⟨(props r h).1,(props r h).2.1⟩)
    (fun r h => (props r h).2.2)
  simpa only [←Nat.mul_assoc,show (6:ℕ)*8=48 by decide] using b

private theorem plus {p d : ℕ} (hp : 2 ≤ p) (hd : 0 < d) :
    ((cyclotomic (2*d) ℤ).eval (p:ℤ)).natAbs ∣ p^d+1 := by
  have sub : d ∈ (2*d).properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_left ..,by omega⟩
  have E := Polynomial.eval_dvd (x:=(p:ℤ))
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ sub)
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one] at E
  have nz : (p:ℤ)^d-1≠0 := by
    have h := one_lt_pow₀ (by exact_mod_cast (show 1<p by omega) : 1<(p:ℤ)) hd.ne'
    omega
  rw [show (p:ℤ)^(2*d)-1 = ((p:ℤ)^d-1)*((p:ℤ)^d+1) by rw [mul_comm 2 d,pow_mul];ring] at E
  have h := Int.natAbs_dvd_natAbs.mpr ((mul_dvd_mul_iff_left nz).mp E)
  rw [show (p:ℤ)^d+1 = ((p^d+1:ℕ):ℤ) by push_cast; rfl,Int.natAbs_natCast] at h
  exact h

set_option maxRecDepth 32768 in
theorem force_prime_power {a l j : ℕ} (ha : a%16=8) (lp : l.Prime)
    (nl : l≠257) (hd : l^j∣a/8) :
    ∃ q, q.Prime ∧ q∣2^a+1 ∧ 16*l^j≤q-1 ∧ orderOf (2:ZMod q)=16*l^j := by
  have positive := lp.pos
  let d := 8*l^j
  have jd : 0<d := by dsimp [d]; positivity
  let v := ((cyclotomic (2*d) ℤ).eval (2:ℤ)).natAbs
  have vgt : 1<v := (by decide : 1≤2-1).trans_lt
    (sub_one_lt_natAbs_cyclotomic_eval (by omega : 1<2*d) (by decide : (2:ℕ)≠1))
  let q := v.minFac
  have qp : Fact q.Prime := ⟨Nat.minFac_prime vgt.ne'⟩
  have rq : IsRoot (cyclotomic (2*d) (ZMod q)) (2 : ZMod q) := by
    have cast : ((2 : ℤ) : ZMod q) = ↑(Int.castRingHom (ZMod q) 2) := by simp
    rw [IsRoot.def,← map_cyclotomic_int (2*d) (ZMod q),eval_map,
      ← show ((2:ℤ):ZMod q)=2 by norm_num,cast,eval₂_hom,Int.coe_castRingHom,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply Int.dvd_natAbs.mp
    exact mod_cast Nat.minFac_dvd v
  have qd : q∣2^d+1 := (Nat.minFac_dvd v).trans (plus (by decide) jd)
  have notd : ¬q∣2*d := by
    intro imp
    have q2 : ¬q∣2 := by
      intro dv
      have same := (Nat.prime_dvd_prime_iff_eq qp.out Nat.prime_two).mp dv
      have two : 2∣2^d+1 := Eq.mp (congrArg (fun r => r∣2^d+1) same) qd
      have ev := dvd_pow_self 2 jd.ne'
      omega
    have q8 : ¬q∣8 := fun h => q2 (qp.out.dvd_of_dvd_pow (show q∣2^3 from h))
    have div : q∣l^j := (qp.out.dvd_mul.mp ((qp.out.dvd_mul.mp imp).resolve_left q2)).resolve_left q8
    have same := (Nat.prime_dvd_prime_iff_eq qp.out lp).mp (qp.out.dvd_of_dvd_pow div)
    have ddiv : l∣2^(8*l^j)+1 := Eq.mp (congrArg (fun r => r∣2^(8*l^j)+1) same) qd
    have : Fact l.Prime := ⟨lp⟩
    have hz : (2:ZMod l)^(8*l^j)+1=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr ddiv
    rw [pow_mul,ZMod.pow_card_pow] at hz
    have tiny : l∣257 := (ZMod.natCast_eq_zero_iff _ _).mp (by convert hz using 1; norm_num)
    exact nl ((Nat.prime_dvd_prime_iff_eq lp (by norm_num1)).mp tiny)
  have : NeZero ((2*d : ℕ) : ZMod q) := NeZero.of_not_dvd (ZMod q) notd
  have eq := (isRoot_cyclotomic_iff.mp rq).eq_orderOf
  have cop := (coprime_of_root_cyclotomic (by omega : 0<2*d) rq).symm
  have nonzero : (2 : ZMod q)≠0 := by
    have h := (qp.out.coprime_iff_not_dvd.mp cop)
    exact_mod_cast mt (CharP.cast_eq_zero_iff (ZMod q) q 2).mp h
  obtain ⟨u,hu⟩ := hd
  have hou : Odd (a/8) := Nat.odd_iff.mpr (by omega)
  rw [hu] at hou
  have ou := (Nat.odd_mul.mp hou).2
  have ee : a=d*u := by dsimp [d]; rw [Nat.mul_assoc, ←hu]; omega
  have qe : q ∣ 2^a+1 := by
    apply qd.trans
    rw [ee,pow_mul (2:ℕ) d u]
    simpa using ou.nat_add_dvd_pow_add_pow ((2:ℕ)^d) 1
  have coef : 2*d=16*l^j := by dsimp [d]; omega
  have ord : 16*l^j∣q-1 := coef ▸ eq ▸ ZMod.orderOf_dvd_card_sub_one nonzero
  exact ⟨q,qp.out,qe,Nat.le_of_dvd (by have := qp.out.two_le; omega) ord,eq.symm.trans coef⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2.H4 := by
  intro one many j e V w
  obtain ⟨A,hA⟩ := one j e V w
  obtain ⟨C,hC⟩ := many j e V w
  refine ⟨max A C,?_⟩
  intro a U
  dsimp only
  intro form da lim ep e1024 je j320 disj n607 n991 n1783 h4111 sec hR weight wm bal companion
  let u := a/8
  have au : a=8*u := by dsimp [u]; omega
  have up : 1<u := by dsimp [u]; omega
  have ww : w.2∣33572107 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at wm
    rcases wm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have pr (r : ℕ) (h : r∈U) := hR r (mem_union_left V h)
  have big := all_large U form ww pr bal
  have primes (r : ℕ) (h : r∈U) : 607≤r ∧ r.Prime ∧ ¬3∣r+1 :=
    ⟨(pr r h).1,(pr r h).2.1,(pr r h).2.2.1⟩
  by_cases pu : u.Prime
  · obtain ⟨order,count,mass⟩ := root_mass U au pu (big u pu (dvd_refl _)) primes
    exact (hA a U form da lim ep e1024 je j320 disj n607 n991 n1783 h4111 sec hR weight wm bal
      companion pu (big u pu (dvd_refl _)) order count mass).trans (le_max_left ..)
  · have mp := Nat.minFac_prime up.ne'
    have mlo := big _ mp (Nat.minFac_dvd u)
    have dlow := Nat.minFac_le_div up.le pu
    have ua : 241*241≤u := by
      have rr := Nat.mul_le_mul mlo (mlo.trans dlow)
      rwa [Nat.mul_div_cancel' (Nat.minFac_dvd u)] at rr
    have alo : 464648≤a := by omega
    obtain ⟨order,mass⟩ := strata U form primes big
    have not257 := sieve U form ww pr bal 257 (by decide +kernel)
    have forced (l h : ℕ) (lp : l.Prime) (hp : 0<h) (div : l^h∣u) :
        ∃r∈U.filter (fun r => r∣2^a+1), orderOf (2:ZMod r)=16*l^h := by
      have dl := (dvd_pow_self l hp.ne').trans div
      have lb := big l lp dl
      have lh : l≤l^h := by simpa using Nat.pow_le_pow_right lp.pos hp
      obtain ⟨r,rp,seed,rd,ord⟩ := force_prime_power form lp (fun same => not257 (same ▸ dl)) div
      have rbig : 1783<r := by omega
      have prod : r∣2^(a-(257^j).log2)*257^j*w.2*(∏t∈U,t) := by
        rw [←bal]
        exact (seed.trans (dvd_mul_right ..)).trans (dvd_mul_right ..)
      have nod : ¬r∣2^(a-(257^j).log2)*257^j*w.2 := by
        intro dv
        rcases rp.dvd_mul.mp dv with d|d
        · rcases rp.dvd_mul.mp d with d|d
          · have := Nat.le_of_dvd (by decide : 0<2) (rp.dvd_of_dvd_pow d); omega
          · have := Nat.le_of_dvd (by decide : 0<257) (rp.dvd_of_dvd_pow d); omega
        · have result : r∣19*991*1783 := d.trans ww
          rcases rp.dvd_mul.mp result with d|d
          · rcases rp.dvd_mul.mp d with d|d
            · have := Nat.le_of_dvd (by decide : 0<19) d; omega
            · have := Nat.le_of_dvd (by decide : 0<991) d; omega
          · exact (not_le_of_gt rbig) (Nat.le_of_dvd (by decide : 0<1783) d)
      obtain ⟨r',mem,pdiv⟩ := (rp.prime.dvd_finsetProd_iff _).mp ((rp.dvd_mul.mp prod).resolve_left nod)
      have memr : r∈U := ((Nat.prime_dvd_prime_iff_eq rp (pr r' mem).2.1).mp pdiv) ▸ mem
      exact ⟨r,mem_filter.mpr ⟨memr,seed⟩,ord⟩
    exact (hC a U form da lim ep e1024 je j320 disj n607 n991 n1783 h4111 sec hR weight wm bal
      companion pu alo big order forced mass).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H4_R2
