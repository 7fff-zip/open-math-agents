import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1

/-!
Eliminate the entire three-repeated-prime case in the odd 274177 branch.
Below 14081 the only possible direct primes are 3329, 7937 and 11777.
Their odd order multipliers 13, 31 and 23 force a second repeated prime
from a fixed cofactor. The weight bound excludes multiplier 13, and the
missing simple prime 17 makes multiplier 23 require five repeated primes.
In the sibling H3.R1.H2.R1, @mfmiami already excluded multiplier 13 under
weaker assumptions (04064dc23f2), used the paired cofactors for 23 and 31,
and certified the obstruction 17 for 264961 (645ee0ea690). Here the small
order table and those factors eliminate support size three throughout the
991/1783 branch and identify the forced support when four or five remain.
The binary-order, admissibility, and component lemmas are imported from the parent chain.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H1_R1
open Finset

private theorem factor_mem {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (primes : ∀ s∈l,s.Prime) (dvd : p∣l.prod) : p∈l := by
  induction l with
  | nil => exact False.elim (hp.not_dvd_one dvd)
  | cons s l ih =>
    rcases hp.dvd_mul.mp dvd with hs | hl
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (primes s (by simp))).mp hs))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => primes x (by simp [hx])) hl))

private theorem order_cert {p v : ℕ} (l : List ℕ) (hv : 0<v) (fac : v=l.prod)
    (primes : l.all (fun s => decide s.Prime)=true) (one : (2^v:ℕ)%p=1%p)
    (other : l.all (fun s => decide ((2^(v/s):ℕ)%p≠1%p))=true) : orderOf (2:ZMod p)=v := by
  have test (e : ℕ) : (2:ZMod p)^e=1 ↔ (2^e:ℕ)%p=1%p := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff' (2^e) 1 p)
  apply orderOf_eq_of_pow_and_pow_div_prime hv ((test _).2 one)
  intro s hp dvd eq
  have hin := factor_mem hp l (fun x hx => of_decide_eq_true (List.all_eq_true.mp primes x hx)) (fac ▸ dvd)
  exact (of_decide_eq_true (List.all_eq_true.mp other s hin)) ((test _).1 eq)

private theorem ord_2689 : orderOf (2:ZMod 2689)=224 :=
  order_cert [2, 2, 2, 2, 2, 7] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem ord_3329 : orderOf (2:ZMod 3329)=1664 :=
  order_cert [2, 2, 2, 2, 2, 2, 2, 13] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem ord_3457 : orderOf (2:ZMod 3457)=576 :=
  order_cert [2, 2, 2, 2, 2, 2, 3, 3] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem ord_4481 : orderOf (2:ZMod 4481)=560 :=
  order_cert [2, 2, 2, 2, 5, 7] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem ord_4993 : orderOf (2:ZMod 4993)=624 :=
  order_cert [2, 2, 2, 2, 3, 13] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem ord_6529 : orderOf (2:ZMod 6529)=102 :=
  order_cert [2, 3, 17] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem ord_7297 : orderOf (2:ZMod 7297)=3648 :=
  order_cert [2, 2, 2, 2, 2, 2, 3, 19] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem ord_7681 : orderOf (2:ZMod 7681)=3840 :=
  order_cert [2, 2, 2, 2, 2, 2, 2, 2, 3, 5] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem ord_7937 : orderOf (2:ZMod 7937)=3968 :=
  order_cert [2, 2, 2, 2, 2, 2, 2, 31] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem ord_9473 : orderOf (2:ZMod 9473)=2368 :=
  order_cert [2, 2, 2, 2, 2, 2, 37] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem ord_9601 : orderOf (2:ZMod 9601)=2400 :=
  order_cert [2, 2, 2, 2, 2, 3, 5, 5] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem ord_9857 : orderOf (2:ZMod 9857)=4928 :=
  order_cert [2, 2, 2, 2, 2, 2, 7, 11] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem ord_10369 : orderOf (2:ZMod 10369)=1296 :=
  order_cert [2, 2, 2, 2, 3, 3, 3, 3] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem ord_10753 : orderOf (2:ZMod 10753)=1792 :=
  order_cert [2, 2, 2, 2, 2, 2, 2, 2, 7] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem ord_11393 : orderOf (2:ZMod 11393)=5696 :=
  order_cert [2, 2, 2, 2, 2, 2, 89] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem ord_11777 : orderOf (2:ZMod 11777)=2944 :=
  order_cert [2, 2, 2, 2, 2, 2, 2, 23] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem ord_12161 : orderOf (2:ZMod 12161)=3040 :=
  order_cert [2, 2, 2, 2, 2, 5, 19] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem ord_12289 : orderOf (2:ZMod 12289)=6144 :=
  order_cert [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem ord_13313 : orderOf (2:ZMod 13313)=6656 :=
  order_cert [2, 2, 2, 2, 2, 2, 2, 2, 2, 13] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem ord_13441 : orderOf (2:ZMod 13441)=1680 :=
  order_cert [2, 2, 2, 2, 3, 5, 7] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem ord_13697 : orderOf (2:ZMod 13697)=6848 :=
  order_cert [2, 2, 2, 2, 2, 2, 107] (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem small_seed {r : ℕ} (rp : r.Prime) (lo : 2100≤r) (hi : r<14081) (res : r%128=1)
    (h128 : 128∣orderOf (2:ZMod r)) (h256 : ¬256∣orderOf (2:ZMod r))
    (h3 : ¬3∣orderOf (2:ZMod r)) :
    ∃ d, ((r=3329 ∧ d=13) ∨ (r=7937 ∧ d=31) ∨ (r=11777 ∧ d=23)) ∧ orderOf (2:ZMod r)=128*d := by
  obtain ⟨k,lk,hk,eq⟩ : ∃ k : ℕ, 17≤k ∧ k≤109 ∧ r=128*k+1 :=
    ⟨r/128,by omega,by omega,by omega⟩
  have cop : Nat.Coprime r (Nat.factorial 119) :=
    rp.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le.mpr (by omega)) (rp.dvd_factorial.mp h))
  have check : ∀ i : Fin 110, 17≤(i:ℕ) → Nat.Coprime (128*(i:ℕ)+1) (Nat.factorial 119) →
      128*(i:ℕ)+1=2689 ∨ 128*(i:ℕ)+1=3329 ∨ 128*(i:ℕ)+1=3457 ∨ 128*(i:ℕ)+1=4481 ∨ 128*(i:ℕ)+1=4993 ∨ 128*(i:ℕ)+1=6529 ∨ 128*(i:ℕ)+1=7297 ∨ 128*(i:ℕ)+1=7681 ∨ 128*(i:ℕ)+1=7937 ∨ 128*(i:ℕ)+1=9473 ∨ 128*(i:ℕ)+1=9601 ∨ 128*(i:ℕ)+1=9857 ∨ 128*(i:ℕ)+1=10369 ∨ 128*(i:ℕ)+1=10753 ∨ 128*(i:ℕ)+1=11393 ∨ 128*(i:ℕ)+1=11777 ∨ 128*(i:ℕ)+1=12161 ∨ 128*(i:ℕ)+1=12289 ∨ 128*(i:ℕ)+1=13313 ∨ 128*(i:ℕ)+1=13441 ∨ 128*(i:ℕ)+1=13697 := by decide +kernel
  have candidates : r=2689 ∨ r=3329 ∨ r=3457 ∨ r=4481 ∨ r=4993 ∨ r=6529 ∨ r=7297 ∨ r=7681 ∨ r=7937 ∨ r=9473 ∨ r=9601 ∨ r=9857 ∨ r=10369 ∨ r=10753 ∨ r=11393 ∨ r=11777 ∨ r=12161 ∨ r=12289 ∨ r=13313 ∨ r=13441 ∨ r=13697 := by
    rw [eq] at cop ⊢
    exact check ⟨k,by omega⟩ lk cop
  rcases candidates with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ord_2689] at h128
    exact False.elim (by revert h128; decide +kernel)
  · exact ⟨13,by decide,ord_3329⟩
  · rw [ord_3457] at h128
    exact False.elim (by revert h128; decide +kernel)
  · rw [ord_4481] at h128
    exact False.elim (by revert h128; decide +kernel)
  · rw [ord_4993] at h128
    exact False.elim (by revert h128; decide +kernel)
  · rw [ord_6529] at h128
    exact False.elim (by revert h128; decide +kernel)
  · rw [ord_7297] at h128
    exact False.elim (by revert h128; decide +kernel)
  · rw [ord_7681] at h256
    exact False.elim (by revert h256; decide +kernel)
  · exact ⟨31,by decide,ord_7937⟩
  · rw [ord_9473] at h128
    exact False.elim (by revert h128; decide +kernel)
  · rw [ord_9601] at h128
    exact False.elim (by revert h128; decide +kernel)
  · rw [ord_9857] at h128
    exact False.elim (by revert h128; decide +kernel)
  · rw [ord_10369] at h128
    exact False.elim (by revert h128; decide +kernel)
  · rw [ord_10753] at h256
    exact False.elim (by revert h256; decide +kernel)
  · rw [ord_11393] at h128
    exact False.elim (by revert h128; decide +kernel)
  · exact ⟨23,by decide,ord_11777⟩
  · rw [ord_12161] at h128
    exact False.elim (by revert h128; decide +kernel)
  · rw [ord_12289] at h256
    exact False.elim (by revert h256; decide +kernel)
  · rw [ord_13313] at h256
    exact False.elim (by revert h256; decide +kernel)
  · rw [ord_13441] at h128
    exact False.elim (by revert h128; decide +kernel)
  · rw [ord_13697] at h128
    exact False.elim (by revert h128; decide +kernel)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (adm_ge_2100)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2 (direct_order_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.Erdos1052H3R2H1
  (orderOf_two_bounds not_mod_of_witness)


private theorem extend {a d : ℕ} (ha : a%128=64) (cop : Nat.Coprime 64 d) (dv : d∣a) :
    2^(64*d)+1 ∣ 2^a+1 := by
  have h64 : 64∣a := by omega
  obtain ⟨s,hs⟩ := cop.mul_dvd_of_dvd_of_dvd h64 dv
  have odd : Odd s := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨t,ht⟩
    have big : 128∣a := ⟨d*t,by rw [hs,ht]; ring⟩
    omega
  have h := odd.nat_add_dvd_pow_add_pow (2^(64*d)) 1
  rwa [one_pow,←pow_mul,←hs] at h

private theorem extra {a r d : ℕ} {S : Finset ℕ} (c : ((r=3329 ∧ d=13) ∨ (r=7937 ∧ d=31) ∨ (r=11777 ∧ d=23))) (ha : a%128=64) (dv : d∣a)
    (forced : ∀ p : ℕ,p.Prime → p≠2 → p≠5 → p∣2^a+1 → p%3=2 → p∈S) :
    r∈S ∧ ∃ q ∈ S, q%3=2 ∧ q∣((2^(64*d)+1)/((2^64+1)*r)) ∧ q≠r ∧ q≠67280421310721 ∧ q≠137089 := by
  have cert : r.Prime ∧ r≠2 ∧ r≠5 ∧ r%3=2 ∧ r∣2^(64*d)+1 ∧
      ((2^(64*d)+1)/((2^64+1)*r)) %3=2 ∧ ((2^(64*d)+1)/((2^64+1)*r)) ∣ 2^(64*d)+1 ∧
      ¬2∣((2^(64*d)+1)/((2^64+1)*r)) ∧ ¬5∣((2^(64*d)+1)/((2^64+1)*r)) ∧ ¬r∣((2^(64*d)+1)/((2^64+1)*r)) ∧ ¬67280421310721∣((2^(64*d)+1)/((2^64+1)*r)) ∧ ¬137089∣((2^(64*d)+1)/((2^64+1)*r)) := by
    rcases c with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      exact ⟨by norm_num,by decide,by decide,by decide,by decide +kernel,by decide +kernel,
        by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  obtain ⟨rp,r2,r5,r3,rs,m3,cd,c2,c5,cr,cb,cq⟩ := cert
  have cop : Nat.Coprime 64 d := by
    rcases c with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  have power := extend ha cop dv
  obtain ⟨q,qp,qd,qr⟩ := exists_prime_mod3 (((2^(64*d)+1)/((2^64+1)*r))) m3
  exact ⟨forced r rp r2 r5 (rs.trans power) r3,q,
    forced q qp (fun h => c2 (h ▸ qd)) (fun h => c5 (h ▸ qd)) (qd.trans (cd.trans power)) qr,
    qr,qd,fun h => cr (h ▸ qd),fun h => cb (h ▸ qd),fun h => cq (h ▸ qd)⟩

private theorem no_3329 {S : Finset ℕ} (dom : ∀z∈S,S.card+3≤z)
    (cap : ∏ z∈S,((z:ℚ)+1)/((z:ℚ)-2-S.card)≤2101/2097) (four : 4≤S.card) : 3329∉S := by
  intro mem
  let w (z : ℕ) := ((z:ℚ)+1)/((z:ℚ)-2-S.card)
  have den (z) (hz : z∈S) : 0<(z:ℚ)-2-S.card := by
    have h : (S.card:ℚ)+3≤z := by exact_mod_cast dom z hz
    linarith
  have one (z) (hz : z∈S) : 1≤w z := by
    apply (le_div_iff₀ (den z hz)).2
    have pos : (0:ℚ)≤S.card := by positivity
    linarith
  have bound : w 3329 ≤ 2101/2097 := by
    calc
      w 3329 ≤ ∏ z∈S,w z := by
        rw [←Finset.mul_prod_erase S w mem]
        exact le_mul_of_one_le_right (le_trans zero_le_one (one _ mem))
          (Finset.one_le_prod (fun z hz => one z (Finset.mem_of_mem_erase hz)))
      _ ≤ _ := cap
  have close := (div_le_iff₀ (den _ mem)).mp bound
  have big : (4:ℚ)≤S.card := by exact_mod_cast four
  linarith only [close,big]

private theorem group4 {S : Finset ℕ} {r d q : ℕ} (c : ((r=3329 ∧ d=13) ∨ (r=7937 ∧ d=31) ∨ (r=11777 ∧ d=23)))
    (qm : q∈S) (rm : r∈S) (bm : 67280421310721∈S) (qm' : 137089∈S)
    (qr : q≠r) (qb : q≠67280421310721) (qq : q≠137089) :
    ({q,r,67280421310721,137089} : Finset ℕ) ⊆ S ∧
    ({q,r,67280421310721,137089} : Finset ℕ).card = 4 := by
  constructor
  · simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using
      (show q∈S ∧ r∈S ∧ 67280421310721∈S ∧ 137089∈S from ⟨qm,rm,bm,qm'⟩)
  · rcases c with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
      simp [Finset.card_insert_of_notMem, qr,qb,qq]

private theorem consequences {n r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (dom : ∀z∈S,128≤z ∧ S.card+3≤z)
    (cap : ∏ z∈S,((z:ℚ)+1)/((z:ℚ)-2-S.card)≤2101/2097)
    (five : 5∣n) (no17 : ¬17∣n) (rs : r∈S) (seed : r∣2^padicValNat 2 n+1)
    (ha : padicValNat 2 n%128=64) (no3 : ¬3∣padicValNat 2 n) (bm : 67280421310721∈S)
    (qm' : 137089∈S) (large : 14081≤r → 4≤S.card) :
    4≤S.card ∧ ¬13∣padicValNat 2 n ∧
    (23∣padicValNat 2 n → 5≤S.card ∧ 264961∈S ∧ 11777∈S ∧
      ∃q∈S, q%3=2 ∧ q∣((2^(64*23)+1)/((2^64+1)*11777)) ∧ q≠11777 ∧ q≠67280421310721 ∧ q≠137089) ∧
    (31∣padicValNat 2 n → ∃q∈S, q%3=2 ∧ q∣((2^(64*31)+1)/((2^64+1)*7937)) ∧
      ({q,7937,67280421310721,137089} : Finset ℕ) ⊆ S ∧
      ({q,7937,67280421310721,137089} : Finset ℕ).card=4) := by
  classical
  let a := padicValNat 2 n
  change a%128=64 at ha
  have h2 : 2∣n := dvd_of_one_le_padicValNat (show 1≤a by omega)
  obtain ⟨K,K',P,hP,hK,_,_,bal,mem⟩ := setup7 hn hS h2
  obtain ⟨S1,S5,S2,_,_,_,_,_⟩ := facts hP hK bal
  have small (p : ℕ) (lt : p<128) : p∉S := fun h => (Nat.not_le.mpr lt) (dom p h).1
  have m5 := (mem 5).mpr ⟨by norm_num,by decide,five,small _ (by decide)⟩
  have forced (p : ℕ) (hp : p.Prime) (h2 : p≠2) (h5 : p≠5) (dv : p∣2^a+1) (res : p%3=2) :
      p∈S := by
    by_contra out
    exact h5 (S2 3 (by norm_num) (by decide) (small _ (by decide)) p (S5 p hp h2 out dv)
      5 m5 (by omega) (by decide))
  have four : 4≤S.card := by
    by_contra! short
    have hi : r<14081 := by by_contra! big; exact (Nat.not_le.mpr short) (large big)
    have rp := ((hS r).mp rs).1
    have lo := adm_ge_2100 (fun z hz => ⟨((hS z).mp hz).1,dom z hz⟩) cap r rs
    have gt : 2<r := by omega
    have shape : a=2^6*(2*(a/128)+1) := by norm_num; omega
    have dd := direct_order_dvd (k:=6) rp gt ⟨_,shape⟩ seed
    norm_num at dd
    obtain ⟨h128,h256,hodd⟩ := orderOf_two_bounds rp gt (show Odd (2*(a/128)+1) from ⟨_,rfl⟩) shape seed
    obtain ⟨d,c,eq⟩ := small_seed rp lo hi (by omega) h128 h256 (hodd 3 (by decide) no3)
    have dodd : d%2=1 := by rcases c with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
    have dv : d∣a := by
      by_contra notdvd
      exact hodd d dodd notdvd (eq ▸ dvd_mul_left d 128)
    obtain ⟨rm,q,qm,_,_,qr,qb,qq⟩ := extra c ha dv forced
    obtain ⟨sub,len⟩ := group4 c qm rm bm qm' qr qb qq
    exact (Nat.not_le.mpr short) (len ▸ Finset.card_le_card sub)
  refine ⟨four,?_,?_,?_⟩
  · intro dv
    exact no_3329 (fun z hz => (dom z hz).2) cap four
      (extra (r:=3329) (d:=13) (Or.inl ⟨rfl,rfl⟩) ha dv forced).1
  · intro dv
    have c : ((11777=3329 ∧ 23=13) ∨ (11777=7937 ∧ 23=31) ∨ (11777=11777 ∧ 23=23)) := Or.inr (Or.inr ⟨rfl,rfl⟩)
    obtain ⟨rm,q,qm,qres,qd,qr,qb,qq⟩ := extra c ha dv forced
    have marker : 264961∈S := by
      by_contra out
      have sd : 264961∣2^a+1 :=
        (show 264961∣2^(64*23)+1 by decide +kernel).trans (extend ha (by decide) dv)
      have pm := S5 264961 (by norm_num) (by decide) out sd
      have sm := S1 17 (by norm_num) (by decide) (small _ (by decide)) 264961 pm (by decide)
      exact no17 ((mem _).mp sm).2.2.1
    obtain ⟨sub,len⟩ := group4 c qm rm bm qm' qr qb qq
    have outside : 264961∉({q,11777,67280421310721,137089}:Finset ℕ) := by
      have ne : 264961≠q := by intro h; rw [← h] at qres; contradiction
      simp [ne]
    have sized := Finset.card_le_card (Finset.insert_subset marker sub)
    rw [Finset.card_insert_of_notMem outside,len] at sized
    exact ⟨sized,marker,rm,q,qm,qres,qd,qr,qb,qq⟩
  · intro dv
    have c : ((7937=3329 ∧ 31=13) ∨ (7937=7937 ∧ 31=31) ∨ (7937=11777 ∧ 31=23)) := Or.inr (Or.inl ⟨rfl,rfl⟩)
    obtain ⟨rm,q,qm,qres,qd,qr,qb,qq⟩ := extra c ha dv forced
    exact ⟨q,qm,qres,qd,group4 c qm rm bm qm' qr qb qq⟩

def H1 : Prop :=
  ∀ r : ℕ,
    ∃ A : ℕ, ∀ n a : ℕ, a = padicValNat 2 n → Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ a → a % 64 ≠ 32 → 31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 64 ≤ a →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ a + 1 →
      a % 128 = 64 → ¬ 3 ∣ a →
      67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
      8 ∣ n.factorization 67280421310721 →
      n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
      Odd (n.factorization 274177) → 137089 ∈ S → 8 ∣ n.factorization 137089 →
      n.factorization 137089 % 32 ≠ 16 → n.factorization 137089 % 256 ≠ 128 →
      (274177 ∉ S → ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 274177 ∧ p ≠ 137089 ∧
        137089 ∣ 1 + p ^ n.factorization p) →
      ¬13∣a → S.card = 4 → ¬23∣a →
      (31∣a → ∃ q : ℕ, q%3=2 ∧ q∣(2^(64*31)+1)/((2^64+1)*7937) ∧
        S={q,7937,67280421310721,137089}) → a ≤ A

def H2 : Prop :=
  ∀ r : ℕ,
    ∃ A : ℕ, ∀ n a : ℕ, a = padicValNat 2 n → Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ a → a % 64 ≠ 32 → 31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 64 ≤ a →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ a + 1 →
      a % 128 = 64 → ¬ 3 ∣ a →
      67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
      8 ∣ n.factorization 67280421310721 →
      n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
      Odd (n.factorization 274177) → 137089 ∈ S → 8 ∣ n.factorization 137089 →
      n.factorization 137089 % 32 ≠ 16 → n.factorization 137089 % 256 ≠ 128 →
      (274177 ∉ S → ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 274177 ∧ p ≠ 137089 ∧
        137089 ∣ 1 + p ^ n.factorization p) →
      ¬13∣a → 5 ≤ S.card →
      (23∣a → 264961∈S ∧ 4∣n.factorization 264961 ∧ n.factorization 264961%32≠16 ∧
        n.factorization 264961%128≠64 ∧ n.factorization 264961%256≠128 ∧ 11777∈S ∧ ∃ q∈S, q%3=2 ∧
        q∣(2^(64*23)+1)/((2^64+1)*11777) ∧ q≠11777 ∧ q≠67280421310721 ∧ q≠137089) →
      (31∣a → ∃ q∈S, q%3=2 ∧ q∣(2^(64*31)+1)/((2^64+1)*7937) ∧
        ({q,7937,67280421310721,137089} : Finset ℕ) ⊆ S) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1.H1 := by
  intro one many r
  obtain ⟨A,b1⟩ := one r
  obtain ⟨B,b2⟩ := many r
  refine ⟨max A B,?_⟩
  intro n hn hnsq S hS dom cap h4 h3 h5 h7 h19 hN h16 h64mod h31 hlo
    h223 h991 h1783 hamin thick card rs seed ha no3 bm split card2 e8 e32 e128
    odd qm' m8 m32 m256 supp hcard3 large
  have no17 : ¬17∣n := by
    intro dv
    exact (by decide : ¬ ((17:ℕ)=2 ∨ 17=3 ∨ 17=5 ∨ 17=7 ∨ 17=19 ∨ 17=31 ∨ 17=223 ∨ 17=991 ∨ 17=1783))
      (hlo 17 (by norm_num) dv (by decide))
  obtain ⟨four,d13,d23,d31⟩ := consequences hn hS dom cap h5 no17 rs seed ha no3 bm qm' large
  by_cases eq : S.card=4
  · apply le_trans _ (le_max_left A B)
    apply b1 n (padicValNat 2 n) rfl hn hnsq S hS dom cap h4 h3 h5 h7 h19 hN h16 h64mod h31 hlo
      h223 h991 h1783 hamin thick card rs seed ha no3 bm split card2 e8 e32 e128
      odd qm' m8 m32 m256 supp d13 eq
    · intro dv
      have h := (d23 dv).1
      exact (by rw [eq]; decide : ¬ 5≤S.card) h
    · intro dv
      obtain ⟨q,_,res,qd,sub,size⟩ := d31 dv
      exact ⟨q,res,qd,(Finset.eq_of_subset_of_card_le sub (by rw [size,eq])).symm⟩
  · apply le_trans _ (le_max_right A B)
    apply b2 n (padicValNat 2 n) rfl hn hnsq S hS dom cap h4 h3 h5 h7 h19 hN h16 h64mod h31 hlo
      h223 h991 h1783 hamin thick card rs seed ha no3 bm split card2 e8 e32 e128
      odd qm' m8 m32 m256 supp d13 (by clear * - four eq; omega)
    · intro dv
      obtain ⟨_,mark,rest⟩ := d23 dv
      have bdiv : 264961∣n := (dvd_pow_self 264961 (by decide : 2≠0)).trans ((hS _).mp mark).2.2
      have obs {d q : ℕ} := not_mod_of_witness (d:=d) (q:=q) hn (by norm_num : Nat.Prime 264961) bdiv
      have one := obs (d:=1) (q:=17) (by norm_num) (by decide) (by decide) (by decide) hlo (by decide)
      have two := obs (d:=2) (q:=13) (by norm_num) (by decide) (by decide) (by decide) hlo (by decide)
      refine ⟨mark,by clear * - one two; omega,?_,?_,?_,rest⟩
      · exact obs (d:=16) (q:=1601) (by norm_num) (by decide) (by decide) (by decide) hlo (by decide +kernel)
      · exact obs (d:=64) (q:=769) (by norm_num) (by decide) (by decide) (by decide) hlo (by decide +kernel)
      · exact obs (d:=128) (q:=257) (by norm_num) (by decide) (by decide) (by decide) hlo (by decide +kernel)
    · intro dv
      obtain ⟨q,mem,res,qd,sub,_⟩ := d31 dv
      exact ⟨q,mem,res,qd,sub⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H1_R1
