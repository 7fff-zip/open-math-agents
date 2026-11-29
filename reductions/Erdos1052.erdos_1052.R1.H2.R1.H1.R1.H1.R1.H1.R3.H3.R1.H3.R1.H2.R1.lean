import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
The normalized binary seed is three modulo eight and has a prime divisor t
in the same residue class. If t is two modulo three, t itself reserves a
factor in the balance. Otherwise the odd part of t+1 is two modulo three
and has a prime divisor d in that class. On removing t, d remains in the
support and divides no remaining successor. The order of two modulo t
bounds the change in the product of successor ratios.

The first numerical hypothesis treats a single factor of three in d+1.
The second treats d+1 divisible by nine.
The component equations are those of MacChan1203 in PR 56537.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1
open Finset

def H1 : Prop :=
  ∀ (Q : Finset ℕ) (d N : ℕ),
    (∀ p∈Q, p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) →
    d∈Q → d%3=2 → (d+1).factorization 3=1 →
    d*(∏ p∈Q,(p+1)) ∣ 2^N*81*(∏ p∈Q,p) →
    (243/128:ℚ)*((2^90:ℚ)/(2^90+1)) ≤ (∏ p∈Q, (((p:ℚ)+1)/p)) →
    (∏ p∈Q, (((p:ℚ)+1)/p)) < (243/128:ℚ) → False

def H2 : Prop :=
  ∀ (Q : Finset ℕ) (d N : ℕ),
    (∀ p∈Q, p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) →
    d∈Q → d%3=2 → 2≤(d+1).factorization 3 →
    d*(∏ p∈Q,(p+1)) ∣ 2^N*81*(∏ p∈Q,p) →
    (243/128:ℚ)*((2^90:ℚ)/(2^90+1)) ≤ (∏ p∈Q, (((p:ℚ)+1)/p)) →
    (∏ p∈Q, (((p:ℚ)+1)/p)) < (243/128:ℚ) → False

theorem prod_primes_dvd (S : Finset ℕ) (b : ℕ)
    (hprime : ∀ s ∈ S, s.Prime) (hdvd : ∀ s ∈ S, s ∣ b) :
    (∏ s ∈ S, s) ∣ b := by
  by_cases hb : b = 0
  · simp [hb]
  have hsub : S ⊆ b.primeFactors := fun s hs =>
    Nat.mem_primeFactors.mpr ⟨hprime s hs, hdvd s hs, hb⟩
  exact (Finset.prod_dvd_prod_of_subset S b.primeFactors (fun s => s) hsub).trans
    (Nat.prod_primeFactors_dvd b)

theorem locked_divisibility (P S D : Finset ℕ) (B K : ℕ)
    (hS : S ⊆ P) (hD : D ⊆ P) (hprime : ∀ p ∈ P, p.Prime)
    (hroot : ∀ s ∈ S, s ∣ B) (hedge : ∀ d ∈ D, ∃ s ∈ S, d ∣ s+1)
    (heq : B*(∏ p ∈ P, (p+1)) = K*(∏ p ∈ P, p)) :
    (∏ d ∈ D, d)*(∏ s ∈ P \ S, (s+1)) ∣ K*(∏ s ∈ P \ S, s) := by
  obtain ⟨b, hb⟩ := prod_primes_dvd S B (fun s hs => hprime s (hS hs)) hroot
  have hdonor : ∀ d ∈ D, d ∣ ∏ s ∈ S, (s+1) := by
    intro d hd
    obtain ⟨s, hs, hds⟩ := hedge d hd
    exact hds.trans (Finset.dvd_prod_of_mem (fun t : ℕ => t+1) hs)
  obtain ⟨c, hc⟩ := prod_primes_dvd D _ (fun d hd => hprime d (hD hd)) hdonor
  have hpos : 0 < ∏ s ∈ S, s := Finset.prod_pos (fun s hs => (hprime s (hS hs)).pos)
  refine ⟨b*c, Nat.eq_of_mul_eq_mul_left hpos ?_⟩
  calc
    (∏ s ∈ S, s) * (K * ∏ s ∈ P \ S, s) =
        K * ((∏ s ∈ P \ S, s) * ∏ s ∈ S, s) := by ac_rfl
    _ = K * ∏ p ∈ P, p := by rw [Finset.prod_sdiff hS]
    _ = B * ∏ p ∈ P, (p+1) := heq.symm
    _ = ((∏ s ∈ S, s)*b) * ((∏ s ∈ P \ S, (s+1))*((∏ d ∈ D, d)*c)) := by
      rw [hb, ← hc, Finset.prod_sdiff hS]
    _ = (∏ s ∈ S, s) * (((∏ d ∈ D, d)*(∏ s ∈ P \ S, (s+1))) * (b*c)) := by ac_rfl

theorem locked_weight {a H : ℕ} {P S : Finset ℕ} (sub : S ⊆ P) (card : S.card ≤ 3)
    (large_root : ∀ t ∈ S, 8*(H+1) ≤ t) (large : 7 ≤ a) (hx : 8*(H+1) ≤ 2^a)
    (hH : 0 < H) (nonzero : ∀ p ∈ P, 0 < p)
    (balance : (2^a+1)*(∏ p ∈ P, (p+1)) = 2^(a-7)*243*(∏ p ∈ P, p)) :
    (243/128 : ℚ)*((H:ℚ)/(H+1)) ≤ (∏ p ∈ P \ S, (((p:ℚ)+1)/p)) ∧
      (∏ p ∈ P \ S, (((p:ℚ)+1)/p)) < (243/128 : ℚ) := by
  classical
  let f := fun p : ℕ => ((p:ℚ)+1)/p
  let g := fun p : ℕ => (p:ℚ)/(p+1)
  let D : ℚ := ∏ p ∈ P, (p:ℚ)
  let N : ℚ := ∏ p ∈ P, ((p:ℚ)+1)
  have dpos : 0 < D := prod_pos fun p hp => (by exact_mod_cast nonzero p hp)
  have x0 : 0 < (2:ℚ)^a := by positivity
  have double : (2:ℚ)^a = 128*(2:ℚ)^(a-7) := by
    conv_lhs => rw [show a=7+(a-7) by omega,pow_add]
    norm_num
  have eq : ((2:ℚ)^a+1)*N = (2:ℚ)^(a-7)*243*D := by
    have cast := congrArg (fun z : ℕ => (z:ℚ)) balance
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,Nat.cast_one,
      Nat.cast_ofNat,N,D] using cast
  have weight : (∏ p ∈ P, f p) = (243/128 : ℚ)*((2:ℚ)^a/((2:ℚ)^a+1)) := by
    dsimp [f]
    rw [prod_div_distrib]
    change N/D = _
    field_simp
    linear_combination 128*eq - 243*D*double
  have cancel : (∏ p ∈ P, f p)*(∏ p ∈ S, g p) = ∏ p ∈ P \ S, f p := by
    rw [← prod_sdiff (f := f) sub, mul_assoc, ← prod_mul_distrib]
    have factors : ∀ p ∈ S, f p*g p=1 := by
      intro p hp
      have pp : (0 : ℚ) < p := by exact_mod_cast nonzero p (sub hp)
      dsimp [f,g]
      field_simp
    rw [prod_eq_one factors,mul_one]
  let B := 8*((H:ℚ)+1)
  let b := B/(B+1)
  have Bpos : 0 < B := by dsimp [B]; positivity
  have bpos : 0 ≤ b := by dsimp [b]; positivity
  have b1 : b ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have mono {z : ℚ} (hz : B ≤ z) : b ≤ z/(z+1) := by
    dsimp [b]
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  have base : b ≤ (2:ℚ)^a/((2:ℚ)^a+1) := mono (by dsimp [B]; exact_mod_cast hx)
  have removed : b^3 ≤ ∏ p ∈ S, g p := calc
    b^3 ≤ b^S.card := pow_le_pow_of_le_one bpos b1 card
    _ = ∏ _p ∈ S, b := (prod_const _).symm
    _ ≤ ∏ p ∈ S, g p := Finset.prod_le_prod (fun _ _ => bpos)
      (fun p hp => mono (by dsimp [B]; exact_mod_cast large_root p hp))
  have four : (H:ℚ)/(H+1) ≤ b^4 := by
    dsimp [b,B]
    rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity),← sub_nonneg]
    ring_nf
    positivity
  change _ ≤ (∏ p ∈ P \ S, f p) ∧ (∏ p ∈ P \ S, f p) < _
  constructor
  · rw [← cancel,weight,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply four.trans
    rw [show b^4=b*b^3 by ring]
    exact mul_le_mul base removed (pow_nonneg bpos _) (by positivity)
  · have monoP : (∏ p ∈ P \ S, f p) ≤ ∏ p ∈ P, f p := by
      apply prod_le_prod_of_subset_of_one_le (sdiff_subset (s:=P) (t:=S))
        (fun p _ => by dsimp [f]; positivity)
      intro p hp _
      exact (one_le_div (by exact_mod_cast nonzero p hp)).mpr (by linarith)
    rw [weight] at monoP
    apply monoP.trans_lt
    have frac : (2:ℚ)^a/((2:ℚ)^a+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith

theorem donors_stay {D Q : Finset ℕ} {N : ℕ}
    (donors : ∀ d ∈ D, d.Prime ∧ 3 < d)
    (support : ∀ p ∈ Q, p.Prime)
    (dv : (∏ d ∈ D, d)*(∏ p ∈ Q, (p+1)) ∣ 2^N*3^4*(∏ p ∈ Q, p)) : D ⊆ Q := by
  intro d hd
  obtain ⟨prime,big⟩ := donors d hd
  have raw : d ∣ 2^N*3^4*(∏ p ∈ Q,p) :=
    (dvd_prod_of_mem (fun p : ℕ => p) hd).trans ((dvd_mul_right _ _).trans dv)
  rcases prime.dvd_mul.mp raw with bad | good
  · rcases prime.dvd_mul.mp bad with h | h
    · have bound := Nat.le_of_dvd (by decide : 0<2) (prime.dvd_of_dvd_pow h)
      omega
    · have bound := Nat.le_of_dvd (by decide : 0<3) (prime.dvd_of_dvd_pow h)
      omega
  · obtain ⟨p,hp,fac⟩ := (prime.prime.dvd_finsetProd_iff _).mp good
    exact ((Nat.prime_dvd_prime_iff_eq prime (support p hp)).mp fac).symm ▸ hp

theorem merged_balance {a x y C D : ℕ} {L R : Finset ℕ}
    (seed : 2^a+1 = 3*(x*y)) (disj : Disjoint L R)
    (cd : C*D = 2^(a-7)*81)
    (left : x*(∏ p ∈ L,(p+1)) = C*(∏ p ∈ L,p))
    (right : y*(∏ p ∈ R,(p+1)) = D*(∏ p ∈ R,p)) :
    (2^a+1)*(∏ p ∈ L∪R,(p+1)) = 2^(a-7)*243*(∏ p ∈ L∪R,p) := by
  rw [seed, Finset.prod_union disj, Finset.prod_union disj]
  calc
    _ = 3*((x*(∏ p ∈ L,(p+1)))*(y*(∏ p ∈ R,(p+1)))) := by ring
    _ = 3*(C*D)*((∏ p ∈ L,p)*(∏ p ∈ R,p)) := by rw [left,right]; ring
    _ = _ := by rw [cd]; ring

theorem seed_prime_order {b t : ℕ} {P : Finset ℕ}
    (large : 9≤b) (pb : b.Prime) (pt : t.Prime) (root : t∣(2^b+1)/3)
    (pr : ∀ p∈P,p.Prime ∧ 3<p)
    (balance : (2^b+1)*(∏p∈P,(p+1))=2^(b-7)*243*(∏p∈P,p)) :
    t ∈ P ∧ 3<t ∧ orderOf (2:ZMod t)=2*b ∧ 2*b∣t-1 := by
  have ob := pb.odd_of_ne_two (by omega)
  obtain ⟨C, eq, hm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod (z:=2) ob
  rw [Nat.add_comm 1 (2^b)] at eq
  change 2^b+1=3*C at eq
  have cofactor : (2^b+1)/3=C := by omega
  rw [cofactor] at root
  have ts : t∣2^b+1 := by rw [eq]; exact root.trans (dvd_mul_left ..)
  have t2 : t≠2 := by
    rintro rfl
    obtain ⟨k,hk⟩ := Even.pow_of_ne_zero (by decide : Even (2:ℕ)) pb.ne_zero
    omega
  have t3 : t≠3 := by
    rintro rfl
    have rem : C%3=b%3 := hm
    have db : 3∣b := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pb).mp db
    omega
  have tall : 3<t := by have := pt.two_le; omega
  have member : t∈P := by
    have dv := dvd_mul_of_dvd_left ts (∏ p ∈ P, (p+1))
    rw [balance] at dv
    rcases pt.dvd_mul.mp dv with d | d
    · rcases pt.dvd_mul.mp d with dd | dd
      · have := Nat.le_of_dvd (by decide : 0<2) (pt.dvd_of_dvd_pow dd)
        omega
      · change t ∣ 3^5 at dd
        have h := Nat.le_of_dvd (by decide : 0<3) (pt.dvd_of_dvd_pow dd)
        omega
    · obtain ⟨p,pm,dp⟩ := (pt.prime.dvd_finsetProd_iff _).mp d
      simpa only [(Nat.prime_dvd_prime_iff_eq pt (pr p pm).1).mp dp] using pm
  let : Fact t.Prime := ⟨pt⟩
  have seed := (ZMod.natCast_eq_zero_iff _ _).2 ts
  push_cast at seed
  have orderb : orderOf (-2 : ZMod t) = b := by
    have hpow : (-2 : ZMod t)^b=1 := by rw [ob.neg_pow]; linear_combination -seed
    rcases pb.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with one | self
    · have h := pow_orderOf_eq_one (-2 : ZMod t)
      rw [one,pow_one] at h
      have d3 : t∣3 := (ZMod.natCast_eq_zero_iff 3 t).mp (by push_cast; linear_combination -h)
      exact False.elim ((Nat.not_le_of_gt tall) (Nat.le_of_dvd (by decide : 0<3) d3))
    · exact self
  have order1 : orderOf (-1 : ZMod t)=2 := (CharP.orderOf_eq_two_iff t t2).2 rfl
  have cp : (orderOf (-1:ZMod t)).Coprime (orderOf (-2:ZMod t)) := by
    rw [order1,orderb]; exact ob.coprime_two_left
  have horder := (Commute.all (-1:ZMod t) (-2:ZMod t)).orderOf_mul_eq_mul_orderOf_of_coprime cp
  have ord : orderOf (2:ZMod t)=2*b := by simpa only [neg_mul_neg,one_mul,order1,orderb] using horder
  have nz : (2 : ZMod t)≠0 := by
    intro h
    have d2 : t∣2 := (ZMod.natCast_eq_zero_iff 2 t).mp (by push_cast; exact h)
    have := Nat.le_of_dvd (by decide : 0<2) d2
    omega
  have bd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  exact ⟨member,tall,ord,ord ▸ bd⟩

/-- A divisor inherits the congruence 1 from all of its prime factors. -/
theorem one_mod_of_prime_factors {d n : ℕ} (nz : n≠0)
    (pr : ∀ t : ℕ, t.Prime → t∣n → Nat.ModEq d t 1) : Nat.ModEq d n 1 := by
  induction n using induction_on_primes with
  | zero => contradiction
  | one => rfl
  | prime_mul p n pp ih =>
    have hn := ih (by intro h; simp [h] at nz)
      (fun t pt dv => pr t pt (dv.trans (dvd_mul_left n p)))
    simpa only [mul_one] using (pr p pp (dvd_mul_right p n)).mul hn

theorem immediate_donor {q : ℕ} (hq3 : q%3=1) (hq8 : q%8=3) :
    ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ r%3=2 ∧ r ∣ (q+1)/4 ∧ r ∣ q+1 := by
  let u := (q+1)/4
  have ur : u%3=2 := by dsimp [u]; omega
  obtain ⟨r,hr,hd,h3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 u ur
  have odd : ¬2 ∣ u := by dsimp [u]; omega
  have not2 : r ≠ 2 := fun e => odd (e ▸ hd)
  exact ⟨r,hr,by have := hr.two_le; omega,h3,hd,hd.trans ⟨4,by dsimp [u]; omega⟩⟩

theorem prime_eight {q a : ℕ} (hq : q.Prime) (q2 : q ≠ 2) (oa : Odd a)
    (h : q ∣ 2^a+1) : q%8=1 ∨ q%8=3 := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨k,hk⟩ := oa
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at eq
  apply (ZMod.exists_sq_eq_neg_two_iff q2).mp
  refine ⟨(2:ZMod q)^(k+1), ?_⟩
  rw [← pow_add, show k+1+(k+1)=a+1 by omega,pow_succ]
  linear_combination -2*eq

theorem charged_seed_or_child {a : ℕ} {P : Finset ℕ} (large : 9 ≤ a) (pa : a.Prime)
    (pr : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(∏ p ∈ P,(p+1)) = 2^(a-7)*243*(∏ p ∈ P,p)) :
    (∃ t ∈ P, t ∣ (2^a+1)/3 ∧ t%3=2) ∨
    (∃ t ∈ P, t ∣ (2^a+1)/3 ∧ ∃ d ∈ P, d%3=2 ∧ d ∣ t+1) := by
  classical
  let C := (2^a+1)/3
  have odd := pa.odd_of_ne_two (by omega)
  have dv : 3 ∣ 2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  have seed : 2^a+1=3*C := (Nat.mul_div_cancel' dv).symm
  have eight : 8 ∣ 2^a := (show 2^3 ∣ 2^a from pow_dvd_pow 2 (by omega))
  have cm : C%8=3 := by omega
  have exists_three : ∃ t : ℕ, t.Prime ∧ t ∣ C ∧ t%8=3 := by
    by_contra! none
    have one : Nat.ModEq 8 C 1 := by
      apply one_mod_of_prime_factors (by omega : C≠0)
      intro t pt dt
      have h := seed_prime_order large pa pt dt pr balance
      have dt' : t ∣ 2^a+1 := seed ▸ dt.trans (dvd_mul_left C 3)
      exact (prime_eight pt (by have := h.2.1; omega) odd dt').resolve_right (none t pt dt)
    change C%8=1 at one
    omega
  obtain ⟨t,pt,dt,t8⟩ := exists_three
  obtain ⟨tm,big,_,_⟩ := seed_prime_order large pa pt dt pr balance
  by_cases t2 : t%3=2
  · exact Or.inl ⟨t,tm,dt,t2⟩
  have nz : ¬3 ∣ t := fun h => (by omega : 3 ≠ t) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pt).mp h)
  have t1 : t%3=1 := by omega
  obtain ⟨d,pd,lo,d3,_,div⟩ := immediate_donor t1 t8
  have toRight := div.trans ((Finset.dvd_prod_of_mem (fun p : ℕ => p+1) tm).trans
    (dvd_mul_left (∏ p ∈ P, (p+1)) (2^a+1)))
  rw [balance] at toRight
  rcases pd.dvd_mul.mp toRight with h | h
  · rcases pd.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide : 0<2) (pd.dvd_of_dvd_pow h)
      omega
    · change d ∣ 3^5 at h
      have := Nat.le_of_dvd (by decide : 0<3) (pd.dvd_of_dvd_pow h)
      omega
  · obtain ⟨s,sm,ds⟩ := (pd.prime.dvd_finsetProd_iff _).mp h
    have dm : d ∈ P := (Nat.prime_dvd_prime_iff_eq pd (pr s sm).1).mp ds ▸ sm
    exact Or.inr ⟨t,tm,dt,d,dm,d3,div⟩

theorem one_reserved {a H : ℕ} {P : Finset ℕ}
    (hH : 0 < H) (large : 4*(H+1) ≤ a) (odd : Odd a)
    (allowed : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547}:Finset ℕ))
    (balance : (2^a+1)*(∏ p ∈ P, (p+1)) = 2^(a-7)*243*(∏ p ∈ P,p))
    (sizes : ∀ s ∈ P, s ∣ (2^a+1)/3 → 2*a+1 ≤ s)
    (cases : (∃ t ∈ P, t ∣ (2^a+1)/3 ∧ t%3=2) ∨
      (∃ t ∈ P, t ∣ (2^a+1)/3 ∧ ∃ d ∈ P, d%3=2 ∧ d ∣ t+1)) :
    ∃ Q ⊆ P, ∃ d ∈ Q, d%3=2 ∧
      d*(∏ p ∈ Q, (p+1)) ∣ 2^(a-7)*3^4*(∏ p ∈ Q,p) ∧
      (243/128 : ℚ)*((H:ℚ)/(H+1)) ≤ (∏ p ∈ Q, (((p:ℚ)+1)/p)) ∧
      (∏ p ∈ Q, (((p:ℚ)+1)/p)) < (243/128 : ℚ) := by
  classical
  have dv3 : 3 ∣ 2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  have eq3 : 2^a+1 = 3*((2^a+1)/3) := (Nat.mul_div_cancel' dv3).symm
  have normal : ((2^a+1)/3)*(∏ p ∈ P, (p+1)) = (2^(a-7)*3^4)*(∏ p ∈ P,p) := by
    apply Nat.eq_of_mul_eq_mul_left (n:=3) (by decide)
    rw [eq3] at balance
    linear_combination balance
  have power : 8*(H+1) ≤ 2^a := by
    have before : a-1 < 2^(a-1) := Nat.lt_two_pow_self
    have eqpow : 2^a = 2^(a-1)*2 := by conv_lhs => rw [show a=a-1+1 by omega,pow_succ]
    omega
  have interval (S : Finset ℕ) (sub : S ⊆ P) (card : S.card ≤ 3)
      (big : ∀ t ∈ S, 8*(H+1) ≤ t) :=
    locked_weight (H:=H) sub card big (by omega : 7 ≤ a) power hH
      (fun p hp => (allowed p hp).1.pos) balance
  rcases cases with ⟨t, ht, root, charge⟩ | ⟨t, ht, root, d, hd, charge, edge⟩
  · refine ⟨P,subset_rfl,t,ht,charge,?_,?_⟩
    · rw [← normal]
      exact Nat.mul_dvd_mul root dvd_rfl
    · simpa using interval ∅ (empty_subset P) (by simp) (by simp)
  · let S : Finset ℕ := {t}
    let D : Finset ℕ := {d}
    have ss : S ⊆ P := singleton_subset_iff.mpr ht
    have ds : D ⊆ P := singleton_subset_iff.mpr hd
    have divisible := locked_divisibility P S D ((2^a+1)/3) (2^(a-7)*3^4) ss ds
      (fun p hp => (allowed p hp).1) (by simpa [S] using root)
      (by simpa [D,S] using edge) normal
    have stay := donors_stay
      (fun p hp => ⟨(allowed p (ds hp)).1,(allowed p (ds hp)).2.1⟩)
      (fun p hp => (allowed p (mem_sdiff.mp hp).1).1) divisible
    refine ⟨P \ S,sdiff_subset,d,stay (by simp [D]),charge,?_,?_⟩
    · simpa [D] using divisible
    · apply interval S ss (by simp [S])
      intro z hz
      have zt : z=t := by simpa [S] using hz
      have := sizes t ht root
      omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1.H2 := by
  intro one two
  let H : ℕ := 2^90
  refine ⟨4*(H+1)-1,?_⟩
  intro a x y C D L R nine odd pa _ _ seed disj pr cd _ left right
  by_contra! big
  let P := L∪R
  have bal := merged_balance seed disj cd left right
  have allowed : ∀ p∈P,p.Prime ∧ 3<p := fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩
  have sizes (s : ℕ) (hs : s∈P) (dv : s∣(2^a+1)/3) : 2*a+1 ≤ s := by
    obtain ⟨_,hi,_,div⟩ := seed_prime_order nine pa (pr s hs).1 dv allowed bal
    have := Nat.le_of_dvd (by omega : 0<s-1) div
    omega
  obtain ⟨Q,sub,d,hd,charged,divides,lower,upper⟩ := one_reserved (H:=H) (by decide)
    (by omega) odd pr bal sizes (charged_seed_or_child nine pa allowed bal)
  have prime (p : ℕ) (hp : p∈Q) := pr p (sub hp)
  have val : 0 < (d+1).factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero d) (by omega)
  have real_lower : (243/128:ℚ)*((2^90:ℚ)/(2^90+1)) ≤ ∏ p∈Q, (((p:ℚ)+1)/p) := by
    dsimp [H] at lower
    exact_mod_cast lower
  by_cases eq : (d+1).factorization 3=1
  · exact one Q d (a-7) prime hd charged eq divides real_lower upper
  · exact two Q d (a-7) prime hd charged (by omega) divides real_lower upper

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1
