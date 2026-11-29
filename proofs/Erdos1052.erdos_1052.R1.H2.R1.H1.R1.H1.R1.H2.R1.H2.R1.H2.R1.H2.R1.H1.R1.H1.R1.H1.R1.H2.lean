import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1 for descendant step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.
/-! Uses the eight-prime chain in #41677, the four-pool obstruction in #52290 and the factorization proved by cristian-frunze in #53627. -/
namespace FreshBridge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen B_anti one_add_le_B
  mersenne_bound two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq
  prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul)
theorem setup3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) :
    (∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)), p.Prime ∧ p ≠ 2) ∧
    3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) ∧
    (2 ^ padicValNat 2 n + 1) * (1 + 3 ^ n.factorization 3) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)), (p + 1) =
      2 ^ (padicValNat 2 n + 1) * 3 ^ n.factorization 3 *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)), p := by
  have hn0 := h.2.ne'
  have h3sq : 3 ^ 2 ∣ n := ((hS 3).mpr rfl).2.2
  have h3 : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, (dvd_pow_self 3 (by norm_num)).trans h3sq, hn0⟩
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have rp := Nat.prime_of_mem_primeFactors hr
    have hpos := rp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hx : ¬ 2 ≤ n.factorization r := fun k =>
      hr3 ((hS r).mp ⟨rp, hr2, (rp.pow_dvd_iff_le_factorization hn0).mpr k⟩)
    omega
  obtain ⟨hP, E⟩ := kernel_balance_one h h3 (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact ⟨hP, by simp, E⟩

theorem strip_subset3 {m e : ℕ} {P F : Finset ℕ} (hFP : F ⊆ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p) :
    (2 ^ m + 1) * ((1 + 3 ^ e) * ∏ p ∈ F, (p + 1)) * ∏ p ∈ P \ F, (p + 1) =
      2 ^ (m + 1) * (3 ^ e * ∏ p ∈ F, p) * ∏ p ∈ P \ F, p := by
  rw [← Finset.prod_sdiff (f := fun p => p + 1) hFP,
      ← Finset.prod_sdiff (f := fun p => p) hFP] at E
  linarith

theorem forced {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he13 : n.factorization 3 = 13) : ∀ p ∈ ({5,7,13,17,19,103,617,398581} : Finset ℕ), p ∣ n := by
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  obtain ⟨hP, h3P, E⟩ := setup3 hn hs
  have hPn : ∀ p ∈ P, p ∣ n := fun p hp =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  rw [he13] at E
  obtain ⟨S1, S2, S3, S4, -, -, S7, S8⟩ := facts hP (prime_dvd_prime_pow Nat.prime_three) E
  have h398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (by decide) 398581 h398581 (by norm_num)
  have h19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (by decide) 398581 h398581 (by norm_num)
  have h617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (by decide) 398581 h398581 (by norm_num)
  have h5 : 5 ∈ P := S1 5 Nat.prime_five (by norm_num) (by decide) 19 h19 (by norm_num)
  have h103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (by decide) 617 h617 (by norm_num)
  have h13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (by decide) 103 h103 (by norm_num)
  have h7 : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (by decide) 13 h13 (by norm_num)
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hPn _ (by assumption)
open Finset

private theorem checked_costs : ∀ c : Fin 10, ∀ k : Fin 15,
    31 * 2 ^ (k : ℕ) ≤ 32 * 3 ^ (c : ℕ) →
    32 * 16384 * 3 ^ (c : ℕ) ≤ 33 * 19683 * 2 ^ (k : ℕ) →
    ((c : ℕ) = 0 ∧ (k : ℕ) = 0) ∨ (c : ℕ) = 2 ∨ (c : ℕ) = 7 ∨ (c : ℕ) = 9 := by
  decide +kernel

theorem near_dyadic_cost {h c d : ℕ} (budget : c ≤ 9)
    (lo : 31 * 2 ^ d ≤ 32 * (2 ^ h * 3 ^ c))
    (hi : 32 * 16384 * (2 ^ h * 3 ^ c) ≤ 33 * 19683 * 2 ^ d) :
    (c = 0 ∧ h = d) ∨ c = 2 ∨ c = 7 ∨ c = 9 := by
  have posThree : 1 ≤ 3 ^ c := Nat.one_le_pow _ _ (by decide)
  have hle : h ≤ d := by
    by_contra! hh
    have up : 2 ^ (d + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at up
    have big := up.trans (Nat.le_mul_of_pos_right (2 ^ h) (by omega : 0 < 3 ^ c))
    have contrap : (32 * 16384 * 2) * 2 ^ d ≤ (33 * 19683) * 2 ^ d := by
      have m := (Nat.mul_le_mul_left (32 * 16384) big).trans hi
      simpa only [mul_assoc, mul_comm, mul_left_comm] using m
    have bad := Nat.le_of_mul_le_mul_right contrap (by positivity)
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  have lo' : 31 * 2 ^ k ≤ 32 * 3 ^ c := by
    rw [hk, pow_add] at lo
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ h) _ (by positivity)
    simpa only [mul_assoc, mul_comm, mul_left_comm] using lo
  have hi' : 32 * 16384 * 3 ^ c ≤ 33 * 19683 * 2 ^ k := by
    rw [hk, pow_add] at hi
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ h) _ (by positivity)
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hi
  have klt : k < 15 := by
    by_contra! h
    have kp : 2 ^ 15 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h
    have cp : 3 ^ c ≤ 3 ^ 9 := Nat.pow_le_pow_right (by decide) budget
    have fail := ((Nat.mul_le_mul_left 31 kp).trans lo').trans (Nat.mul_le_mul_left 32 cp)
    norm_num at fail
  have cases := checked_costs ⟨c, by omega⟩ ⟨k, klt⟩ lo' hi'
  rcases cases with ⟨hc, rfl⟩ | hc | hc | hc
  · exact Or.inl ⟨hc, by omega⟩
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl hc))
  · exact Or.inr (Or.inr (Or.inr hc))

theorem three_positive_costs_contradiction {a b c d : ℕ} (total : a+b+c+d=9)
    (ha : a=2 ∨ a=7 ∨ a=9) (hb : b=2 ∨ b=7 ∨ b=9) (hc : c=2 ∨ c=7 ∨ c=9)
    (hd : d=0 ∨ d=2 ∨ d=7 ∨ d=9) : False := by
  omega

private lemma allocate_powers {U V b e : ℕ} (E : U*V=2^b*3^e) :
    ∃ i j i' j' : ℕ, U=2^i*3^j ∧ V=2^i'*3^j' ∧ i+i'=b ∧ j+j'=e := by
  have divides : U∣2^b*3^e := E ▸ dvd_mul_right U V
  obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul divides
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hv
  have ib : i+(b-i)=b := by omega
  have je : j+(e-j)=e := by omega
  refine ⟨i,j,b-i,e-j,rfl,?_,ib,je⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i*3^j)
  calc (2^i*3^j)*V = 2^b*3^e := E
       _ = (2^i*3^j)*(2^(b-i)*3^(e-j)) := by
         conv_lhs => rw [← ib, ← je, pow_add, pow_add]
         ring

private lemma allocation {P : Finset ℕ} {U V b e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : U*V*(∏ p ∈ P, (p+1))=2^b*3^e*(∏ p ∈ P, p)) :
    ∃ X ⊆ P, ∃ i j i' j' : ℕ,
      U*(∏ p ∈ X, (p+1))=2^i*3^j*(∏ p ∈ X, p) ∧
      V*(∏ p ∈ P \ X, (p+1))=2^i'*3^j'*(∏ p ∈ P \ X, p) ∧
      i+i'=b ∧ j+j'=e := by
  induction P using Finset.induction_on_max generalizing U V with
  | empty =>
    simpa using (show ∃ X ⊆ (∅ : Finset ℕ), ∃ i j i' j' : ℕ,
      U*(∏ p ∈ X, (p+1))=2^i*3^j*(∏ p ∈ X, p) ∧
      V=2^i'*3^j' ∧ i+i'=b ∧ j+j'=e from by
      obtain ⟨i,j,i',j',hU,hV,hb,he⟩ := allocate_powers (by simpa using E)
      exact ⟨∅,by simp,i,j,i',j',by simpa using hU,hV,hb,he⟩)
  | insert p S hlt ih =>
    have hps : p∉S := fun h => (lt_irrefl p) (hlt p h)
    have hp := (hP p (Finset.mem_insert_self ..)).1
    have po := Nat.odd_iff.mp (hp.odd_of_ne_two (hP p (Finset.mem_insert_self ..)).2.1)
    have hs : ∀ t ∈ S, t.Prime ∧ t≠2 ∧ t≠3 := fun t ht => hP t (Finset.mem_insert_of_mem ht)
    simp only [Finset.prod_insert hps] at E
    have rest : ¬p ∣ ∏ t ∈ S, (t+1) := by
      intro hd
      obtain ⟨t,ht,htd⟩ := hp.prime.exists_mem_finset_dvd hd
      have htlt := hlt t ht
      have to_ := Nat.odd_iff.mp ((hs t ht).1.odd_of_ne_two (hs t ht).2.1)
      have tle := Nat.le_of_dvd (Nat.succ_pos t) htd
      omega
    have not_next : ¬p∣p+1 := fun H => hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp H))
    have hd : p∣U*V*((p+1)*∏ t ∈ S, (t+1)) := by
      rw [E]
      exact (dvd_mul_right p _).mul_left _
    have left_or_right := hp.dvd_mul.mp ((hp.dvd_mul.mp hd).resolve_right
      (fun H => (hp.dvd_mul.mp H).elim not_next rest))
    have reduce {A B : ℕ}
        (H : (p*A)*B*((p+1)*∏ t ∈ S, (t+1))=2^b*3^e*(p*∏ t ∈ S, t)) :
        (A*(p+1))*B*(∏ t ∈ S, (t+1))=2^b*3^e*(∏ t ∈ S, t) := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      simpa only [mul_assoc,mul_comm,mul_left_comm] using H
    rcases left_or_right with ⟨u,rfl⟩|⟨v,rfl⟩
    · obtain ⟨X,hX,i,j,i',j',hU,hV,hb,he⟩ := ih hs (reduce E)
      have hpx : p∉X := fun H => hps (hX H)
      have comp : insert p S \ insert p X = S \ X := by
        ext t
        simp only [Finset.mem_sdiff,Finset.mem_insert]
        by_cases eq : t=p
        · subst t; simp [hps]
        · simp [eq]
      refine ⟨insert p X,Finset.insert_subset_insert p hX,i,j,i',j',?_,?_,hb,he⟩
      · simp only [Finset.prod_insert hpx]
        simpa only [mul_assoc,mul_comm,mul_left_comm] using congrArg (p*·) hU
      · simpa only [comp] using hV
    · have swapped : (p*v)*U*((p+1)*∏ t ∈ S, (t+1))=2^b*3^e*(p*∏ t ∈ S, t) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using E
      have back : U*(v*(p+1))*(∏ t ∈ S, (t+1))=2^b*3^e*(∏ t ∈ S, t) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using reduce swapped
      obtain ⟨X,hX,i,j,i',j',hU,hV,hb,he⟩ := ih hs back
      have hpx : p∉X := fun H => hps (hX H)
      have hpc : p∉S\X := fun H => hps (Finset.mem_sdiff.mp H).1
      refine ⟨X,hX.trans (Finset.subset_insert _ _),i,j,i',j',hU,?_,hb,he⟩
      rw [Finset.insert_sdiff_of_notMem _ hpx]
      simp only [Finset.prod_insert hpc]
      simpa only [mul_assoc,mul_comm,mul_left_comm] using congrArg (p*·) hV

private theorem weight_one_le {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) :
    1 ≤ (∏ p ∈ P, ((p : ℚ) + 1) / p) := by
  apply Finset.one_le_prod
  intro p hp
  apply (le_div_iff₀ (by exact_mod_cast (pr p hp).pos)).2
  linarith

private theorem weight_le_of_subset {P Q : Finset ℕ} (sub : P ⊆ Q)
    (pr : ∀ p ∈ Q, p.Prime) : (∏ p ∈ P, ((p : ℚ) + 1) / p) ≤ (∏ p ∈ Q, ((p : ℚ) + 1) / p) := by
  have sd := weight_one_le (P := Q \ P) (fun p hp => pr p (Finset.sdiff_subset hp))
  have hp := weight_one_le (P := P) fun p hp => pr p (sub hp)
  have split : (∏ p ∈ Q, ((p : ℚ) + 1) / p) = (∏ p ∈ Q \ P, ((p : ℚ) + 1) / p) * (∏ p ∈ P, ((p : ℚ) + 1) / p) := by
    exact (Finset.prod_sdiff sub).symm
  rw [split]
  nlinarith

private theorem weight_of_balance {P : Finset ℕ} {D h c : ℕ}
    (pr : ∀ p ∈ P, p.Prime) (dpos : 0 < D)
    (bal : D * (∏ p ∈ P, (p+1)) = 2^h * 3^c * (∏ p ∈ P, p)) :
    (∏ p ∈ P, ((p : ℚ) + 1) / p) = ((2 ^ h * 3 ^ c : ℕ) : ℚ) / D := by
  have pp : 0 < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast (pr p hp).pos
  have bp : (D : ℚ) * (∏ p ∈ P, ((p : ℚ) + 1)) =
      ((2^h * 3^c : ℕ) : ℚ) * (∏ p ∈ P, (p : ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using
      congrArg (fun x : ℕ => (x : ℚ)) bal
  rw [Finset.prod_div_distrib, div_eq_div_iff (ne_of_gt pp) (by exact_mod_cast dpos.ne')]
  linarith

private theorem pool_cost {P : Finset ℕ} {D h c d : ℕ}
    (pr : ∀ p ∈ P, p.Prime)
    (bal : D * (∏ p ∈ P, (p+1)) = 2^h * 3^c * (∏ p ∈ P, p))
    (budget : c ≤ 9) (upper : (∏ p ∈ P, ((p : ℚ) + 1) / p) ≤ 19683/16384)
    (nearLo : 31 * 2^d ≤ 32*D) (nearHi : 32*D ≤ 33 * 2^d) :
    (c = 0 ∧ D ≤ 2^d) ∨ c = 2 ∨ c = 7 ∨ c = 9 := by
  have dpos : 0 < D := by
    have : 0 < 31 * 2^d := by positivity
    omega
  have lower := weight_one_le pr
  rw [weight_of_balance pr dpos bal] at lower upper
  have lowBound : D ≤ 2^h * 3^c := by
    have hh := (le_div_iff₀ (by exact_mod_cast dpos : (0:ℚ) < D)).mp lower
    exact_mod_cast (show (D : ℚ) ≤ ((2^h * 3^c : ℕ) : ℚ) by simpa using hh)
  have hiBound : 16384 * (2^h * 3^c) ≤ 19683*D := by
    have hh := (div_le_iff₀ (by exact_mod_cast dpos : (0:ℚ) < D)).mp upper
    exact_mod_cast (show (16384 : ℚ) * ((2^h * 3^c : ℕ) : ℚ) ≤ 19683*(D : ℚ) by linarith)
  have lo := nearLo.trans (Nat.mul_le_mul_left 32 lowBound)
  have hi : 32 * 16384 * (2^h * 3^c) ≤ 33 * 19683 * 2^d := by
    have t := (Nat.mul_le_mul_left 32 hiBound).trans
      (show 32 * (19683 * D) ≤ 33 * 19683 * 2^d by
         simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left 19683 nearHi)
    simpa only [mul_assoc, mul_left_comm, mul_comm] using t
  rcases near_dyadic_cost budget lo hi with ⟨rfl, rfl⟩ | h
  · exact Or.inl ⟨rfl, by simpa using lowBound⟩
  · exact Or.inr h

theorem four_pool_obstruction {P : Finset ℕ} {U V W T b dU dV dW dT : ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (bal : U * (V * (W * T)) * (∏ p ∈ P, (p+1)) =
          2^b * 3^9 * (∏ p ∈ P, p))
    (upper : (∏ p ∈ P, ((p : ℚ) + 1) / p) ≤ 19683/16384)
    (loU : 31 * 2^dU ≤ 32*U) (hiU : 32*U ≤ 33 * 2^dU)
    (loV : 31 * 2^dV ≤ 32*V) (hiV : 32*V ≤ 33 * 2^dV)
    (loW : 31 * 2^dW ≤ 32*W) (hiW : 32*W ≤ 33 * 2^dW)
    (loT : 31 * 2^dT ≤ 32*T) (hiT : 32*T ≤ 33 * 2^dT)
    (overU : 2^dU < U) (overV : 2^dV < V) (overW : 2^dW < W) : False := by
  obtain ⟨X,hX,i,j,i',j',bx,restB,_,s1⟩ := allocation pr bal
  let remB := P \ X
  have subB : remB ⊆ P := Finset.sdiff_subset
  obtain ⟨Y,hY,k,l,k',l',by',restC,_,s2⟩ :=
    allocation (P := remB) (fun p hp => pr p (subB hp)) restB
  let remC := remB \ Y
  have subC : remC ⊆ P := Finset.sdiff_subset.trans subB
  obtain ⟨Z,hZ,m,n,m',n',bz,bt,_,s3⟩ :=
    allocation (P := remC) (fun p hp => pr p (subC hp)) restC
  have pool {Q : Finset ℕ} {D h c d : ℕ} (sub : Q ⊆ P)
      (bQ : D * (∏ p ∈ Q,(p+1)) = 2^h*3^c*(∏ p ∈ Q,p)) (hc : c ≤ 9)
      (lo : 31 * 2^d ≤ 32*D) (hi : 32*D ≤ 33 * 2^d) :
      (c = 0 ∧ D ≤ 2^d) ∨ c = 2 ∨ c = 7 ∨ c = 9 :=
    pool_cost (fun p hp => (pr p (sub hp)).1) bQ hc
      ((weight_le_of_subset sub fun p hp => (pr p hp).1).trans upper) lo hi
  have pU := (pool hX bx (by omega) loU hiU).resolve_left (fun h => (not_le_of_gt overU) h.2)
  have pV := (pool (hY.trans subB) by' (by omega) loV hiV).resolve_left (fun h => (not_le_of_gt overV) h.2)
  have pW := (pool (hZ.trans subC) bz (by omega) loW hiW).resolve_left (fun h => (not_le_of_gt overW) h.2)
  have pT := pool (Finset.sdiff_subset.trans subC) bt (by omega) loT hiT
  exact three_positive_costs_contradiction (by omega) pU pV pW (pT.imp And.left id)


private theorem saturated {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (thirteen : n.factorization 3 = 13)
    (forced : ∀ p ∈ ({5,7,13,17,19,103,617,398581} : Finset ℕ), p ∣ n) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) ∧
      (2 ^ padicValNat 2 n + 1) * 2^15 * (∏ p ∈ P, (p+1)) =
        2 ^ (padicValNat 2 n + 1) * 3^9 * (∏ p ∈ P, p) := by
  let Q := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  let F : Finset ℕ := {5,7,13,17,19,103,617,398581}
  obtain ⟨hQ, h3, eq⟩ := setup3 perfect unique
  change (∀ p ∈ Q, p.Prime ∧ p ≠ 2) at hQ
  change 3 ∉ Q at h3
  change (2 ^ padicValNat 2 n + 1) * (1 + 3 ^ n.factorization 3) * (∏ p ∈ Q, (p+1)) =
    2 ^ (padicValNat 2 n + 1) * 3 ^ n.factorization 3 * (∏ p ∈ Q, p) at eq
  have primes : ∀ p ∈ F, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hp
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have sub : F ⊆ Q := by
    intro p hp
    obtain ⟨pr, no2, no3⟩ := primes p hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨no2, Nat.mem_primeFactors.mpr ⟨pr, forced p hp, perfect.2.ne'⟩⟩,
       by simpa using no3⟩
  rw [thirteen] at eq
  have stripped := strip_subset3 sub eq
  have plusOne : (∏ p ∈ F, (p+1)) = 6197424864583680 := by decide +kernel
  have prodF : (∏ p ∈ F, p) = 3722655948517415 := by decide +kernel
  rw [plusOne, prodF] at stripped
  refine ⟨Q \ F, fun p hp => ⟨(hQ p (Finset.sdiff_subset hp)).1,
    (hQ p (Finset.sdiff_subset hp)).2, fun e => h3 (e ▸ Finset.sdiff_subset hp)⟩, ?_⟩
  have stripped' : (2 ^ padicValNat 2 n + 1) * 2^15 * (∏ p ∈ Q \ F, (p+1)) =
        2 ^ (padicValNat 2 n + 1) * 3^9 * (∏ p ∈ Q \ F, p) := by
    nlinarith only [stripped]
  exact stripped'

private theorem saturated_weight {a : ℕ} {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime)
    (bal : (2^a+1)*2^15*(∏ p ∈ P,(p+1)) = 2^(a+1)*3^9*(∏ p ∈ P,p)) :
    (∏ p ∈ P, ((p : ℚ) + 1) / p) ≤ 19683/16384 := by
  rw [weight_of_balance pr (by positivity) bal]
  push_cast
  apply (div_le_iff₀ (by positivity)).2
  norm_num [pow_succ]
  linarith

private theorem no_three_over_dyadic {a : ℕ} {P : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (bal : (2^a+1)*2^15*(∏ p ∈ P,(p+1)) = 2^(a+1)*3^9*(∏ p ∈ P,p))
    {U V W T dU dV dW dT : ℕ}
    (factor : U * (V * (W * T)) = 2^a+1)
    (loU : 31 * 2^dU ≤ 32*U) (hiU : 32*U ≤ 33 * 2^dU)
    (loV : 31 * 2^dV ≤ 32*V) (hiV : 32*V ≤ 33 * 2^dV)
    (loW : 31 * 2^dW ≤ 32*W) (hiW : 32*W ≤ 33 * 2^dW)
    (loT : 31 * 2^dT ≤ 32*T) (hiT : 32*T ≤ 33 * 2^dT)
    (overU : 2^dU < U) (overV : 2^dV < V) (overW : 2^dW < W) : False := by
  have scaled : U * (V * (W * (2^15*T))) * (∏ p ∈ P,(p+1)) =
     2^(a+1)*3^9*(∏ p ∈ P,p) := by
    rw [← factor] at bal
    simpa only [mul_assoc, mul_left_comm, mul_comm] using bal
  have scaleLo : 31 * 2^(dT+15) ≤ 32*(2^15*T) := by
    rw [pow_add]
    linarith only [loT]
  have scaleHi : 32*(2^15*T) ≤ 33 * 2^(dT+15) := by
    rw [pow_add]
    linarith only [hiT]
  exact four_pool_obstruction pr scaled (saturated_weight (fun p hp => (pr p hp).1) bal)
    loU hiU loV hiV loW hiW scaleLo scaleHi overU overV overW

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

private theorem even_seed_squarefree {a : ℕ} {P : Finset ℕ}
    (evenA : Even a) (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (bal : (2^a+1)*2^15*(∏ p ∈ P,(p+1)) = 2^(a+1)*3^9*(∏ p ∈ P,p)) :
    Squarefree (2^a+1) := by
  refine Nat.squarefree_iff_prime_squarefree.mpr ?_
  intro p hp hd
  have dp : p ∣ 2^a+1 := (dvd_mul_right p p).trans hd
  by_cases eq2 : p = 2
  · subst p
    by_cases zero : a = 0
    · subst a
      norm_num at hd
    · exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right (dvd_pow_self 2 zero)).mp dp)
  by_cases eq3 : p = 3
  · subst p
    have hZ := (ZMod.natCast_eq_zero_iff _ _).mpr dp
    push_cast at hZ
    obtain ⟨b, hb⟩ := evenA
    rw [hb, ←two_mul, pow_mul] at hZ
    rw [show (2 : ZMod 3)^2 = 1 by decide, one_pow] at hZ
    exact (by decide : (1 : ZMod 3) + 1 ≠ 0) hZ
  have exclude := (facts (N := ({3} : Finset ℕ))
    (fun q hq => ⟨(pr q hq).1, (pr q hq).2.1⟩)
    (prime_dvd_prime_pow (e := 9) Nat.prime_three) bal).2.2.2.2.1
  exact exclude p hp eq2 (by simpa using eq3) hd

end FreshBridge
namespace Desk5H3

/-- For even `y` and coprime odd `a, b`, `gcd (y^a+1) (y^b+1)` divides `y+1`. -/
theorem gcd_dvd_succ {y a b : ℕ} (hy : Even y) (hy1 : 1 ≤ y) (ha : Odd a) (_hb : Odd b)
    (hab : Nat.Coprime a b) : Nat.gcd (y^a+1) (y^b+1) ∣ y+1 := by
  have g1 : Nat.gcd (y^a+1) (y^b+1) ∣ y^a+1 := Nat.gcd_dvd_left _ _
  have g2 : Nat.gcd (y^a+1) (y^b+1) ∣ y^b+1 := Nat.gcd_dvd_right _ _
  have sq : ∀ c : ℕ, y^(2*c) - 1 = (y^c+1)*(y^c-1) := by
    intro c
    have h1 : 1 ≤ y^c := Nat.one_le_pow _ _ hy1
    have h2 : 1 ≤ y^(2*c) := Nat.one_le_pow _ _ hy1
    zify [h1, h2]
    ring
  have d1 : Nat.gcd (y^a+1) (y^b+1) ∣ y^(2*a) - 1 := by
    rw [sq]; exact g1.mul_right _
  have d2 : Nat.gcd (y^a+1) (y^b+1) ∣ y^(2*b) - 1 := by
    rw [sq]; exact g2.mul_right _
  have d3 := Nat.dvd_gcd d1 d2
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_mul_left, hab, mul_one,
    show y^2 - 1 = (y+1)*(y-1) by
      have h2 : 1 ≤ y^2 := Nat.one_le_pow _ _ hy1
      zify [hy1, h2]; ring] at d3
  -- the gcd is coprime to y - 1
  have oddA : Odd (y^a+1) := (hy.pow_of_ne_zero (by rintro rfl; exact (Nat.not_odd_zero ha))).add_one
  have cop : Nat.Coprime (Nat.gcd (y^a+1) (y^b+1)) (y-1) := by
    set g := Nat.gcd (y^a+1) (y^b+1)
    set e := Nat.gcd g (y-1)
    have e1 : e ∣ y^a+1 := (Nat.gcd_dvd_left g (y-1)).trans g1
    have e2 : e ∣ y^a-1 := by
      refine (Nat.gcd_dvd_right g (y-1)).trans ?_
      simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow y 1 a
    have e3 : e ∣ 2 := by
      have h1 : 1 ≤ y^a := Nat.one_le_pow _ _ hy1
      have := Nat.dvd_sub e1 e2
      rwa [show y^a+1-(y^a-1) = 2 by omega] at this
    have eodd : Odd e := oddA.of_dvd_nat e1
    rcases (Nat.dvd_prime Nat.prime_two).mp e3 with h | h
    · exact h
    · rw [h] at eodd; exact absurd eodd (by decide)
  exact cop.dvd_of_dvd_mul_right d3

theorem phi_dvd {y a b : ℕ} (hy : Even y) (hy1 : 1 ≤ y) (ha : Odd a) (hb : Odd b)
    (hab : Nat.Coprime a b) : (y^a+1)*(y^b+1) ∣ (y^(a*b)+1)*(y+1) := by
  have da : y^a+1 ∣ y^(a*b)+1 := by
    have := hb.nat_add_dvd_pow_add_pow (y^a) 1
    rwa [one_pow, ← pow_mul] at this
  have db : y^b+1 ∣ y^(a*b)+1 := by
    have := ha.nat_add_dvd_pow_add_pow (y^b) 1
    rwa [one_pow, ← pow_mul, mul_comm b a] at this
  have hl : Nat.lcm (y^a+1) (y^b+1) ∣ y^(a*b)+1 := Nat.lcm_dvd da db
  have hg := gcd_dvd_succ hy hy1 ha hb hab
  rw [← Nat.gcd_mul_lcm (y^a+1) (y^b+1), mul_comm (y^(a*b)+1)]
  exact mul_dvd_mul hg hl

theorem phi_bounds {y a b F : ℕ} (hy : 256 ≤ y) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (h : F * ((y^a+1)*(y^b+1)) = (y^(a*b)+1)*(y+1)) :
    y^((a-1)*(b-1)) < F ∧ 100*F ≤ 101*y^((a-1)*(b-1)) := by
  obtain ⟨D, hD⟩ : ∃ D, D = (a-1)*(b-1) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = a*b := ⟨_, rfl⟩
  rw [← hD]
  rw [← hP] at h
  have e1 : D + a + b = P + 1 := by
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [hD, hP]
    simp only [Nat.add_sub_cancel]
    ring
  have P9 : 9 ≤ P := by rw [hP]; nlinarith
  obtain ⟨c, hc⟩ : ∃ c, P = c + 2 := ⟨P - 2, by omega⟩
  have y1 : 1 ≤ y := by omega
  have Z1 : 1 ≤ y^c := Nat.one_le_pow _ _ y1
  have l1 : y^(D+a) ≤ y^c := Nat.pow_le_pow_right y1 (by omega)
  have l2 : y^(D+b) ≤ y^c := Nat.pow_le_pow_right y1 (by omega)
  have l3 : y^D ≤ y^c := Nat.pow_le_pow_right y1 (by omega)
  have yP : y^P = y*y*y^c := by rw [hc]; ring
  have key : y^D * ((y^a+1)*(y^b+1)) = y^P*y + y^(D+a) + y^(D+b) + y^D := by
    have : y^P*y = y^(D+a+b) := by rw [e1]; ring
    rw [this]; ring
  have Q0 : 0 < (y^a+1)*(y^b+1) := by positivity
  constructor
  · by_contra hle
    push_neg at hle
    have m1 := Nat.mul_le_mul_right ((y^a+1)*(y^b+1)) hle
    rw [h, key] at m1
    have m2 : (y^P+1)*(y+1) = y^P*y + y^P + y + 1 := by ring
    rw [m2] at m1
    have m3 : 4 * y^c ≤ y*y*y^c := Nat.mul_le_mul_right _ (by nlinarith)
    omega
  · apply Nat.le_of_mul_le_mul_right _ Q0
    have m1 : 100*F*((y^a+1)*(y^b+1)) = 100*(y^P*y + y^P + y + 1) := by
      rw [mul_assoc, h]; ring
    have m2 : 101*y^D*((y^a+1)*(y^b+1)) = 101*(y^P*y + y^(D+a) + y^(D+b) + y^D) := by
      rw [mul_assoc, key]
    rw [m1, m2]
    have m3 : y*y ≤ y^P := by rw [yP]; nlinarith
    have m4 : 100*y + 100 ≤ y*y := by nlinarith
    have m5 : 256 * y^P ≤ y^P*y := by nlinarith
    omega

theorem three_primes {m : ℕ} (hm : Odd m)
    (hnot : ¬ (m = 1 ∨ (∃ p k : ℕ, p.Prime ∧ Odd p ∧ m = p^k) ∨
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ m = p*q))) :
    ∃ p q k : ℕ, p.Prime ∧ q.Prime ∧ k.Prime ∧ p ≠ q ∧ k ≠ q ∧ p * q * k ∣ m := by
  have m0 : m ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hm
  have m1 : m ≠ 1 := fun h => hnot (Or.inl h)
  obtain ⟨p, pp, pd⟩ := Nat.exists_prime_and_dvd m1
  have po : Odd p := hm.of_dvd_nat pd
  obtain ⟨q, qp, qd, qne⟩ : ∃ q, q.Prime ∧ q ∣ m ∧ q ≠ p := by
    by_contra hq
    push_neg at hq
    exact hnot (Or.inr (Or.inl ⟨p, m.primeFactorsList.length, pp, po,
      Nat.eq_prime_pow_of_unique_prime_dvd m0 (fun hd hdm => hq _ hd hdm)⟩))
  have qo : Odd q := hm.of_dvd_nat qd
  have pqd : p * q ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    ((Nat.coprime_primes pp qp).mpr (Ne.symm qne)) pd qd
  obtain ⟨j, hj⟩ := pqd
  have j1 : j ≠ 1 := by
    rintro rfl
    exact hnot (Or.inr (Or.inr ⟨p, q, pp, qp, po, qo, Ne.symm qne, by simpa using hj⟩))
  obtain ⟨k, kp, kd⟩ := Nat.exists_prime_and_dvd j1
  by_cases hkq : k = q
  · subst hkq
    refine ⟨k, p, k, kp, pp, kp, qne, qne, ?_⟩
    rw [hj, show k * p * k = p * k * k by ring]
    exact Nat.mul_dvd_mul_left _ kd
  · refine ⟨p, q, k, pp, qp, kp, Ne.symm qne, hkq, ?_⟩
    rw [hj]
    exact Nat.mul_dvd_mul_left _ kd

theorem rest_bounds {P T E dT : ℕ} (hE : 8 ≤ E + dT) (hP1 : 2^E ≤ P)
    (hP2 : 100^3 * P ≤ 101^3 * 2^E) (hPT : P * T = 2^(E + dT) + 1) :
    31 * 2^dT ≤ 32*T ∧ 32*T ≤ 33*2^dT := by
  obtain ⟨A, hA⟩ : ∃ A, A = 2^E := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 2^dT := ⟨_, rfl⟩
  rw [pow_add, ← hA, ← hB] at hPT
  rw [← hA] at hP1 hP2
  rw [← hB]
  have A1 : 1 ≤ A := by rw [hA]; exact Nat.one_le_two_pow
  have B1 : 1 ≤ B := by rw [hB]; exact Nat.one_le_two_pow
  have AB : 256 ≤ A * B := by
    rw [hA, hB, ← pow_add]
    calc 256 = 2^8 := by norm_num
      _ ≤ 2^(E+dT) := Nat.pow_le_pow_right (by norm_num) hE
  have P0 : 0 < P := by omega
  constructor
  · apply Nat.le_of_mul_le_mul_right _ P0
    have h1 : 31 * B * P * 100^3 ≤ 31 * B * (101^3 * A) := by
      have := Nat.mul_le_mul_left (31 * B) hP2
      calc 31 * B * P * 100^3 = 31 * B * (100^3 * P) := by ring
        _ ≤ 31 * B * (101^3 * A) := this
    have h2 : 32 * T * P * 100^3 = 32 * 100^3 * (A*B + 1) := by rw [← hPT]; ring
    have h3 : 31 * B * (101^3 * A) = 31 * 101^3 * (A*B) := by ring
    apply Nat.le_of_mul_le_mul_right _ (by norm_num : 0 < 100^3)
    rw [h2]
    rw [h3] at h1
    omega
  · apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < A)
    have h1 : 32 * T * A ≤ 32 * T * P := Nat.mul_le_mul_left _ hP1
    have h2 : 32 * T * P = 32 * (A*B) + 32 := by rw [mul_assoc, mul_comm T P, hPT]; ring
    have h3 : 33 * B * A = 33 * (A * B) := by ring
    rw [h3]
    omega

theorem expo_le {p q k : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : 1 ≤ k) :
    1 + (p-1)*(q-1) + p*((q-1)*(k-1)) ≤ p*q*k := by
  obtain ⟨a, rfl⟩ : ∃ a, p = a+1 := ⟨p-1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b+1 := ⟨q-1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, k = c+1 := ⟨k-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  nlinarith [Nat.zero_le (a*c), Nat.zero_le (a*b*c), Nat.zero_le (b*c), Nat.zero_le (a*b)]

theorem near_of {F X : ℕ} (h1 : X < F) (h2 : 100*F ≤ 101*X) : 31*X ≤ 32*F ∧ 32*F ≤ 33*X := by
  omega

theorem solution_core : ∀ s m : ℕ, 8 ≤ s → Odd m → Squarefree (2^(s*m)+1) →
    ¬ (m = 1 ∨ (∃ p k : ℕ, p.Prime ∧ Odd p ∧ m = p^k) ∨
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ m = p*q)) →
    ∃ U V W T dU dV dW dT : ℕ, U * (V * (W * T)) = 2^(s*m)+1 ∧
      31 * 2^dU ≤ 32*U ∧ 32*U ≤ 33 * 2^dU ∧
      31 * 2^dV ≤ 32*V ∧ 32*V ≤ 33 * 2^dV ∧
      31 * 2^dW ≤ 32*W ∧ 32*W ≤ 33 * 2^dW ∧
      31 * 2^dT ≤ 32*T ∧ 32*T ≤ 33 * 2^dT ∧
      2^dU < U ∧ 2^dV < V ∧ 2^dW < W := by
  intro s m hs hm _ hshape
  obtain ⟨p, q, k, pp, qp, kp, hpq, hkq, hdvd⟩ := three_primes hm hshape
  have m0 : 0 < m := hm.pos
  have mle : p*q*k ≤ m := Nat.le_of_dvd m0 hdvd
  have pd : p ∣ m := (Dvd.intro (q*k) (by ring)).trans hdvd
  have qd : q ∣ m := (Dvd.intro (p*k) (by ring)).trans hdvd
  have kd : k ∣ m := (Dvd.intro (p*q) (by ring)).trans hdvd
  have po : Odd p := hm.of_dvd_nat pd
  have qo : Odd q := hm.of_dvd_nat qd
  have ko : Odd k := hm.of_dvd_nat kd
  have p3 : 3 ≤ p := by have := pp.two_le; rcases po with ⟨t, ht⟩; omega
  have q3 : 3 ≤ q := by have := qp.two_le; rcases qo with ⟨t, ht⟩; omega
  have k3 : 3 ≤ k := by have := kp.two_le; rcases ko with ⟨t, ht⟩; omega
  obtain ⟨x, hx⟩ : ∃ x, x = 2^s := ⟨_, rfl⟩
  have x256 : 256 ≤ x := by
    rw [hx]
    calc (256:ℕ) = 2^8 := by norm_num
      _ ≤ 2^s := Nat.pow_le_pow_right (by norm_num) hs
  have x1 : 1 ≤ x := by omega
  have xe : Even x := by rw [hx]; exact (Nat.even_pow' (by omega)).mpr even_two
  -- V = Phi(x; p, q)
  obtain ⟨V, hV⟩ := phi_dvd xe x1 po qo ((Nat.coprime_primes pp qp).mpr hpq)
  have hVb := phi_bounds (F := V) x256 p3 q3 (by rw [hV]; ring)
  -- W = Phi(x^p; q, k)
  have ye : Even (x^p) := xe.pow_of_ne_zero (by omega)
  have y1 : 1 ≤ x^p := Nat.one_le_pow _ _ x1
  have y256 : 256 ≤ x^p := le_trans x256 (Nat.le_self_pow (by omega) x)
  obtain ⟨W, hW⟩ := phi_dvd ye y1 qo ko ((Nat.coprime_primes qp kp).mpr (Ne.symm hkq))
  have hWb := phi_bounds (F := W) y256 q3 k3 (by rw [hW]; ring)
  have hW' : (x^(p*q*k)+1)*(x^p+1) = (x^(p*q)+1)*(x^(p*k)+1)*W := by
    simpa only [← pow_mul, mul_assoc] using hW
  -- the cofactor
  obtain ⟨c1, hc1⟩ : x+1 ∣ x^q+1 := by
    simpa only [one_pow] using qo.nat_add_dvd_pow_add_pow x 1
  obtain ⟨c2, hc2⟩ : x+1 ∣ x^(p*k)+1 := by
    simpa only [one_pow] using (po.mul ko).nat_add_dvd_pow_add_pow x 1
  obtain ⟨j, hj⟩ := hdvd
  have jo : Odd j := hm.of_dvd_nat (Dvd.intro_left _ hj.symm)
  obtain ⟨c3, hc3⟩ : x^(p*q*k)+1 ∣ x^m+1 := by
    have := jo.nat_add_dvd_pow_add_pow (x^(p*q*k)) 1
    rwa [one_pow, ← pow_mul, ← hj] at this
  have core : (x+1)*V*W*c1*c2 = x^(p*q*k)+1 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < (x+1)^2*(x^p+1)*(x^(p*q)+1) by positivity)
    calc (x+1)*V*W*c1*c2*((x+1)^2*(x^p+1)*(x^(p*q)+1))
        = ((x^p+1)*((x+1)*c1)*V) * ((x^(p*q)+1)*((x+1)*c2)*W) * (x+1) := by ring
      _ = ((x^p+1)*(x^q+1)*V) * ((x^(p*q)+1)*(x^(p*k)+1)*W) * (x+1) := by rw [← hc1, ← hc2]
      _ = ((x^(p*q)+1)*(x+1)) * ((x^(p*q*k)+1)*(x^p+1)) * (x+1) := by rw [← hV, ← hW']
      _ = (x^(p*q*k)+1)*((x+1)^2*(x^p+1)*(x^(p*q)+1)) := by ring
  -- exponents
  obtain ⟨D1, hD1⟩ : ∃ D, D = (p-1)*(q-1) := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ D, D = (q-1)*(k-1) := ⟨_, rfl⟩
  rw [← hD1] at hVb
  rw [← hD2] at hWb
  obtain ⟨E, hE⟩ : ∃ E, E = s + s*D1 + s*p*D2 := ⟨_, rfl⟩
  have hsum : E ≤ s*m := by
    rw [hE, hD1, hD2]
    calc s + s*((p-1)*(q-1)) + s*p*((q-1)*(k-1))
        = s*(1 + (p-1)*(q-1) + p*((q-1)*(k-1))) := by ring
      _ ≤ s*(p*q*k) := Nat.mul_le_mul_left _ (expo_le (by omega) (by omega) (by omega))
      _ ≤ s*m := Nat.mul_le_mul_left _ mle
  have eV : 2^(s*D1) = x^D1 := by rw [pow_mul, hx]
  have eW : 2^(s*p*D2) = (x^p)^D2 := by rw [pow_mul, pow_mul, hx]
  have eE : 2^E = x * x^D1 * (x^p)^D2 := by rw [hE, pow_add, pow_add, eV, eW, hx]
  have hP1 : 2^E ≤ (x+1)*V*W := by
    rw [eE]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) hVb.1.le) hWb.1.le
  have hP2 : 100^3 * ((x+1)*V*W) ≤ 101^3 * 2^E := by
    rw [eE]
    have := Nat.mul_le_mul (Nat.mul_le_mul (show 100*(x+1) ≤ 101*x by omega) hVb.2) hWb.2
    calc 100^3 * ((x+1)*V*W) = 100*(x+1) * (100*V) * (100*W) := by ring
      _ ≤ 101*x * (101*x^D1) * (101*(x^p)^D2) := this
      _ = 101^3 * (x * x^D1 * (x^p)^D2) := by ring
  have hPT : (x+1)*V*W * (c1*c2*c3) = 2^(E + (s*m - E)) + 1 := by
    rw [Nat.add_sub_cancel' hsum, pow_mul, ← hx, hc3, ← core]
    ring
  have hE8 : 8 ≤ E + (s*m - E) := by
    rw [Nat.add_sub_cancel' hsum]
    exact hs.trans (Nat.le_mul_of_pos_right s m0)
  have hT := rest_bounds hE8 hP1 hP2 hPT
  have hU := near_of (show x < x+1 by omega) (show 100*(x+1) ≤ 101*x by omega)
  have hVn := near_of hVb.1 hVb.2
  have hWn := near_of hWb.1 hWb.2
  refine ⟨x+1, V, W, c1*c2*c3, s, s*D1, s*p*D2, s*m - E, ?_, ?_⟩
  · rw [pow_mul, ← hx, hc3, ← core]
    ring
  · rw [eV, eW, ← hx]
    exact ⟨hU.1, hU.2, hVn.1, hVn.2, hWn.1, hWn.2, hT.1, hT.2, by omega, hVb.1, hWb.1⟩

end Desk5H3
namespace FreshBridge
set_option maxHeartbeats 800000 in
theorem residual {a : ℕ} (h : a % 944 = 472) (j : a % 848 = 424) (k : a % 48 = 40) :
    ∃ m, a = 8*m ∧ Odd m ∧
    ¬ (m = 1 ∨ (∃ p t : ℕ, p.Prime ∧ Odd p ∧ m = p^t) ∨
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ m = p*q)) := by
  obtain ⟨x, ex⟩ : ∃ x, a = 944*x+472 := ⟨a/944, by simpa only [h, Nat.add_comm] using (Nat.mod_add_div a 944).symm⟩
  obtain ⟨y, ey⟩ : ∃ y, a = 848*y+424 := ⟨a/848, by simpa only [j, Nat.add_comm] using (Nat.mod_add_div a 848).symm⟩
  obtain ⟨z, ez⟩ : ∃ z, a = 48*z+40 := ⟨a/48, by simpa only [k, Nat.add_comm] using (Nat.mod_add_div a 48).symm⟩
  clear h j k
  let m := 118*x+59
  have hm : a = 8*m := by dsimp [m]; linarith only [ex]
  have h53 : 53 ∣ m := ⟨2*y+1, by linarith only [hm, ey]⟩
  have h59 : 59 ∣ m := ⟨2*x+1, by dsimp [m]; linarith only [ex]⟩
  have p53 : Nat.Prime 53 := by decide
  have p59 : Nat.Prime 59 := by decide
  refine ⟨m, hm, ⟨59*x+29, by dsimp [m]; linarith only [ex]⟩, ?_⟩
  have eq6 : m = 6*z+5 := by linarith only [hm, ez]
  have mod6 : m % 6 = 5 := by rw [eq6, Nat.add_mod]; simp
  rintro (one | ⟨p,t,hp,_,e⟩ | ⟨p,q,hp,hq,_,_,_,e⟩)
  · norm_num [one] at mod6
  · rw [e] at h53 h59
    have e53 := (Nat.prime_dvd_prime_iff_eq p53 hp).mp (p53.dvd_of_dvd_pow h53)
    have e59 := (Nat.prime_dvd_prime_iff_eq p59 hp).mp (p59.dvd_of_dvd_pow h59)
    exact (by decide : (53 : ℕ) ≠ 59) (e53.trans e59.symm)
  · rw [e] at h53 h59
    rcases p53.dvd_mul.mp h53 with u | u <;> rcases p59.dvd_mul.mp h59 with v | v
    all_goals simp only [Nat.prime_dvd_prime_iff_eq p53 hp, Nat.prime_dvd_prime_iff_eq p53 hq] at u
    all_goals simp only [Nat.prime_dvd_prime_iff_eq p59 hp, Nat.prime_dvd_prime_iff_eq p59 hq] at v
    all_goals first | exact (by decide : (53 : ℕ) ≠ 59) (u.trans v.symm) | rw [e, ← u, ← v] at mod6; norm_num at mod6
end FreshBridge

open FreshBridge in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hu h13 _u3 _u4 _u5 _u6 _u7 _u8 h59 hmod h53
  clear _u3 _u4 _u5 _u6 _u7 _u8
  obtain ⟨m, hm, om, off⟩ := residual h59 h53 hmod
  obtain ⟨P, pr, bal⟩ := saturated hn hu h13 (forced hn hu h13)
  have evenA : Even (padicValNat 2 n) := ⟨4*m, by omega⟩
  have sf := even_seed_squarefree evenA pr bal
  rw [hm] at sf bal
  obtain ⟨U,V,W,T,dU,dV,dW,dT,fac,hU,hU',hV,hV',hW,hW',hT,hT',pU,pV,pW⟩ :=
    Desk5H3.solution_core 8 m (by decide) om sf off
  exact False.elim (no_three_over_dyadic pr bal fac hU hU' hV hV' hW hW' hT hT' pU pV pW)
