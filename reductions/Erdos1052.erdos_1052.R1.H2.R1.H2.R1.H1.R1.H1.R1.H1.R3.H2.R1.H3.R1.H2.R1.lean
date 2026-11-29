import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R1_H3_R1
import Mathlib

/-! # Residual supply for one repeated binary-seed prime
The other binary-seed prime powers can help pay the successor of q only from
their valuation surplus after spending M. If the residual transfer quotient fits
inside c, the requested power saving is equivalent on that branch to a uniform
bound on the complete source component q^e. Otherwise a different binary-seed
prime divides that quotient and is itself repeated with a strict valuation surplus.

Credit: @perturbedmuffin. The parent reduction of @strantalis (#55882) introduces
the aggregate source accounting. Its mod-four observation comes from Adam Carter
(#1834). Notes #294371 and #312629 identified the pointwise obstruction.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R1_H3_R1_H2_R1

/-- Bound the actual source prime power when all of its transfer quotient fits in the fixed block. -/
def H1 : Prop :=
  ∀ T : Finset ℕ, (5001/5000 < ∏ q ∈ T, (1+5/(q:ℚ))) ∧
      (∀ r ∈ T, (∏ q ∈ T.erase r, (1+5/(q:ℚ))) ≤ 5001/5000) →
    ∀ c : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    T ⊆ S → (∏ p ∈ T, p ^ n.factorization p) = c →
    ∀ q ∈ n.primeFactors.erase 2 \ T, q ∣ 1+2^n.factorization 2 → n.factorization q≠1 →
      let M := 1+2^n.factorization 2
      let R := (n.primeFactors.erase 2 \ T).filter (fun p => ¬p∣M)
      let D := ∏p∈R,p^n.factorization p
      let Y := (1+q^n.factorization q)/2
      Y/(D.gcd Y)∣c → q^n.factorization q≤B

/-- Power saving with a second, explicitly linked seed prime and residual valuation capacity. -/
def H2 : Prop :=
  ∀ T : Finset ℕ, (5001/5000 < ∏ q ∈ T, (1+5/(q:ℚ))) ∧
      (∀ r ∈ T, (∏ q ∈ T.erase r, (1+5/(q:ℚ))) ≤ 5001/5000) →
    ∀ c : ℕ, ∃ k L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    T ⊆ S → (∏ p ∈ T, p ^ n.factorization p) = c →
    ∀ q ∈ n.primeFactors.erase 2 \ T, q ∣ 1+2^n.factorization 2 → n.factorization q≠1 →
      let M := 1+2^n.factorization 2
      let R := (n.primeFactors.erase 2 \ T).filter (fun p => ¬p∣M)
      let D := ∏p∈R,p^n.factorization p
      let U := (n.primeFactors.erase 2 \ T).filter (fun p => p∣M)
      let Y := (1+q^n.factorization q)/2
      let J := ∏p∈U.erase q, p^(n.factorization p-M.factorization p)
      (¬ Y/(D.gcd Y)∣c) → Y/(D.gcd Y)∣c*J →
      (∃ r∈U, r≠q ∧ r∣Y/(D.gcd Y) ∧ r∣1+q^n.factorization q ∧ M.factorization r<n.factorization r) →
      (D.gcd (1+q^n.factorization q))^(k+1)≤2^L*(q^M.factorization q)^k

open Finset

theorem budget {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (T : Finset ℕ)
    (ap : 0<n.factorization 2)
    (hx : Even (n.factorization 2)) (hq : q∈n.primeFactors.erase 2 \ T)
    (hit : q∣1+2^n.factorization 2) :
    let M := 1+2^n.factorization 2
    let U := (n.primeFactors.erase 2 \ T).filter (fun p => p∣M)
    let R := (n.primeFactors.erase 2 \ T).filter (fun p => ¬p∣M)
    let D := ∏p∈R,p^n.factorization p
    let C := ∏p∈T,p^n.factorization p
    let J := ∏p∈U.erase q,p^(n.factorization p-M.factorization p)
    let Y := (1+q^n.factorization q)/2
    Odd Y ∧ M*Y∣n ∧ Y∣(C*J)*D ∧ Y/(D.gcd Y)∣C*J := by
  intro M U R D C J Y
  obtain ⟨q2,qm⟩ := mem_erase.mp (mem_sdiff.mp hq).1
  have qp := Nat.prime_of_mem_primeFactors qm
  have two : 2∈n.primeFactors := by rw [← Nat.support_factorization,Finsupp.mem_support_iff]; omega
  have dv : q∣1+(2^(n.factorization 2/2))^2 := by
    have d : n.factorization 2/2*2=n.factorization 2 := by obtain ⟨k,h⟩ := hx; omega
    rwa [←pow_mul,d]
  have q4 : q%4=1 := by
    have : Fact q.Prime := ⟨qp⟩
    have st : q%4≠3 := by
      apply ZMod.exists_sq_eq_neg_one_iff.mp
      refine ⟨(2:ZMod q)^(n.factorization 2/2),?_⟩
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr dv
      push_cast at hz
      linear_combination -hz
    have odd := Nat.odd_iff.mp (qp.odd_of_ne_two q2)
    omega
  have yy : (1+q^n.factorization q)%4=2 := by rw [Nat.add_mod,Nat.pow_mod,q4]; simp
  have yodd : Odd Y := Nat.odd_iff.mpr (by dsimp [Y]; omega)
  have ye : 1+q^n.factorization q=2*Y := by dsimp [Y]; omega
  have yp : 0<Y := by omega
  have mp : 0<M := by dsimp [M]; positivity
  have taken : M*Y∣n := by
    have both : ({2,q}:Finset ℕ) ⊆ n.primeFactors := by
      intro r hr
      simp only [mem_insert,mem_singleton] at hr
      rcases hr with rfl|rfl <;> assumption
    have hh := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) both
    rw [Finset.prod_pair (Ne.symm q2),OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,ye] at hh
    change M*(2*Y)∣2*n at hh
    rw [show M*(2*Y)=2*(M*Y) by ring] at hh
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp hh
  have yn : Y∣n := (dvd_mul_left Y M).trans taken
  have yq : ¬q∣Y := by
    intro d
    have h : q∣1+q^n.factorization q := ye ▸ d.trans (dvd_mul_left ..)
    have eqpos := qp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors qm)
    exact qp.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self q eqpos.ne')).mp h)
  have supply : Y∣(C*J)*D := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
    intro p k pr hd
    by_cases k0 : k=0
    · simp [k0]
    have py := (dvd_pow_self p k0).trans hd
    have pm := Nat.mem_primeFactors.mpr ⟨pr,py.trans yn,hn.2.ne'⟩
    have ne2 : p≠2 := fun eq => (Nat.not_even_iff_odd.mpr yodd) (even_iff_two_dvd.mpr (eq ▸ py))
    have kt := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp (hd.trans yn)
    by_cases pt : p∈T
    · have d : p^k∣C := (pow_dvd_pow _ kt).trans (Finset.dvd_prod_of_mem _ pt)
      exact (d.trans (dvd_mul_right C J)).trans (dvd_mul_right ..)
    have ow : p∈n.primeFactors.erase 2 \ T := mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne2,pm⟩,pt⟩
    by_cases seed : p∣M
    · have mem : p∈U.erase q := mem_erase.mpr ⟨fun eq => yq (eq ▸ py),mem_filter.mpr ⟨ow,seed⟩⟩
      have budget := (Nat.factorization_le_iff_dvd (Nat.mul_pos mp yp).ne' hn.2.ne').mpr taken p
      rw [Nat.factorization_mul mp.ne' yp.ne',Finsupp.add_apply] at budget
      have yk := (pr.pow_dvd_iff_le_factorization yp.ne').mp hd
      have exp : k≤n.factorization p-M.factorization p := by omega
      have j : p^k∣J := (pow_dvd_pow p exp).trans (Finset.dvd_prod_of_mem _ mem)
      exact (j.trans (dvd_mul_left ..)).trans (dvd_mul_right ..)
    · have mem : p∈R := mem_filter.mpr ⟨ow,seed⟩
      have d : p^k∣D := (pow_dvd_pow _ kt).trans (Finset.dvd_prod_of_mem _ mem)
      exact d.trans (dvd_mul_left ..)
  refine ⟨yodd,taken,supply,?_⟩
  have h := Nat.dvd_mul_gcd_iff_dvd_mul.mpr supply
  rw [Nat.gcd_comm] at h
  have gp := Nat.gcd_pos_of_pos_right D yp
  exact (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_right D Y) gp).2 (by simpa [mul_comm] using h)

theorem saving_forces_bound {q e v k L Y B D : ℕ} (qp : 0<q) (bp : 0<B)
    (ep : v≤e) (split : 1+q^e=2*Y) (supply : Y∣B*D)
    (saving : (D.gcd (1+q^e))^(k+1)≤2^L*(q^v)^k) :
    q^e≤2^L*(2*B)^(k+1) := by
  have yp : 0<Y := by omega
  let g := D.gcd (1+q^e)
  have hg : 0<g := Nat.gcd_pos_of_pos_right D (by positivity)
  have div := Nat.dvd_mul_gcd_iff_dvd_mul.mpr supply
  have dg : Y.gcd D ∣ g := Nat.dvd_gcd (Nat.gcd_dvd_right ..)
    ((Nat.gcd_dvd_left Y D).trans (split ▸ dvd_mul_left ..))
  have yb := Nat.le_of_dvd (Nat.mul_pos bp hg) (div.trans (Nat.mul_dvd_mul_left B dg))
  have x : q^e≤(2*B)*g := by nlinarith
  have start := Nat.pow_le_pow_left x (k+1)
  rw [mul_pow] at start
  have qs := Nat.pow_le_pow_left (Nat.pow_le_pow_right qp ep) k
  have ss := (Nat.mul_le_mul_left ((2*B)^(k+1)) saving).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (2^L) qs))
  have f := start.trans ss
  rw [pow_succ] at f
  apply Nat.le_of_mul_le_mul_left (c:=(q^e)^k) _ (by positivity)
  calc
    _ ≤ (2*B)^(k+1)*(2^L*(q^e)^k) := f
    _ = _ := by ring
theorem edge {n q C Y D M : ℕ} (U : Finset ℕ) (pr : ∀r∈U, r.Prime)
    (sp : 1+q^n.factorization q=2*Y) (sup :
      Y/(D.gcd Y)∣C*∏r∈U.erase q,r^(n.factorization r-M.factorization r))
    (out : ¬Y/(D.gcd Y)∣C) :
    ∃ r∈U, r≠q ∧ r∣Y/(D.gcd Y) ∧ r∣1+q^n.factorization q ∧ M.factorization r<n.factorization r := by
  let Z := Y/(D.gcd Y)
  let J := ∏r∈U.erase q,r^(n.factorization r-M.factorization r)
  have no : ¬Z.Coprime J := fun cop => out (cop.dvd_of_dvd_mul_right sup)
  obtain ⟨r,rp,rz,rj⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
  obtain ⟨p,pm,dp⟩ := (rp.prime.dvd_finsetProd_iff _).mp rj
  obtain ⟨nq,mem⟩ := mem_erase.mp pm
  obtain rfl := (Nat.prime_dvd_prime_iff_eq rp (pr p mem)).mp (rp.dvd_of_dvd_pow dp)
  have e : n.factorization r-M.factorization r≠0 := by
    intro h
    rw [h,pow_zero] at dp
    exact rp.not_dvd_one dp
  have zy : Z∣Y := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right D Y)
  exact ⟨r,mem,nq,rz,(rz.trans zy).trans (sp ▸ dvd_mul_left ..),by omega⟩

theorem large_forces_edge {n q C Y D M k L : ℕ} (U : Finset ℕ) (pr : ∀r∈U, r.Prime)
    (qp : 0<q) (cp : 0<C) (sp : 1+q^n.factorization q=2*Y) (v : M.factorization q≤n.factorization q)
    (sup : Y/(D.gcd Y)∣C*∏r∈U.erase q,r^(n.factorization r-M.factorization r))
    (save : (D.gcd (1+q^n.factorization q))^(k+1)≤2^L*(q^M.factorization q)^k)
    (large : 2^L*(2*C)^(k+1)<q^n.factorization q) :
    ∃ r∈U, r≠q ∧ r∣Y/(D.gcd Y) ∧ r∣1+q^n.factorization q ∧ M.factorization r<n.factorization r := by
  apply edge U pr sp sup
  intro div
  have yp : 0<Y := by omega
  have gd := Nat.gcd_dvd_right D Y
  have src : Y∣C*D := by
    have h := Nat.mul_dvd_mul_right div (D.gcd Y)
    rw [Nat.div_mul_cancel gd] at h
    exact h.trans (Nat.mul_dvd_mul_left C (Nat.gcd_dvd_left D Y))
  exact (Nat.not_le.mpr large) (saving_forces_bound qp cp v sp src save)

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R1_H3_R1.H2 := by
  intro simple linked T hm c
  obtain ⟨B,bound⟩ := simple T hm c
  obtain ⟨k,L,save⟩ := linked T hm c
  let P := (1+B)^(k+1)
  refine ⟨k,max L P,?_⟩
  intro n hn ns S hS mins prod d4 h3 h5 h7 h19 allN d16 m64 h31 cutoff h223 h607 a48
    mass sub block q mem binary rep
  dsimp only
  let M := 1+2^n.factorization 2
  let U := (n.primeFactors.erase 2 \ T).filter (fun p => p∣M)
  let R := (n.primeFactors.erase 2 \ T).filter (fun p => ¬p∣M)
  let D := ∏p∈R,p^n.factorization p
  let Y := (1+q^n.factorization q)/2
  let J := ∏p∈U.erase q,p^(n.factorization p-M.factorization p)
  have aq : n.factorization 2=padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have aeven : Even (n.factorization 2) := aq ▸ even_iff_two_dvd.mpr ((by decide : 2∣4).trans d4)
  have ap : 0<n.factorization 2 := aq ▸ (by decide : 0<48).trans_le a48
  obtain ⟨yo,_,_,paid⟩ := budget hn T ap aeven mem binary
  change Y/(D.gcd Y)∣(∏p∈T,p^n.factorization p)*J at paid
  rw [block] at paid
  have qmem := (mem_erase.mp (mem_sdiff.mp mem).1).2
  have qp := Nat.prime_of_mem_primeFactors qmem
  by_cases terminal : Y/(D.gcd Y)∣c
  · have bnd := bound n hn ns S hS mins prod d4 h3 h5 h7 h19 allN d16 m64 h31 cutoff h223 h607
        a48 mass sub block q mem binary rep terminal
    have gd := Nat.le_of_dvd (show 0<1+q^n.factorization q by positivity) (Nat.gcd_dvd_right D _)
    have upper : D.gcd (1+q^n.factorization q) ≤ 1+B := gd.trans (Nat.add_le_add_left bnd 1)
    have pos : 0<(q^M.factorization q)^k := pow_pos (pow_pos qp.pos _) _
    exact (Nat.pow_le_pow_left upper (k+1)).trans ((show P<2^P from Nat.lt_two_pow_self).le.trans
      ((Nat.pow_le_pow_right (by decide : 0<2) (le_max_right L P)).trans
        (Nat.le_mul_of_pos_right _ pos)))
  · have pru : ∀r∈U, r.Prime := fun r h =>
      Nat.prime_of_mem_primeFactors (mem_erase.mp (mem_sdiff.mp (mem_filter.mp h).1).1).2
    have qr := Nat.odd_iff.mp (qp.odd_of_ne_two (mem_erase.mp (mem_sdiff.mp mem).1).1)
    have qrpow : q^n.factorization q%2=1 := by rw [Nat.pow_mod,qr,one_pow]; decide
    have split_aux (x : ℕ) (h : x%2=1) : 1+x=2*((1+x)/2) := by
      clear * - x h
      omega
    have split := split_aux _ qrpow
    have link := edge U pru split paid terminal
    have s := save n hn ns S hS mins prod d4 h3 h5 h7 h19 allN d16 m64 h31 cutoff h223 h607
      a48 mass sub block q mem binary rep terminal paid link
    exact s.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) (le_max_left L P)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R1_H3_R1_H2_R1
