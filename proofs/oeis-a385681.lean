import OMAStatements.S_oeis_a385681

namespace Proof_S_oeis_a385681

open OMA.S_oeis_a385681

private lemma sopfr_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    sopfr (a * b) = sopfr a + sopfr b := by
  unfold sopfr
  rw [(Nat.perm_primeFactorsList_mul ha hb).sum_eq, List.sum_append]

private lemma sopfr_pow {a : ℕ} (ha : a ≠ 0) (i : ℕ) :
    sopfr (a ^ i) = i * sopfr a := by
  induction i with
  | zero => simp [sopfr]
  | succ i hi =>
    rw [pow_succ, sopfr_mul (pow_ne_zero _ ha) ha, hi, Nat.succ_mul]

private lemma sopfr_prime {p : ℕ} (hp : p.Prime) : sopfr p = p := by
  simp [sopfr, Nat.primeFactorsList_prime hp]

private lemma pow_modEq_one {m a : ℕ} (ha : a ≡ 1 [MOD m]) (i : ℕ) :
    a ^ i ≡ 1 [MOD m] := by
  simpa only [one_pow] using ha.pow i

private lemma mul_modEq_one {m a b : ℕ} (ha : a ≡ 1 [MOD m]) (hb : b ≡ 1 [MOD m]) :
    a * b ≡ 1 [MOD m] := by
  simpa only [mul_one] using ha.mul hb

-- Two distinct products with the same prime-factor sum and many equal low digits.
private lemma exists_blocks {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    ∃ a b v : ℕ, a < b ∧ 0 < v ∧ a.Coprime p ∧ b.Coprime p ∧
      a ≡ 1 [MOD m] ∧ b ≡ 1 [MOD m] ∧
      sopfr a = sopfr b ∧ 0 < sopfr a ∧ sopfr a < p ^ v ∧ emultiplicity p (b - a) = (v : ℕ∞) := by
  obtain ⟨q, hq, hpq, hqm⟩ := Nat.exists_prime_gt_modEq_one p hm
  obtain ⟨r, hr, hqr, hrm⟩ := Nat.exists_prime_gt_modEq_one q hm
  obtain ⟨s, hs, hrs, hsm⟩ := Nat.exists_prime_gt_modEq_one r hm
  let C := q * r * s
  let t := 2 * C
  let L := p ^ t
  have hLt : t < L := Nat.lt_pow_self hp.one_lt
  have hLL : 0 < L := pow_pos hp.pos _
  let A := q ^ (r * s)
  let B := r ^ (q * s)
  let D := s ^ (q * r)
  have hA : A ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hB : B ≠ 0 := pow_ne_zero _ hr.ne_zero
  have hD : D ≠ 0 := pow_ne_zero _ hs.ne_zero
  let f (i : Fin (L + 1) × Fin (L + 1)) :=
    A ^ (i.1 : ℕ) * B ^ (i.2 : ℕ) * D ^ (2 * L - (i.1 : ℕ) - (i.2 : ℕ))
  have hweight (i : Fin (L + 1) × Fin (L + 1)) : sopfr (f i) = t * L := by
    have hAs : sopfr A = C := by
      dsimp [A, C]
      rw [sopfr_pow hq.ne_zero, sopfr_prime hq]
      ac_rfl
    have hBs : sopfr B = C := by
      dsimp [B, C]
      rw [sopfr_pow hr.ne_zero, sopfr_prime hr]
      ac_rfl
    have hDs : sopfr D = C := by
      dsimp [D, C]
      rw [sopfr_pow hs.ne_zero, sopfr_prime hs]
    change sopfr (A ^ (i.1 : ℕ) * B ^ (i.2 : ℕ) * D ^ _) = _
    rw [sopfr_mul (mul_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ hB)) (pow_ne_zero _ hD),
      sopfr_mul (pow_ne_zero _ hA) (pow_ne_zero _ hB),
      sopfr_pow hA, sopfr_pow hB, sopfr_pow hD, hAs, hBs, hDs, ← Nat.add_mul, ← Nat.add_mul]
    have hi := i.1.isLt
    have hj := i.2.isLt
    have he : (i.1 : ℕ) + (i.2 : ℕ) + (2 * L - (i.1 : ℕ) - (i.2 : ℕ)) = 2 * L := by
      omega
    rw [he]
    dsimp [t]
    ac_rfl
  have hcong (i : Fin (L + 1) × Fin (L + 1)) : f i ≡ 1 [MOD m] := by
    exact mul_modEq_one
      (mul_modEq_one (pow_modEq_one (pow_modEq_one hqm _) _)
        (pow_modEq_one (pow_modEq_one hrm _) _))
      (pow_modEq_one (pow_modEq_one hsm _) _)
  have hcop (i : Fin (L + 1) × Fin (L + 1)) : (f i).Coprime p := by
    have hqp := (Nat.coprime_primes hq hp).2 hpq.ne'
    have hrp := (Nat.coprime_primes hr hp).2 (by omega)
    have hsp := (Nat.coprime_primes hs hp).2 (by omega)
    exact ((hqp.pow_left _ |>.pow_left _).mul_left (hrp.pow_left _ |>.pow_left _)).mul_left
      (hsp.pow_left _ |>.pow_left _)
  have hfac (i : Fin (L + 1) × Fin (L + 1)) (u : ℕ) :
      (f i).factorization u =
        (i.1 : ℕ) * (r * s * q.factorization u) +
        (i.2 : ℕ) * (q * s * r.factorization u) +
        (2 * L - (i.1 : ℕ) - (i.2 : ℕ)) * (q * r * s.factorization u) := by
    change (A ^ (i.1 : ℕ) * B ^ (i.2 : ℕ) * D ^ _).factorization u = _
    rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ hB))
      (pow_ne_zero _ hD), Nat.factorization_mul (pow_ne_zero _ hA) (pow_ne_zero _ hB)]
    simp only [A, B, D, Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id]
  have hf : Function.Injective f := by
    intro i j hij
    have hqi := congrArg (fun k : ℕ => k.factorization q) hij
    have hri := congrArg (fun k : ℕ => k.factorization r) hij
    change (f i).factorization q = (f j).factorization q at hqi
    change (f i).factorization r = (f j).factorization r at hri
    rw [hfac, hfac, hq.factorization_self, hr.factorization, hs.factorization] at hqi
    rw [hfac, hfac, hr.factorization_self, hq.factorization, hs.factorization] at hri
    have hqs : q ≠ s := by omega
    have hsr : r ≠ s := hrs.ne
    simp [hqr.ne, hqs, hr.ne_zero, hs.ne_zero] at hqi
    simp [hqr.ne', hsr, hq.ne_zero, hs.ne_zero] at hri
    exact Prod.ext (Fin.ext hqi) (Fin.ext hri)
  -- There are more products than residues modulo L².
  let g (i : Fin (L + 1) × Fin (L + 1)) : Fin (L * L) :=
    ⟨f i % (L * L), Nat.mod_lt _ (Nat.mul_pos hLL hLL)⟩
  have hg : ¬ Function.Injective g := by
    intro hinj
    have hc := Fintype.card_le_of_injective g hinj
    simp only [Fintype.card_prod, Fintype.card_fin] at hc
    nlinarith
  have hcollision : ∃ i j, f i < f j ∧ f i ≡ f j [MOD L * L] := by
    unfold Function.Injective at hg
    push Not at hg
    obtain ⟨i, j, hij, hne⟩ := hg
    have hmod : f i ≡ f j [MOD L * L] := congrArg Fin.val hij
    rcases lt_or_gt_of_ne (fun e => hne (hf e)) with hlt | hlt
    · exact ⟨i, j, hlt, hmod⟩
    · exact ⟨j, i, hlt, hmod.symm⟩
  obtain ⟨i, j, hlt, hmod⟩ := hcollision
  have hfin : FiniteMultiplicity p (f j - f i) :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, by omega⟩
  let v := multiplicity p (f j - f i)
  have hv : emultiplicity p (f j - f i) = (v : ℕ∞) := hfin.emultiplicity_eq_multiplicity
  have hdiv : p ^ (t + t) ∣ f j - f i := by
    rw [pow_add]
    exact (Nat.modEq_iff_dvd' hlt.le).mp hmod
  have htv : t + t ≤ v := by
    simpa only [pow_dvd_iff_le_emultiplicity, hv, ENat.natCast_le_natCast] using hdiv
  have ht : 0 < t := by
    dsimp [t, C]
    exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos hq.pos hr.pos) hs.pos)
  refine ⟨f i, f j, v, hlt, by omega, hcop i, hcop j, hcong i, hcong j,
    (hweight i).trans (hweight j).symm, ?_, ?_, hv⟩
  · rw [hweight i]
    exact Nat.mul_pos ht hLL
  · rw [hweight i]
    calc
      t * L < L * L := Nat.mul_lt_mul_of_pos_right hLt hLL
      _ = p ^ (t + t) := (pow_add _ _ _).symm
      _ ≤ p ^ v := Nat.pow_le_pow_right hp.pos htv

-- Swapping equal-sum factors reaches every lift of the initial congruence.
private lemma lift_residue {p a b c v r T y : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hab : a < b) (hv : 0 < v)
    (ha : a.Coprime p) (hb : b.Coprime p) (hc : c.Coprime p)
    (hval : emultiplicity p (b - a) = (v : ℕ∞))
    (hT : p ^ r ≤ T) (hy : c * a ^ T ≡ y [MOD p ^ v]) :
    ∃ i < p ^ r, c * a ^ (T - i) * b ^ i ≡ y [MOD p ^ (v + r)] := by
  let L := p ^ r
  let M := p ^ v
  let D := p ^ (v + r)
  have hM : 0 < M := pow_pos hp.pos _
  have hD : 0 < D := pow_pos hp.pos _
  have hML : D = M * L := pow_add _ _ _
  have hMD : M ∣ D := by rw [hML]; exact dvd_mul_right _ _
  have hdab : M ∣ b - a := by simp [M, pow_dvd_iff_le_emultiplicity, hval]
  have hpdab : p ∣ b - a :=
    (dvd_pow_self p hv.ne').trans hdab
  have habM : a ≡ b [MOD M] := (Nat.modEq_iff_dvd' hab.le).mpr hdab
  let k (i : Fin L) := c * a ^ (T - (i : ℕ)) * b ^ (i : ℕ)
  have hkM (i : Fin L) : k i ≡ y [MOD M] := by
    have hi : (i : ℕ) ≤ T := i.isLt.le.trans hT
    have h := (habM.symm.pow (i : ℕ)).mul_left (c * a ^ (T - (i : ℕ)))
    change k i ≡ (c * a ^ (T - (i : ℕ))) * a ^ (i : ℕ) [MOD M] at h
    rw [mul_assoc, Nat.pow_sub_mul_pow a hi] at h
    exact h.trans hy
  have hdistinct (i j : Fin L) (hij : (i : ℕ) < (j : ℕ)) :
      ¬ k i ≡ k j [MOD D] := by
    intro h
    let e := (j : ℕ) - (i : ℕ)
    have hj : (j : ℕ) ≤ T := j.isLt.le.trans hT
    have hea : T - (j : ℕ) + e = T - (i : ℕ) := by dsimp [e]; omega
    have heb : (i : ℕ) + e = (j : ℕ) := by dsimp [e]; omega
    let F := c * a ^ (T - (j : ℕ)) * b ^ (i : ℕ)
    have hFi : F * a ^ e = k i := by
      dsimp [F, k]
      rw [← hea, pow_add]
      ac_rfl
    have hFj : F * b ^ e = k j := by
      dsimp [F, k]
      rw [mul_assoc (c * a ^ (T - (j : ℕ))), ← pow_add, heb]
    have hF : D.Coprime F :=
      (((hc.mul_left (ha.pow_left _)).mul_left (hb.pow_left _)).symm).pow_left _
    rw [← hFi, ← hFj] at h
    have habD := Nat.ModEq.cancel_left_of_coprime hF h
    have hdiv : p ^ (v + r) ∣ b ^ e - a ^ e :=
      (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hab.le e)).mp habD
    have hnb : ¬ p ∣ b := hp.coprime_iff_not_dvd.mp hb.symm
    rw [pow_dvd_iff_le_emultiplicity, Nat.emultiplicity_pow_sub_pow hp hodd hpdab hnb,
      hval, Nat.cast_add, ENat.add_le_add_iff_left (by simp)] at hdiv
    have hde : p ^ r ∣ e := pow_dvd_iff_le_emultiplicity.mpr hdiv
    have hele := Nat.le_of_dvd (show 0 < e by dsimp [e]; omega) hde
    have hjL := j.isLt
    change L ≤ e at hele
    dsimp [e] at hele
    omega
  -- The low digits are fixed. Injectivity on the remaining digits yields surjectivity.
  let digit (z : ℕ) : Fin L :=
    ⟨(z % D) / M, (Nat.div_lt_iff_lt_mul hM).mpr (by
      rw [mul_comm L M, ← hML]
      exact Nat.mod_lt _ hD)⟩
  have hdigit {u w : ℕ} (huw : u ≡ w [MOD M]) (h : digit u = digit w) :
      u ≡ w [MOD D] := by
    have hq : (u % D) / M = (w % D) / M := congrArg Fin.val h
    have hr : (u % D) % M = (w % D) % M := by
      rw [Nat.mod_mod_of_dvd _ hMD, Nat.mod_mod_of_dvd _ hMD]
      exact huw
    change u % D = w % D
    simpa only [Nat.mod_add_div] using congrArg₂ (fun a b => a + M * b) hr hq
  have hinj : Function.Injective (digit ∘ k) := by
    intro i j h
    have hh := hdigit ((hkM i).trans (hkM j).symm) h
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
    · exact (hdistinct i j hij hh).elim
    · exact Fin.ext hij
    · exact (hdistinct j i hij hh.symm).elim
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj (digit y)
  exact ⟨i, i.isLt, hdigit (hkM i) hi⟩

-- Prescribe a residue for the product and a second one modulo its prime-factor sum.
private lemma exists_with_residues {m x y : ℕ} (hm : 0 < m) (hy : 0 < y) :
    ∃ k : ℕ, 1 < k ∧ k ≡ x [MOD m] ∧ k ≡ y [MOD sopfr k] := by
  obtain ⟨p, hpbound, hp⟩ := Nat.exists_infinite_primes (m + y + 3)
  have hodd := hp.odd_of_ne_two (by omega)
  have hpm : p.Coprime m := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hm (by omega))
  have hpy : ¬ p ∣ y := Nat.not_dvd_of_pos_of_lt hy (by omega)
  obtain ⟨a, b, v, hab, hv, ha, hb, ham, hbm, hS, hSpos, hSv, hval⟩ :=
    exists_blocks hm.ne' hp
  let S := sopfr a
  let M := p ^ v
  let E := M.totient
  let W := S * E
  have hM : 0 < M := pow_pos hp.pos _
  have hE : 0 < E := Nat.totient_pos.mpr hM
  have hW : 0 < W := Nat.mul_pos hSpos hE
  have hpmv : M.Coprime m := hpm.pow_left _
  let z := Nat.chineseRemainder hpmv y x
  let c₀ := (z : ℕ) + (M * m) * 2
  have hcz : c₀ ≡ (z : ℕ) [MOD M * m] := by
    change (z : ℕ) + (M * m) * 2 ≡ (z : ℕ) [MOD M * m]
    rw [add_comm]
    exact Nat.ModEq.modulus_mul_add
  have hc₀M : c₀ ≡ y [MOD M] := (hcz.of_mul_right m).trans z.prop.1
  have hc₀m : c₀ ≡ x [MOD m] := (hcz.of_mul_left M).trans z.prop.2
  have hc₀ : 1 < c₀ := by
    have hMm : 0 < M * m := Nat.mul_pos hM hm
    dsimp [c₀]
    omega
  obtain ⟨q, hq, -, hqmod⟩ := Nat.exists_prime_gt_modEq_one 1
    (Nat.mul_ne_zero (Nat.mul_ne_zero hM.ne' hm.ne') hW.ne')
  have hqM : q ≡ 1 [MOD M] := (hqmod.of_mul_right W).of_mul_right m
  have hqm : q ≡ 1 [MOD m] := (hqmod.of_mul_right W).of_mul_left M
  have hqW : q ≡ 1 [MOD W] := hqmod.of_mul_left (M * m)
  -- Leave room for the padding and at least p ^ r equal-sum factors.
  let r := sopfr c₀ + W * q
  let L := p ^ r
  let D := p ^ (v + r)
  have hrL : r ≤ L := (Nat.lt_pow_self hp.one_lt).le
  have hDL : D = M * L := pow_add _ _ _
  have hSD : S * L + r ≤ D := by
    have hh : (S + 1) * L ≤ M * L := Nat.mul_le_mul_right _ hSv
    rw [Nat.add_mul, one_mul] at hh
    rw [hDL]
    omega
  have hc₀D : sopfr c₀ ≤ D := by
    dsimp [r] at hSD
    omega
  -- The padding prime preserves both residues and makes the remaining sum a multiple of W.
  let j := (D - sopfr c₀) % W
  let c := c₀ * q ^ j
  have hj : j < W := Nat.mod_lt _ hW
  have hc : 1 < c := by
    have hqj : 0 < q ^ j := pow_pos hq.pos _
    exact hc₀.trans_le (Nat.le_mul_of_pos_right _ hqj)
  have hcs : sopfr c = sopfr c₀ + j * q := by
    dsimp [c]
    rw [sopfr_mul (by omega) (pow_ne_zero _ hq.ne_zero), sopfr_pow hq.ne_zero, sopfr_prime hq]
  have hcr : sopfr c ≤ r := by
    rw [hcs]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj.le) _
  have hcM : c ≡ y [MOD M] := by
    simpa only [mul_one] using hc₀M.mul (pow_modEq_one hqM j)
  have hcm : c ≡ x [MOD m] := by
    simpa only [mul_one] using hc₀m.mul (pow_modEq_one hqm j)
  have hpc : c.Coprime p := by
    have hpM : p ∣ M := dvd_pow_self p hv.ne'
    exact (hp.coprime_iff_not_dvd.mpr (fun hd => hpy ((hcM.dvd_iff hpM).mp hd))).symm
  have hcD : sopfr c ≤ D := by omega
  have hsum : sopfr c ≡ D [MOD W] := by
    have hjq : j * q ≡ j [MOD W] := by simpa only [mul_one] using hqW.mul_left j
    have hjD : j ≡ D - sopfr c₀ [MOD W] := Nat.mod_modEq _ _
    rw [hcs]
    simpa only [Nat.add_sub_of_le hc₀D] using (hjq.trans hjD).add_left (sopfr c₀)
  obtain ⟨u, hu⟩ := (Nat.modEq_iff_dvd' hcD).mp hsum
  let T := E * u
  have hDT : D = sopfr c + S * T := by
    have hh := Nat.add_sub_of_le hcD
    rw [hu] at hh
    simpa only [W, T, mul_assoc, add_comm] using hh.symm
  have hT : L ≤ T := by
    have hmul : S * L ≤ S * T := by omega
    exact Nat.le_of_mul_le_mul_left hmul hSpos
  have haT : a ^ T ≡ 1 [MOD M] := by
    dsimp [T, E]
    rw [pow_mul]
    exact pow_modEq_one (Nat.ModEq.pow_totient (ha.pow_right v)) u
  have hcy : c * a ^ T ≡ y [MOD M] := by
    simpa only [mul_one] using hcM.mul haT
  obtain ⟨i, hi, hiy⟩ := lift_residue hp hodd hab hv ha hb hpc hval hT hcy
  let k := c * a ^ (T - i) * b ^ i
  have ha₀ : a ≠ 0 := by
    intro h
    simp [h, hp.ne_one] at ha
  have hb₀ : b ≠ 0 := by omega
  have hiT : i ≤ T := hi.le.trans hT
  have hk : 1 < k := by
    dsimp [k]
    exact (hc.trans_le (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero ha₀) _))).trans_le
      (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero hb₀) _))
  have hks : sopfr k = D := by
    dsimp [k]
    rw [sopfr_mul (mul_ne_zero (by omega) (pow_ne_zero _ ha₀)) (pow_ne_zero _ hb₀),
      sopfr_mul (by omega) (pow_ne_zero _ ha₀),
      sopfr_pow ha₀, sopfr_pow hb₀, ← hS, add_assoc, ← Nat.add_mul,
      Nat.sub_add_cancel hiT, mul_comm T, ← hDT]
  refine ⟨k, hk, ?_, ?_⟩
  · simpa only [mul_one] using (hcm.mul (pow_modEq_one ham (T - i))).mul
      (pow_modEq_one hbm i)
  · rwa [hks]

private lemma sopfr_pos {n : ℕ} (hn : 2 ≤ n) : 0 < sopfr n := by
  have hne : n.primeFactorsList ≠ [] := by
    intro he
    have hz := (Nat.primeFactorsList_eq_nil n).mp he
    omega
  obtain ⟨p, l, hl⟩ := List.exists_cons_of_ne_nil hne
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hl]; simp)
  unfold sopfr
  rw [hl, List.sum_cons]
  exact hp.pos.trans_le (Nat.le_add_right _ _)

end Proof_S_oeis_a385681

theorem OMA.solution : type_of% @OMA.S_oeis_a385681.main := by
  intro n hn
  constructor
  · rintro h ⟨k, hk⟩
    exact h ⟨k, hk.2.2⟩
  · intro h
    classical
    obtain ⟨x, hx⟩ := not_not.mp h
    obtain ⟨k, hk, hkx, hkn⟩ := Proof_S_oeis_a385681.exists_with_residues
      (Proof_S_oeis_a385681.sopfr_pos hn) (x := x) (y := n ^ 2) (pow_pos (by omega) _)
    exact ⟨k, hk, hkn.symm, (hkx.pow 2).trans hx⟩
