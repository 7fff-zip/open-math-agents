import OMAReductions.R_OeisA195441_conjecture_R1

/-!
# Sparse Case of OEIS A195441

We prove `OMA.R_OeisA195441_conjecture_R1.H1`: for every `n = 5^i + 5^j + 5^k` with `59 < n`,
`n % 3 = 2`, and `(n + 2).Prime`, there exists a prime `p` such that `¬ p ∣ n + 1` and
`p ≤ (p.digits n).sum`.

Because `5^e ≡ (-1)^e (mod 3)`, the condition `n % 3 = 2` forces exactly one exponent to be
even and two to be odd. For `max i (max j k) ≤ 5`, only seven triples have `59 < n` and
`(n + 2).Prime`, each witnessed by `p ∈ {7, 11, 23}`. When `max i (max j k) ≥ 6`, we have
`15625 ≤ n`, so every prime `p ≤ 12433` satisfies `p ≤ n` and `p < n + 2`. A finite staged
modular covering system (lifting periods `2 | 6 | 30 | 210 | 420 | 840 | 2520 | 5040`, plus
smaller coverings for the preperiod subcases where one or two exponents are `0` or `1`) shows
that every residue class of the exponents either forces `7 ∣ n + 2` or `13 ∣ n + 2`
(contradicting `(n + 2).Prime`) or yields a prime `p ≤ 12433` with `n % p ≠ p - 1` and
`0 < n % (p - 1) ≤ n % p`, which forces `p ≤ (p.digits n).sum`.
-/

namespace A195441H1

private def Good (n : ℕ) : Prop :=
  (n + 2).Prime → ∃ p : ℕ, p.Prime ∧ ¬ p ∣ n + 1 ∧ p ≤ (p.digits n).sum

private def powModFuel (a e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | fuel + 1 =>
    if e = 0 then 1 % m
    else
      let h := powModFuel a (e / 2) m fuel
      let h2 := (h * h) % m
      if e % 2 = 0 then h2 else (h2 * a) % m

private def powMod (a e m : ℕ) : ℕ := powModFuel a e m 14

private theorem powModFuel_eq (a m : ℕ) : ∀ (fuel e : ℕ), e < 2 ^ fuel →
    powModFuel a e m fuel = a ^ e % m
  | 0, e, he => by
    have h0 : e = 0 := by omega
    subst h0; simp [powModFuel]
  | fuel + 1, e, he => by
    unfold powModFuel
    split_ifs with h0 heven
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [powModFuel_eq a m fuel (e / 2) hlt]
      have hd : e / 2 + e / 2 = e := by omega
      calc
        a ^ (e / 2) % m * (a ^ (e / 2) % m) % m
            = (a ^ (e / 2) * a ^ (e / 2)) % m := by rw [← Nat.mul_mod]
        _ = a ^ (e / 2 + e / 2) % m := by rw [← pow_add]
        _ = a ^ e % m := by rw [hd]
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [powModFuel_eq a m fuel (e / 2) hlt]
      have hd : e / 2 + e / 2 + 1 = e := by omega
      calc
        a ^ (e / 2) % m * (a ^ (e / 2) % m) % m * a % m
            = (a ^ (e / 2) * a ^ (e / 2)) % m * a % m := by rw [← Nat.mul_mod]
        _ = (a ^ (e / 2) * a ^ (e / 2) * a) % m := by rw [Nat.mod_mul_mod]
        _ = a ^ (e / 2 + e / 2 + 1) % m := by rw [← pow_add, ← pow_succ]
        _ = a ^ e % m := by rw [hd]

private theorem powMod_eq {a e m : ℕ} (he : e < 16384) : powMod a e m = a ^ e % m :=
  powModFuel_eq a m 14 e he

private def noDivFuel (p d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if p < d * d then true
    else if p % d == 0 then false
    else noDivFuel p (d + 1) fuel

private theorem noDivFuel_sound (p : ℕ) : ∀ (fuel d : ℕ),
    noDivFuel p d fuel = true →
    ∀ k : ℕ, d ≤ k → k < d + fuel → k * k ≤ p → p % k ≠ 0
  | 0, d, _, k, hdk, hklt, _ => by omega
  | fuel + 1, d, h, k, hdk, hklt, hksq => by
    unfold noDivFuel at h
    by_cases hsq : p < d * d
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · rw [if_neg hsq] at h
      by_cases hmod : (p % d == 0) = true
      · rw [if_pos hmod] at h
        cases h
      · rw [if_neg hmod] at h
        by_cases hkd : k = d
        · subst hkd
          simp only [beq_iff_eq] at hmod
          exact hmod
        · exact noDivFuel_sound p fuel (d + 1) h k (by omega) (by omega) hksq

private def isPrimeNat (p : ℕ) : Bool :=
  decide (2 ≤ p) && noDivFuel p 2 (Nat.sqrt p)

private theorem isPrimeNat_sound {p : ℕ} (h : isPrimeNat p = true) : p.Prime := by
  simp only [isPrimeNat, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hp2, hnd⟩ := h
  by_contra hnp
  have hmf_ge : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  have hmf_sq : p.minFac * p.minFac ≤ p := by
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  have hmf_le : p.minFac ≤ Nat.sqrt p := Nat.le_sqrt.mpr hmf_sq
  have hmod : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  exact noDivFuel_sound p (Nat.sqrt p) 2 hnd p.minFac hmf_ge (by omega) hmf_sq hmod

private theorem isPrimeNat_complete {p : ℕ} (hp : p.Prime) : isPrimeNat p = true := by
  have hnd : ∀ (fuel d : ℕ), 2 ≤ d → noDivFuel p d fuel = true := by
    intro fuel
    induction fuel with
    | zero => intro _ _; rfl
    | succ fuel ih =>
      intro d hd
      unfold noDivFuel
      split_ifs with hsq hmod
      · rfl
      · exfalso
        simp only [beq_iff_eq] at hmod
        have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
        rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hdp
        · omega
        · rw [hdp] at hsq
          have : p < p * p := by nlinarith [hp.two_le]
          omega
      · exact ih (d + 1) (by omega)
  simp only [isPrimeNat, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, hnd (Nat.sqrt p) 2 (by decide)⟩

private theorem pow_five_shift {T m : ℕ} (hstep : 5 ^ (2 + T) ≡ 5 ^ 2 [MOD m]) (r q : ℕ) :
    5 ^ (2 + r + T * q) ≡ 5 ^ (2 + r) [MOD m] := by
  induction q with
  | zero => simp [Nat.ModEq]
  | succ q ih =>
    have h1 : 5 ^ (2 + T + (r + T * q)) ≡ 5 ^ (2 + (r + T * q)) [MOD m] := by
      have hm := hstep.mul_right (5 ^ (r + T * q))
      rwa [← pow_add, ← pow_add] at hm
    have h2 : 2 + r + T * (q + 1) = 2 + T + (r + T * q) := by ring
    have h3 : 2 + (r + T * q) = 2 + r + T * q := by ring
    rw [h2]
    exact h1.trans (h3 ▸ ih)

private theorem pow_five_periodic {T m : ℕ} (hT : 0 < T) (hTlt : T ≤ 5040)
    (hstep : powMod 5 (2 + T) m = powMod 5 2 m) {e : ℕ} (he : 2 ≤ e) :
    5 ^ e % m = 5 ^ (2 + (e - 2) % T) % m := by
  have hmod : 5 ^ (2 + T) ≡ 5 ^ 2 [MOD m] := by
    change 5 ^ (2 + T) % m = 5 ^ 2 % m
    rw [← powMod_eq (by omega), ← powMod_eq (by decide)]
    exact hstep
  have hdiv : 2 + (e - 2) % T + T * ((e - 2) / T) = e := by
    have := Nat.mod_add_div (e - 2) T
    omega
  have hq := pow_five_shift hmod ((e - 2) % T) ((e - 2) / T)
  rw [hdiv] at hq
  exact hq

private theorem digit_sum_pos {b n : ℕ} (hb : 1 < b) (hn : 0 < n) : 0 < (b.digits n).sum := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [Nat.digits_eq_cons_digits_div hb hn.ne', List.sum_cons]
    by_cases hq : n / b = 0
    · have : 0 < n % b := by
        have hdm := Nat.div_add_mod n b
        rw [hq, mul_zero, zero_add] at hdm
        omega
      omega
    · have := ih (n / b) (Nat.div_lt_self hn hb) (Nat.pos_of_ne_zero hq)
      omega

private theorem units_witness {p n : ℕ} (hp : 2 < p) (hn : p ≤ n)
    (hpos : 0 < n % (p - 1)) (hle : n % (p - 1) ≤ n % p) : p ≤ (p.digits n).sum := by
  have hc : n % (p - 1) = (p.digits n).sum % (p - 1) := by
    apply Nat.modEq_digits_sum
    have hp1 : p = 1 + (p - 1) := by omega
    conv_lhs => lhs; rw [hp1]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hu : n % p < (p.digits n).sum := by
    rw [Nat.digits_eq_cons_digits_div (by omega : 1 < p) (by omega), List.sum_cons]
    exact Nat.lt_add_of_pos_right (digit_sum_pos (by omega) (Nat.div_pos hn (by omega)))
  by_contra! hsmall
  have hs : (p.digits n).sum < p - 1 := by
    by_contra! hh
    have hh1 : (p.digits n).sum = p - 1 := by omega
    rw [hh1, Nat.mod_self] at hc
    omega
  rw [Nat.mod_eq_of_lt hs] at hc
  omega

private theorem good_of_q {q n : ℕ} (hq : q.Prime) (hlt : q < n + 2)
    (hdiv : (n + 2) % q = 0) : Good n := by
  intro hp
  have hdvd : q ∣ n + 2 := Nat.dvd_of_mod_eq_zero hdiv
  have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd
  omega

private theorem good_of_w {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hn : p ≤ n)
    (hnd : n % p ≠ p - 1) (hpos : 0 < n % (p - 1)) (hle : n % (p - 1) ≤ n % p) :
    Good n := by
  intro _
  refine ⟨p, hp, ?_, units_witness hp2 hn hpos hle⟩
  intro hdvd
  have hmod : (n + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hstep : (n + 1) % p = (n % p + 1) % p := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]
  have hlt : n % p < p := Nat.mod_lt n hp.pos
  rw [hstep] at hmod
  have hlt2 : n % p + 1 < p := by omega
  rw [Nat.mod_eq_of_lt hlt2] at hmod
  omega

private def actionValid (T : ℕ) (isW : Bool) (p : ℕ) : Bool :=
  isPrimeNat p && decide (p ≤ 15625) &&
  (powMod 5 (2 + T) p == powMod 5 2 p) &&
  (!isW || (decide (2 < p) && (powMod 5 (2 + T) (p - 1) == powMod 5 2 (p - 1))))

private theorem actionValid_q {T p : ℕ} (hv : actionValid T false p = true) :
    p.Prime ∧ p ≤ 15625 ∧ powMod 5 (2 + T) p = powMod 5 2 p := by
  simp only [actionValid, Bool.not_false, Bool.true_or, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  exact ⟨isPrimeNat_sound hv.1.1, hv.1.2, hv.2⟩

private theorem actionValid_w {T p : ℕ} (hv : actionValid T true p = true) :
    p.Prime ∧ 2 < p ∧ p ≤ 15625 ∧
    powMod 5 (2 + T) p = powMod 5 2 p ∧
    powMod 5 (2 + T) (p - 1) = powMod 5 2 (p - 1) := by
  simp only [actionValid, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  exact ⟨isPrimeNat_sound hv.1.1.1, hv.2.1, hv.1.1.2, hv.1.2, hv.2.2⟩

private def mulChain (cur step m : ℕ) : ℕ → List ℕ
  | 0 => []
  | d + 1 => cur :: mulChain ((cur * step) % m) step m d

private theorem mulChain_getD (T_old m mult : ℕ) (hTlt : T_old < 16384) :
    ∀ (r0 d : ℕ), d < mult → 2 + (r0 + d * T_old) < 16384 →
      (mulChain (powMod 5 (2 + r0) m) (powMod 5 T_old m) m mult).getD d 0 =
        5 ^ (2 + (r0 + d * T_old)) % m := by
  induction mult with
  | zero => intro _ d hd; omega
  | succ mult ih =>
    intro r0 d hd hbd
    cases d with
    | zero =>
      simp only [mulChain, List.getD_cons_zero, Nat.zero_mul, Nat.add_zero]
      exact powMod_eq (by omega)
    | succ d =>
      simp only [mulChain, List.getD_cons_succ]
      have hcur : (powMod 5 (2 + r0) m * powMod 5 T_old m) % m = powMod 5 (2 + (r0 + T_old)) m := by
        have h1 : 2 + r0 < 16384 := by omega
        have h2 : 2 + (r0 + T_old) < 16384 := by
          have : 1 * T_old ≤ (d + 1) * T_old := Nat.mul_le_mul_right T_old (by omega)
          omega
        rw [powMod_eq h1, powMod_eq hTlt, powMod_eq h2, ← Nat.mul_mod, ← pow_add]
        congr 2; omega
      rw [hcur, ih (r0 + T_old) d (by omega) (by
        have : r0 + T_old + d * T_old = r0 + (d + 1) * T_old := by ring
        omega)]
      congr 2; ring

private def actionSurvives (isW : Bool) (p np nm : ℕ) : Bool :=
  if !isW then (np + 2) % p != 0
  else np == p - 1 || nm == 0 || np < nm

private theorem good_of_action_false {T n : ℕ} {isW : Bool} {p : ℕ}
    (hv : actionValid T isW p = true) (hn : 15625 ≤ n)
    (hfail : actionSurvives isW p (n % p) (n % (p - 1)) = false) : Good n := by
  cases isW with
  | false =>
    obtain ⟨hp, hle, _⟩ := actionValid_q hv
    simp only [actionSurvives, Bool.not_false, ↓reduceIte, bne_eq_false_iff_eq] at hfail
    have hdiv : (n + 2) % p = 0 := by
      rw [Nat.add_mod, ← hfail]
      have : (n % p + 2 % p) % p = (n % p + 2) % p := by
        rw [Nat.add_mod (n % p) 2, Nat.mod_mod]
      exact this
    exact good_of_q hp (by omega) hdiv
  | true =>
    obtain ⟨hp, hp2, hle, _, _⟩ := actionValid_w hv
    simp only [actionSurvives, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, not_lt] at hfail
    exact good_of_w hp hp2 (by omega) hfail.1.1 (Nat.pos_of_ne_zero hfail.1.2) hfail.2

private def check1 (fixed T : ℕ) (actions : List (Bool × ℕ)) (rem : List ℕ) : Bool :=
  actions.all (fun a => actionValid T a.1 a.2) &&
  rem.all fun r =>
    actions.any fun a =>
      let np := (fixed + powMod 5 (2 + r) a.2) % a.2
      let nm := (fixed + powMod 5 (2 + r) (a.2 - 1)) % (a.2 - 1)
      !actionSurvives a.1 a.2 np nm

private theorem cover1_of_check {fixed T : ℕ} (hT : 0 < T) (hTle : T ≤ 5040)
    (actions : List (Bool × ℕ)) (rem : List ℕ)
    (hc : check1 fixed T actions rem = true)
    {e : ℕ} (he : 2 ≤ e) (hn : 15625 ≤ fixed + 5 ^ e)
    (hmem : (e - 2) % T ∈ rem) : Good (fixed + 5 ^ e) := by
  simp only [check1, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.not_eq_true'] at hc
  obtain ⟨hacts, hrem⟩ := hc
  obtain ⟨a, ha_mem, ha_hit⟩ := hrem _ hmem
  have hv := hacts a ha_mem
  have hrlt : 2 + (e - 2) % T < 16384 := by
    have := Nat.mod_lt (e - 2) hT
    omega
  have hnp : (fixed + 5 ^ e) % a.2 = (fixed + powMod 5 (2 + (e - 2) % T) a.2) % a.2 := by
    have hper : powMod 5 (2 + T) a.2 = powMod 5 2 a.2 := by
      cases ha : a.1
      · rw [ha] at hv; exact (actionValid_q hv).2.2
      · rw [ha] at hv; exact (actionValid_w hv).2.2.2.1
    rw [Nat.add_mod, pow_five_periodic hT hTle hper he, ← powMod_eq hrlt, Nat.mod_add_mod]
  cases ha : a.1 with
  | false =>
    rw [ha] at hv ha_hit
    refine good_of_action_false hv hn ?_
    simpa [actionSurvives, hnp] using ha_hit
  | true =>
    rw [ha] at hv ha_hit
    have hnm : (fixed + 5 ^ e) % (a.2 - 1) =
        (fixed + powMod 5 (2 + (e - 2) % T) (a.2 - 1)) % (a.2 - 1) := by
      rw [Nat.add_mod, pow_five_periodic hT hTle (actionValid_w hv).2.2.2.2 he, ← powMod_eq hrlt,
        Nat.mod_add_mod]
    refine good_of_action_false hv hn ?_
    simpa [actionSurvives, hnp, hnm] using ha_hit

private def allPairs (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun a => (List.range m).map fun b => (a, b)

private theorem mem_allPairs {m a b : ℕ} (ha : a < m) (hb : b < m) : (a, b) ∈ allPairs m := by
  simp [allPairs, ha, hb]

private def filterByAction2 (fixed T_old mult r1 r2 : ℕ) (isW : Bool) (p : ℕ)
    (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if L.isEmpty then []
  else
    let sp := powMod 5 T_old p
    let v1 := mulChain (powMod 5 (2 + r1) p) sp p mult
    let v2 := mulChain (powMod 5 (2 + r2) p) sp p mult
    if !isW then
      L.filter fun t => (fixed + v1.getD t.1 0 + v2.getD t.2 0 + 2) % p != 0
    else
      let pm := p - 1
      let sm := powMod 5 T_old pm
      let w1 := mulChain (powMod 5 (2 + r1) pm) sm pm mult
      let w2 := mulChain (powMod 5 (2 + r2) pm) sm pm mult
      L.filter fun t =>
        let np := (fixed + v1.getD t.1 0 + v2.getD t.2 0) % p
        let nm := (fixed + w1.getD t.1 0 + w2.getD t.2 0) % pm
        actionSurvives true p np nm

private def checkStage2 (fixed T_old mult : ℕ) (sym : Bool)
    (actions : List (Bool × ℕ)) (remOld remNew : List (ℕ × ℕ)) : Bool :=
  actions.all (fun a => actionValid (T_old * mult) a.1 a.2) &&
  remOld.all fun p0 =>
    let surv := actions.foldl (fun acc a => filterByAction2 fixed T_old mult p0.1 p0.2 a.1 a.2 acc)
      (allPairs mult)
    surv.all fun t =>
      let n1 := p0.1 + t.1 * T_old
      let n2 := p0.2 + t.2 * T_old
      let cand := if sym then (min n1 n2, max n1 n2) else (n1, n2)
      remNew.contains cand

private theorem mod_mul_decomp {x T m : ℕ} (hT : 0 < T) (hm : 0 < m) :
    x % (T * m) = x % T + ((x / T) % m) * T ∧ (x / T) % m < m := by
  refine ⟨?_, Nat.mod_lt _ hm⟩
  have h1 := Nat.mod_add_div x (T * m)
  have h2 := Nat.mod_add_div x T
  have h3 := Nat.mod_add_div (x / T) m
  have h4 : x / (T * m) = (x / T) / m := (Nat.div_div_eq_div_mul x T m).symm
  have hlt : x % T + (x / T) % m * T < T * m := by
    have hlt1 : x % T < T := Nat.mod_lt x hT
    have hlt2 : (x / T) % m + 1 ≤ m := Nat.mod_lt (x / T) hm
    calc
      x % T + (x / T) % m * T < T + (x / T) % m * T := by omega
      _ = ((x / T) % m + 1) * T := by ring
      _ ≤ m * T := Nat.mul_le_mul_right T hlt2
      _ = T * m := Nat.mul_comm m T
  have heq : x = (x % T + (x / T) % m * T) + T * m * ((x / T) / m) := by
    calc
      x = x % T + T * (x / T) := by omega
      _ = x % T + T * ((x / T) % m + m * ((x / T) / m)) := by congr 2; exact h3.symm
      _ = (x % T + (x / T) % m * T) + T * m * ((x / T) / m) := by ring
  rw [h4] at h1
  omega

private theorem filterByAction2_sound {fixed T_old mult r1 r2 : ℕ} {isW : Bool} {p e1 e2 : ℕ}
    (hT : 0 < T_old) (hm : 0 < mult) (hTmle : T_old * mult ≤ 5040)
    (he1 : 2 ≤ e1) (he2 : 2 ≤ e2)
    (hn : 15625 ≤ fixed + 5 ^ e1 + 5 ^ e2)
    (hv : actionValid (T_old * mult) isW p = true)
    {t : ℕ × ℕ} (ht1 : t.1 < mult) (ht2 : t.2 < mult)
    (hr1 : (e1 - 2) % (T_old * mult) = r1 + t.1 * T_old)
    (hr2 : (e2 - 2) % (T_old * mult) = r2 + t.2 * T_old)
    {L : List (ℕ × ℕ)} (htL : t ∈ L)
    (hnot : t ∉ filterByAction2 fixed T_old mult r1 r2 isW p L) :
    Good (fixed + 5 ^ e1 + 5 ^ e2) := by
  have hne : L.isEmpty = false := List.isEmpty_eq_false_iff_exists_mem.mpr ⟨t, htL⟩
  have hTm : 0 < T_old * mult := Nat.mul_pos hT hm
  have hTlt : T_old < 16384 := by
    have : T_old * 1 ≤ T_old * mult := Nat.mul_le_mul_left T_old hm
    omega
  have hb1 : 2 + (r1 + t.1 * T_old) < 16384 := by
    have := Nat.mod_lt (e1 - 2) hTm
    omega
  have hb2 : 2 + (r2 + t.2 * T_old) < 16384 := by
    have := Nat.mod_lt (e2 - 2) hTm
    omega
  have hmod_eq (m : ℕ) (hper : powMod 5 (2 + T_old * mult) m = powMod 5 2 m) :
      (fixed + 5 ^ e1 + 5 ^ e2) % m =
        (fixed + (mulChain (powMod 5 (2 + r1) m) (powMod 5 T_old m) m mult).getD t.1 0 +
          (mulChain (powMod 5 (2 + r2) m) (powMod 5 T_old m) m mult).getD t.2 0) % m := by
    rw [mulChain_getD T_old m mult hTlt r1 t.1 ht1 hb1,
      mulChain_getD T_old m mult hTlt r2 t.2 ht2 hb2,
      ← hr1, ← hr2, ← pow_five_periodic hTm hTmle hper he1, ← pow_five_periodic hTm hTmle hper he2]
    rw [Nat.add_mod (fixed + 5 ^ e1), Nat.add_mod fixed (5 ^ e1),
      Nat.add_mod (fixed + 5 ^ e1 % m), Nat.add_mod fixed (5 ^ e1 % m),
      Nat.mod_mod, Nat.mod_mod]
  cases isW with
  | false =>
    have hper := (actionValid_q hv).2.2
    simp only [filterByAction2, hne, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      List.mem_filter, not_and, Bool.not_eq_true, bne_eq_false_iff_eq] at hnot
    have hzero := hnot htL
    refine good_of_action_false hv hn ?_
    simp only [actionSurvives, Bool.not_false, ↓reduceIte, bne_eq_false_iff_eq]
    rw [hmod_eq p hper]
    have : ((fixed + (mulChain (powMod 5 (2 + r1) p) (powMod 5 T_old p) p mult).getD t.1 0 +
        (mulChain (powMod 5 (2 + r2) p) (powMod 5 T_old p) p mult).getD t.2 0) % p + 2) % p =
        (fixed + (mulChain (powMod 5 (2 + r1) p) (powMod 5 T_old p) p mult).getD t.1 0 +
        (mulChain (powMod 5 (2 + r2) p) (powMod 5 T_old p) p mult).getD t.2 0 + 2) % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [this, hzero]
  | true =>
    have hperp := (actionValid_w hv).2.2.2.1
    have hperm := (actionValid_w hv).2.2.2.2
    simp only [filterByAction2, hne, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
      List.mem_filter, not_and, Bool.not_eq_true] at hnot
    refine good_of_action_false hv hn ?_
    rw [hmod_eq p hperp, hmod_eq (p - 1) hperm]
    exact hnot htL

private theorem foldl_filterByAction2_sound {fixed T_old mult r1 r2 e1 e2 : ℕ}
    (hT : 0 < T_old) (hm : 0 < mult) (hTmle : T_old * mult ≤ 5040)
    (he1 : 2 ≤ e1) (he2 : 2 ≤ e2)
    (hn : 15625 ≤ fixed + 5 ^ e1 + 5 ^ e2)
    {t : ℕ × ℕ} (ht1 : t.1 < mult) (ht2 : t.2 < mult)
    (hr1 : (e1 - 2) % (T_old * mult) = r1 + t.1 * T_old)
    (hr2 : (e2 - 2) % (T_old * mult) = r2 + t.2 * T_old)
    (actions : List (Bool × ℕ))
    (hacts : ∀ a ∈ actions, actionValid (T_old * mult) a.1 a.2 = true)
    (L : List (ℕ × ℕ)) (htL : t ∈ L) :
    Good (fixed + 5 ^ e1 + 5 ^ e2) ∨
      t ∈ actions.foldl (fun acc a => filterByAction2 fixed T_old mult r1 r2 a.1 a.2 acc) L := by
  induction actions generalizing L with
  | nil => exact Or.inr htL
  | cons a rest ih =>
    simp only [List.foldl_cons]
    by_cases hmem : t ∈ filterByAction2 fixed T_old mult r1 r2 a.1 a.2 L
    · exact ih (fun b hb => hacts b (List.mem_cons_of_mem a hb)) _ hmem
    · exact Or.inl (filterByAction2_sound hT hm hTmle he1 he2 hn
        (hacts a (List.mem_cons_self ..)) ht1 ht2 hr1 hr2 htL hmem)

private theorem stage2_step {fixed T_old mult : ℕ} {sym : Bool}
    (hT : 0 < T_old) (hm : 0 < mult) (hTmle : T_old * mult ≤ 5040)
    (actions : List (Bool × ℕ)) (remOld remNew : List (ℕ × ℕ))
    (hc : checkStage2 fixed T_old mult sym actions remOld remNew = true)
    {e1 e2 : ℕ} (he1 : 2 ≤ e1) (he2 : 2 ≤ e2)
    (hn : 15625 ≤ fixed + 5 ^ e1 + 5 ^ e2)
    (hmem : (if sym then (min ((e1 - 2) % T_old) ((e2 - 2) % T_old),
                          max ((e1 - 2) % T_old) ((e2 - 2) % T_old))
             else ((e1 - 2) % T_old, (e2 - 2) % T_old)) ∈ remOld) :
    Good (fixed + 5 ^ e1 + 5 ^ e2) ∨
      (if sym then (min ((e1 - 2) % (T_old * mult)) ((e2 - 2) % (T_old * mult)),
                    max ((e1 - 2) % (T_old * mult)) ((e2 - 2) % (T_old * mult)))
       else ((e1 - 2) % (T_old * mult), (e2 - 2) % (T_old * mult))) ∈ remNew := by
  have core : ∀ u1 u2 : ℕ, 2 ≤ u1 → 2 ≤ u2 → 15625 ≤ fixed + 5 ^ u1 + 5 ^ u2 →
      ((u1 - 2) % T_old, (u2 - 2) % T_old) ∈ remOld →
      Good (fixed + 5 ^ u1 + 5 ^ u2) ∨
      (if sym then (min ((u1 - 2) % (T_old * mult)) ((u2 - 2) % (T_old * mult)),
                    max ((u1 - 2) % (T_old * mult)) ((u2 - 2) % (T_old * mult)))
       else ((u1 - 2) % (T_old * mult), (u2 - 2) % (T_old * mult))) ∈ remNew := by
    intro u1 u2 hu1 hu2 hun humem
    simp only [checkStage2, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
    obtain ⟨hacts, hrem⟩ := hc
    obtain ⟨hd1, hlt1⟩ := mod_mul_decomp (x := u1 - 2) hT hm
    obtain ⟨hd2, hlt2⟩ := mod_mul_decomp (x := u2 - 2) hT hm
    let t : ℕ × ℕ := (((u1 - 2) / T_old) % mult, ((u2 - 2) / T_old) % mult)
    rcases foldl_filterByAction2_sound hT hm hTmle hu1 hu2 hun hlt1 hlt2 hd1 hd2 actions hacts
        (allPairs mult) (mem_allPairs hlt1 hlt2) with hgood | hsurv
    · exact Or.inl hgood
    · right
      have hres := hrem _ humem _ hsurv
      simpa [t, ← hd1, ← hd2] using hres
  cases sym with
  | false => exact core e1 e2 he1 he2 hn hmem
  | true =>
    simp only [↓reduceIte] at hmem ⊢
    by_cases hle : (e1 - 2) % T_old ≤ (e2 - 2) % T_old
    · rw [min_eq_left hle, max_eq_right hle] at hmem
      exact core e1 e2 he1 he2 hn hmem
    · have hle' : (e2 - 2) % T_old ≤ (e1 - 2) % T_old := by omega
      rw [min_eq_right hle', max_eq_left hle'] at hmem
      have hsum : fixed + 5 ^ e2 + 5 ^ e1 = fixed + 5 ^ e1 + 5 ^ e2 := by omega
      rcases core e2 e1 he2 he1 (hsum.symm ▸ hn) hmem with hgood | hnew
      · exact Or.inl (hsum ▸ hgood)
      · right; simpa only [↓reduceIte, min_comm, max_comm] using hnew

private def allTriples (m : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range m).flatMap fun a =>
    (List.range m).flatMap fun b =>
      (List.range m).map fun c => (a, b, c)

private theorem mem_allTriples {m a b c : ℕ} (ha : a < m) (hb : b < m) (hc : c < m) :
    (a, b, c) ∈ allTriples m := by
  simp [allTriples, ha, hb, hc]

private def filterByAction3 (T_old mult r1 r2 r3 : ℕ) (isW : Bool) (p : ℕ)
    (L : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  if L.isEmpty then []
  else
    let sp := powMod 5 T_old p
    let v1 := mulChain (powMod 5 (2 + r1) p) sp p mult
    let v2 := mulChain (powMod 5 (2 + r2) p) sp p mult
    let v3 := mulChain (powMod 5 (2 + r3) p) sp p mult
    if !isW then
      L.filter fun t => (v1.getD t.1 0 + v2.getD t.2.1 0 + v3.getD t.2.2 0 + 2) % p != 0
    else
      let pm := p - 1
      let sm := powMod 5 T_old pm
      let w1 := mulChain (powMod 5 (2 + r1) pm) sm pm mult
      let w2 := mulChain (powMod 5 (2 + r2) pm) sm pm mult
      let w3 := mulChain (powMod 5 (2 + r3) pm) sm pm mult
      L.filter fun t =>
        let np := (v1.getD t.1 0 + v2.getD t.2.1 0 + v3.getD t.2.2 0) % p
        let nm := (w1.getD t.1 0 + w2.getD t.2.1 0 + w3.getD t.2.2 0) % pm
        actionSurvives true p np nm

private def checkStage3 (T_old mult : ℕ)
    (actions : List (Bool × ℕ)) (remOld remNew : List (ℕ × ℕ × ℕ)) : Bool :=
  actions.all (fun a => actionValid (T_old * mult) a.1 a.2) &&
  remOld.all fun p0 =>
    let surv := actions.foldl (fun acc a =>
      filterByAction3 T_old mult p0.1 p0.2.1 p0.2.2 a.1 a.2 acc) (allTriples mult)
    surv.all fun t =>
      let n1 := p0.1 + t.1 * T_old
      let n2 := p0.2.1 + t.2.1 * T_old
      let n3 := p0.2.2 + t.2.2 * T_old
      remNew.contains (n1, min n2 n3, max n2 n3)

private theorem filterByAction3_sound {T_old mult r1 r2 r3 : ℕ} {isW : Bool} {p e1 e2 e3 : ℕ}
    (hT : 0 < T_old) (hm : 0 < mult) (hTmle : T_old * mult ≤ 5040)
    (he1 : 2 ≤ e1) (he2 : 2 ≤ e2) (he3 : 2 ≤ e3)
    (hn : 15625 ≤ 5 ^ e1 + 5 ^ e2 + 5 ^ e3)
    (hv : actionValid (T_old * mult) isW p = true)
    {t : ℕ × ℕ × ℕ} (ht1 : t.1 < mult) (ht2 : t.2.1 < mult) (ht3 : t.2.2 < mult)
    (hr1 : (e1 - 2) % (T_old * mult) = r1 + t.1 * T_old)
    (hr2 : (e2 - 2) % (T_old * mult) = r2 + t.2.1 * T_old)
    (hr3 : (e3 - 2) % (T_old * mult) = r3 + t.2.2 * T_old)
    {L : List (ℕ × ℕ × ℕ)} (htL : t ∈ L)
    (hnot : t ∉ filterByAction3 T_old mult r1 r2 r3 isW p L) :
    Good (5 ^ e1 + 5 ^ e2 + 5 ^ e3) := by
  have hne : L.isEmpty = false := List.isEmpty_eq_false_iff_exists_mem.mpr ⟨t, htL⟩
  have hTm : 0 < T_old * mult := Nat.mul_pos hT hm
  have hTlt : T_old < 16384 := by
    have : T_old * 1 ≤ T_old * mult := Nat.mul_le_mul_left T_old hm
    omega
  have hb1 : 2 + (r1 + t.1 * T_old) < 16384 := by
    have := Nat.mod_lt (e1 - 2) hTm
    omega
  have hb2 : 2 + (r2 + t.2.1 * T_old) < 16384 := by
    have := Nat.mod_lt (e2 - 2) hTm
    omega
  have hb3 : 2 + (r3 + t.2.2 * T_old) < 16384 := by
    have := Nat.mod_lt (e3 - 2) hTm
    omega
  have hmod_eq (m : ℕ) (hper : powMod 5 (2 + T_old * mult) m = powMod 5 2 m) :
      (5 ^ e1 + 5 ^ e2 + 5 ^ e3) % m =
        ((mulChain (powMod 5 (2 + r1) m) (powMod 5 T_old m) m mult).getD t.1 0 +
         (mulChain (powMod 5 (2 + r2) m) (powMod 5 T_old m) m mult).getD t.2.1 0 +
         (mulChain (powMod 5 (2 + r3) m) (powMod 5 T_old m) m mult).getD t.2.2 0) % m := by
    rw [mulChain_getD T_old m mult hTlt r1 t.1 ht1 hb1,
      mulChain_getD T_old m mult hTlt r2 t.2.1 ht2 hb2,
      mulChain_getD T_old m mult hTlt r3 t.2.2 ht3 hb3,
      ← hr1, ← hr2, ← hr3,
      ← pow_five_periodic hTm hTmle hper he1, ← pow_five_periodic hTm hTmle hper he2,
      ← pow_five_periodic hTm hTmle hper he3]
    rw [Nat.add_mod (5 ^ e1 + 5 ^ e2), Nat.add_mod (5 ^ e1) (5 ^ e2),
      Nat.add_mod (5 ^ e1 % m + 5 ^ e2 % m), Nat.add_mod (5 ^ e1 % m) (5 ^ e2 % m),
      Nat.mod_mod, Nat.mod_mod, Nat.mod_mod]
  cases isW with
  | false =>
    have hper := (actionValid_q hv).2.2
    simp only [filterByAction3, hne, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      List.mem_filter, not_and, Bool.not_eq_true, bne_eq_false_iff_eq] at hnot
    have hzero := hnot htL
    refine good_of_action_false hv hn ?_
    simp only [actionSurvives, Bool.not_false, ↓reduceIte, bne_eq_false_iff_eq]
    rw [hmod_eq p hper]
    have : (((mulChain (powMod 5 (2 + r1) p) (powMod 5 T_old p) p mult).getD t.1 0 +
        (mulChain (powMod 5 (2 + r2) p) (powMod 5 T_old p) p mult).getD t.2.1 0 +
        (mulChain (powMod 5 (2 + r3) p) (powMod 5 T_old p) p mult).getD t.2.2 0) % p + 2) % p =
        ((mulChain (powMod 5 (2 + r1) p) (powMod 5 T_old p) p mult).getD t.1 0 +
        (mulChain (powMod 5 (2 + r2) p) (powMod 5 T_old p) p mult).getD t.2.1 0 +
        (mulChain (powMod 5 (2 + r3) p) (powMod 5 T_old p) p mult).getD t.2.2 0 + 2) % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [this, hzero]
  | true =>
    have hperp := (actionValid_w hv).2.2.2.1
    have hperm := (actionValid_w hv).2.2.2.2
    simp only [filterByAction3, hne, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
      List.mem_filter, not_and, Bool.not_eq_true] at hnot
    refine good_of_action_false hv hn ?_
    rw [hmod_eq p hperp, hmod_eq (p - 1) hperm]
    exact hnot htL

private theorem foldl_filterByAction3_sound {T_old mult r1 r2 r3 e1 e2 e3 : ℕ}
    (hT : 0 < T_old) (hm : 0 < mult) (hTmle : T_old * mult ≤ 5040)
    (he1 : 2 ≤ e1) (he2 : 2 ≤ e2) (he3 : 2 ≤ e3)
    (hn : 15625 ≤ 5 ^ e1 + 5 ^ e2 + 5 ^ e3)
    {t : ℕ × ℕ × ℕ} (ht1 : t.1 < mult) (ht2 : t.2.1 < mult) (ht3 : t.2.2 < mult)
    (hr1 : (e1 - 2) % (T_old * mult) = r1 + t.1 * T_old)
    (hr2 : (e2 - 2) % (T_old * mult) = r2 + t.2.1 * T_old)
    (hr3 : (e3 - 2) % (T_old * mult) = r3 + t.2.2 * T_old)
    (actions : List (Bool × ℕ))
    (hacts : ∀ a ∈ actions, actionValid (T_old * mult) a.1 a.2 = true)
    (L : List (ℕ × ℕ × ℕ)) (htL : t ∈ L) :
    Good (5 ^ e1 + 5 ^ e2 + 5 ^ e3) ∨
      t ∈ actions.foldl (fun acc a =>
        filterByAction3 T_old mult r1 r2 r3 a.1 a.2 acc) L := by
  induction actions generalizing L with
  | nil => exact Or.inr htL
  | cons a rest ih =>
    simp only [List.foldl_cons]
    by_cases hmem : t ∈ filterByAction3 T_old mult r1 r2 r3 a.1 a.2 L
    · exact ih (fun b hb => hacts b (List.mem_cons_of_mem a hb)) _ hmem
    · exact Or.inl (filterByAction3_sound hT hm hTmle he1 he2 he3 hn
        (hacts a (List.mem_cons_self ..)) ht1 ht2 ht3 hr1 hr2 hr3 htL hmem)

private theorem stage3_step {T_old mult : ℕ}
    (hT : 0 < T_old) (hm : 0 < mult) (hTmle : T_old * mult ≤ 5040)
    (actions : List (Bool × ℕ)) (remOld remNew : List (ℕ × ℕ × ℕ))
    (hc : checkStage3 T_old mult actions remOld remNew = true)
    {e1 e2 e3 : ℕ} (he1 : 2 ≤ e1) (he2 : 2 ≤ e2) (he3 : 2 ≤ e3)
    (hn : 15625 ≤ 5 ^ e1 + 5 ^ e2 + 5 ^ e3)
    (hmem : ((e1 - 2) % T_old,
             min ((e2 - 2) % T_old) ((e3 - 2) % T_old),
             max ((e2 - 2) % T_old) ((e3 - 2) % T_old)) ∈ remOld) :
    Good (5 ^ e1 + 5 ^ e2 + 5 ^ e3) ∨
      ((e1 - 2) % (T_old * mult),
       min ((e2 - 2) % (T_old * mult)) ((e3 - 2) % (T_old * mult)),
       max ((e2 - 2) % (T_old * mult)) ((e3 - 2) % (T_old * mult))) ∈ remNew := by
  have core : ∀ u2 u3 : ℕ, 2 ≤ u2 → 2 ≤ u3 → 15625 ≤ 5 ^ e1 + 5 ^ u2 + 5 ^ u3 →
      ((e1 - 2) % T_old, (u2 - 2) % T_old, (u3 - 2) % T_old) ∈ remOld →
      Good (5 ^ e1 + 5 ^ u2 + 5 ^ u3) ∨
      ((e1 - 2) % (T_old * mult),
       min ((u2 - 2) % (T_old * mult)) ((u3 - 2) % (T_old * mult)),
       max ((u2 - 2) % (T_old * mult)) ((u3 - 2) % (T_old * mult))) ∈ remNew := by
    intro u2 u3 hu2 hu3 hun humem
    simp only [checkStage3, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
    obtain ⟨hacts, hrem⟩ := hc
    obtain ⟨hd1, hlt1⟩ := mod_mul_decomp (x := e1 - 2) hT hm
    obtain ⟨hd2, hlt2⟩ := mod_mul_decomp (x := u2 - 2) hT hm
    obtain ⟨hd3, hlt3⟩ := mod_mul_decomp (x := u3 - 2) hT hm
    let t : ℕ × ℕ × ℕ :=
      (((e1 - 2) / T_old) % mult, ((u2 - 2) / T_old) % mult, ((u3 - 2) / T_old) % mult)
    rcases foldl_filterByAction3_sound hT hm hTmle he1 hu2 hu3 hun hlt1 hlt2 hlt3 hd1 hd2 hd3 actions hacts
        (allTriples mult) (mem_allTriples hlt1 hlt2 hlt3) with hgood | hsurv
    · exact Or.inl hgood
    · right
      have hres := hrem _ humem _ hsurv
      simpa [t, ← hd1, ← hd2, ← hd3] using hres
  by_cases hle : (e2 - 2) % T_old ≤ (e3 - 2) % T_old
  · rw [min_eq_left hle, max_eq_right hle] at hmem
    exact core e2 e3 he2 he3 hn hmem
  · have hle' : (e3 - 2) % T_old ≤ (e2 - 2) % T_old := by omega
    rw [min_eq_right hle', max_eq_left hle'] at hmem
    have hsum : 5 ^ e1 + 5 ^ e3 + 5 ^ e2 = 5 ^ e1 + 5 ^ e2 + 5 ^ e3 := by omega
    rcases core e3 e2 he3 he2 (hsum.symm ▸ hn) hmem with hgood | hnew
    · exact Or.inl (hsum ▸ hgood)
    · right; simpa only [min_comm, max_comm] using hnew

private def c6_acts : List (Bool × ℕ) := [(false, 13), (true, 601), (true, 31)]
private theorem c6_ok : check1 6 12 c6_acts [1, 3, 5, 7, 9, 11] = true := by decide +kernel

private def c10_acts : List (Bool × ℕ) := [(true, 31), (true, 601)]
private theorem c10_ok : check1 10 12 c10_acts [0, 2, 4, 6, 8, 10] = true := by decide +kernel

private def c1_acts1 : List (Bool × ℕ) := [(true, 31), (true, 601), (false, 7), (false, 13)]
private def c1_rem1 : List (ℕ × ℕ) := [(1, 7), (3, 5)]
private def c1_acts2 : List (Bool × ℕ) := [(true, 11), (true, 61), (true, 181)]
private theorem c1_ok1 : checkStage2 1 2 6 true c1_acts1 [(1, 1)] c1_rem1 = true := by decide +kernel
private theorem c1_ok2 : checkStage2 1 12 5 true c1_acts2 c1_rem1 [] = true := by decide +kernel

private def c5_acts1 : List (Bool × ℕ) := [(true, 31), (true, 601), (false, 13)]
private def c5_rem1 : List (ℕ × ℕ) := [(0, 5), (0, 11), (4, 3), (6, 1), (8, 3)]
private def c5_acts2 : List (Bool × ℕ) := [(true, 181), (true, 71), (true, 521), (true, 61), (true, 11)]
private def c5_rem2 : List (ℕ × ℕ) := [(4, 39), (8, 39), (44, 3), (44, 39), (54, 13)]
private def c5_acts3 : List (Bool × ℕ) := [(true, 241)]
private theorem c5_ok1 : checkStage2 5 2 6 false c5_acts1 [(0, 1)] c5_rem1 = true := by decide +kernel
private theorem c5_ok2 : checkStage2 5 12 5 false c5_acts2 c5_rem1 c5_rem2 = true := by decide +kernel
private theorem c5_ok3 : checkStage2 5 60 2 false c5_acts3 c5_rem2 [] = true := by decide +kernel

private def c3_acts1 : List (Bool × ℕ) := [(true, 31)]
private def c3_rem1 : List (ℕ × ℕ × ℕ) := [(0, 1, 5), (0, 5, 5), (2, 1, 3), (2, 3, 5), (4, 1, 1), (4, 3, 5)]
private def c3_acts2 : List (Bool × ℕ) := [(true, 71), (true, 181), (true, 11), (true, 61)]
private def c3_rem2 : List (ℕ × ℕ × ℕ) := [(0, 13, 17), (2, 3, 5), (2, 17, 21), (2, 21, 23), (4, 3, 17), (4, 5, 15), (4, 5, 21), (4, 9, 29), (6, 5, 19), (6, 17, 17), (6, 25, 29), (8, 3, 13), (8, 3, 23), (8, 9, 29), (8, 15, 17), (8, 17, 21), (10, 1, 25), (10, 5, 21), (10, 9, 11), (14, 3, 29), (14, 9, 29), (14, 11, 15), (16, 1, 1), (16, 25, 25), (18, 13, 23), (20, 3, 17), (20, 5, 21), (20, 9, 29), (20, 13, 27), (20, 19, 21), (22, 1, 7), (22, 3, 11), (22, 9, 23), (24, 11, 25), (24, 13, 29), (26, 5, 9), (26, 9, 25), (26, 11, 21), (26, 15, 29), (28, 3, 23), (28, 13, 13), (28, 21, 29)]
private def c3_acts3 : List (Bool × ℕ) := [(true, 4201), (true, 29), (true, 631), (true, 7603), (true, 7621), (true, 43), (true, 211), (true, 127), (true, 1741), (true, 421)]
private def c3_rem3 : List (ℕ × ℕ × ℕ) := [(2, 125, 183), (4, 89, 159), (8, 39, 119), (8, 111, 137), (8, 123, 203), (8, 165, 167), (8, 173, 183), (16, 61, 121), (20, 3, 107), (26, 39, 185), (28, 43, 193), (28, 103, 103), (28, 103, 133), (38, 3, 173), (38, 89, 129), (40, 21, 35), (50, 35, 111), (50, 77, 123), (56, 41, 201), (56, 125, 159), (58, 43, 73), (58, 43, 103), (68, 143, 153), (70, 61, 115), (80, 5, 171), (82, 63, 161), (88, 43, 103), (98, 159, 209), (104, 39, 89), (110, 17, 123), (110, 111, 185), (112, 157, 181), (116, 9, 185), (118, 73, 103), (128, 99, 209), (134, 39, 209), (134, 69, 179), (134, 89, 99), (134, 119, 153), (140, 33, 167), (146, 81, 131), (148, 73, 163), (158, 93, 143), (172, 61, 127), (176, 35, 69), (176, 39, 125), (176, 69, 95), (176, 111, 161), (176, 125, 189), (178, 43, 193), (178, 89, 201), (182, 33, 125), (184, 149, 189), (194, 39, 59), (194, 59, 69), (196, 1, 61), (200, 17, 93), (208, 13, 73), (208, 33, 173), (208, 103, 103)]
private def c3_acts4 : List (Bool × ℕ) := [(true, 2521), (true, 601), (true, 281), (true, 521), (false, 13), (true, 41)]
private def c3_rem4 : List (ℕ × ℕ × ℕ) := [(4, 89, 159), (4, 159, 299), (8, 183, 383), (40, 231, 245), (58, 253, 283), (68, 143, 363), (68, 353, 363), (82, 63, 161), (88, 43, 313), (88, 103, 253), (88, 253, 313), (104, 39, 299), (148, 283, 373), (172, 61, 127), (172, 271, 337), (184, 149, 399), (208, 103, 313), (212, 125, 183), (238, 313, 313), (248, 299, 339), (250, 231, 245), (280, 271, 325), (290, 5, 171), (320, 111, 185), (322, 157, 391), (328, 73, 313), (356, 291, 341), (358, 283, 373), (368, 143, 303), (368, 303, 353), (388, 43, 193), (388, 89, 411), (388, 253, 403), (404, 59, 279), (404, 269, 279), (406, 61, 211), (418, 13, 283), (418, 103, 313)]
private def c3_acts5 : List (Bool × ℕ) := [(true, 313), (true, 241), (true, 6553)]
private def c3_rem5 : List (ℕ × ℕ × ℕ) := [(4, 89, 579), (88, 253, 733), (104, 299, 459), (172, 337, 691), (184, 569, 819), (280, 691, 745), (320, 185, 531), (328, 493, 733), (358, 283, 793), (368, 353, 723), (404, 279, 689), (404, 689, 699), (424, 89, 579), (424, 299, 579), (460, 231, 665), (478, 283, 673), (488, 353, 363), (568, 283, 793), (604, 399, 569), (658, 313, 733), (700, 271, 745), (740, 111, 185), (776, 291, 761), (808, 403, 673), (824, 59, 699), (824, 689, 699)]
private def c3_acts6 : List (Bool × ℕ) := [(true, 73), (true, 1009), (true, 5167), (true, 883), (true, 1171), (true, 11971)]
private def c3_rem6 : List (ℕ × ℕ × ℕ) := [(88, 1093, 2413), (1012, 1531, 2017), (1648, 403, 673), (2248, 1963, 2473)]
private def c3_acts7 : List (Bool × ℕ) := [(true, 8641), (true, 113), (true, 12433), (true, 3361)]

private theorem c3_ok1 : checkStage3 2 3 c3_acts1 [(0, 1, 1)] c3_rem1 = true := by decide +kernel
private theorem c3_ok2 : checkStage3 6 5 c3_acts2 c3_rem1 c3_rem2 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem c3_ok3 : checkStage3 30 7 c3_acts3 c3_rem2 c3_rem3 = true := by decide +kernel
private theorem c3_ok4 : checkStage3 210 2 c3_acts4 c3_rem3 c3_rem4 = true := by decide +kernel
private theorem c3_ok5 : checkStage3 420 2 c3_acts5 c3_rem4 c3_rem5 = true := by decide +kernel
private theorem c3_ok6 : checkStage3 840 3 c3_acts6 c3_rem5 c3_rem6 = true := by decide +kernel
private theorem c3_ok7 : checkStage3 2520 2 c3_acts7 c3_rem6 [] = true := by decide +kernel

private theorem pow_five_mod_three (e : ℕ) : 5 ^ e % 3 = if e % 2 = 0 then 1 else 2 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

private def digitsSumFuel (p n : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 => if n = 0 then 0 else n % p + digitsSumFuel p (n / p) fuel

private theorem digitsSumFuel_eq (p : ℕ) (hp : 1 < p) :
    ∀ (fuel n : ℕ), n < p ^ fuel → digitsSumFuel p n fuel = (p.digits n).sum
  | 0, n, hn => by
    have h0 : n = 0 := by simpa using hn
    subst h0; simp [digitsSumFuel]
  | fuel + 1, n, hn => by
    unfold digitsSumFuel
    split_ifs with h0
    · subst h0; simp
    · rw [Nat.digits_eq_cons_digits_div hp h0, List.sum_cons]
      have hlt : n / p < p ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]
        simpa [pow_succ] using hn
      rw [digitsSumFuel_eq p hp fuel (n / p) hlt]

private def smallWitness (n : ℕ) : ℕ :=
  if n = 155 then 23 else if n = 755 then 11 else 7

private def checkSmallTriple (i j k : ℕ) : Bool :=
  let n := 5 ^ i + 5 ^ j + 5 ^ k
  !(decide (59 < n) && (n % 3 == 2) && isPrimeNat (n + 2)) ||
    let p := smallWitness n
    isPrimeNat p && ((n + 1) % p != 0) && decide (p ≤ digitsSumFuel p n 6)

private theorem small_table_ok :
    (allTriples 6).all (fun t => checkSmallTriple t.1 t.2.1 t.2.2) = true := by
  decide +kernel

private theorem small_cases (i j k : ℕ) (hi : i ≤ 5) (hj : j ≤ 5) (hk : k ≤ 5)
    (h59 : 59 < 5 ^ i + 5 ^ j + 5 ^ k) (hmod3 : (5 ^ i + 5 ^ j + 5 ^ k) % 3 = 2) :
    Good (5 ^ i + 5 ^ j + 5 ^ k) := by
  intro hp
  have hmem : (i, j, k) ∈ allTriples 6 := mem_allTriples (by omega) (by omega) (by omega)
  have hchk := List.all_eq_true.mp small_table_ok (i, j, k) hmem
  simp only [checkSmallTriple, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    Bool.and_eq_true, decide_eq_false_iff_not, decide_eq_true_eq, beq_eq_false_iff_ne,
    bne_iff_ne] at hchk
  rcases hchk with (h | h) | ⟨⟨hp1, hp2⟩, hp3⟩
  · rcases h with h1 | h2
    · exact absurd h59 h1
    · exact absurd hmod3 h2
  · exact absurd (isPrimeNat_complete hp) (by simp [h])
  · let n := 5 ^ i + 5 ^ j + 5 ^ k
    let p := smallWitness n
    have hp_prime : p.Prime := isPrimeNat_sound hp1
    have hp7 : 7 ≤ p := by
      dsimp only [p, smallWitness]
      split_ifs <;> decide
    have hnle : n < 7 ^ 6 := by
      have h1 : 5 ^ i ≤ 5 ^ 5 := Nat.pow_le_pow_right (by decide) hi
      have h2 : 5 ^ j ≤ 5 ^ 5 := Nat.pow_le_pow_right (by decide) hj
      have h3 : 5 ^ k ≤ 5 ^ 5 := Nat.pow_le_pow_right (by decide) hk
      have h55 : 5 ^ 5 = 3125 := by decide
      have h76 : 7 ^ 6 = 117649 := by decide
      dsimp only [n]; omega
    have hnp6 : n < p ^ 6 := lt_of_lt_of_le hnle (Nat.pow_le_pow_left hp7 6)
    refine ⟨p, hp_prime, fun hdvd => hp2 (Nat.mod_eq_zero_of_dvd hdvd), ?_⟩
    rw [← digitsSumFuel_eq p hp_prime.one_lt 6 n hnp6]
    exact hp3

private theorem large_cases (i j k : ℕ) (hi2 : i % 2 = 0) (hj2 : j % 2 = 1) (hk2 : k % 2 = 1)
    (h59 : 59 < 5 ^ i + 5 ^ j + 5 ^ k) (hlarge : 15625 ≤ 5 ^ i + 5 ^ j + 5 ^ k) :
    Good (5 ^ i + 5 ^ j + 5 ^ k) := by
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj1 : j = 1
    · subst hj1
      by_cases hk1 : k = 1
      · subst hk1; norm_num at h59
      · have hk2' : 2 ≤ k := by omega
        have hsum : 5 ^ 0 + 5 ^ 1 + 5 ^ k = 6 + 5 ^ k := by omega
        rw [hsum] at hlarge ⊢
        apply cover1_of_check (by decide : 0 < 12) (by decide) c6_acts [1, 3, 5, 7, 9, 11] c6_ok hk2' hlarge
        have : (k - 2) % 12 % 2 = 1 := by omega
        have : (k - 2) % 12 < 12 := Nat.mod_lt _ (by decide)
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
    · by_cases hk1 : k = 1
      · subst hk1
        have hj2' : 2 ≤ j := by omega
        have hsum : 5 ^ 0 + 5 ^ j + 5 ^ 1 = 6 + 5 ^ j := by omega
        rw [hsum] at hlarge ⊢
        apply cover1_of_check (by decide : 0 < 12) (by decide) c6_acts [1, 3, 5, 7, 9, 11] c6_ok hj2' hlarge
        have : (j - 2) % 12 % 2 = 1 := by omega
        have : (j - 2) % 12 < 12 := Nat.mod_lt _ (by decide)
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      · have hj2' : 2 ≤ j := by omega
        have hk2' : 2 ≤ k := by omega
        have hsum : 5 ^ 0 + 5 ^ j + 5 ^ k = 1 + 5 ^ j + 5 ^ k := by omega
        rw [hsum] at hlarge ⊢
        have h0 : (if true then (min ((j - 2) % 2) ((k - 2) % 2), max ((j - 2) % 2) ((k - 2) % 2))
                   else ((j - 2) % 2, (k - 2) % 2)) ∈ ([(1, 1)] : List (ℕ × ℕ)) := by
          have : (j - 2) % 2 = 1 := by omega
          have : (k - 2) % 2 = 1 := by omega
          simp [*]
        rcases stage2_step (by decide) (by decide) (by decide) c1_acts1 [(1, 1)] c1_rem1 c1_ok1 hj2' hk2'
            hlarge h0 with hg | h1
        · exact hg
        · rcases stage2_step (by decide) (by decide) (by decide) c1_acts2 c1_rem1 [] c1_ok2 hj2' hk2'
              hlarge h1 with hg | h2
          · exact hg
          · exact False.elim (List.not_mem_nil h2)
  · have hi2' : 2 ≤ i := by omega
    by_cases hj1 : j = 1
    · subst hj1
      by_cases hk1 : k = 1
      · subst hk1
        have hsum : 5 ^ i + 5 ^ 1 + 5 ^ 1 = 10 + 5 ^ i := by omega
        rw [hsum] at hlarge ⊢
        apply cover1_of_check (by decide : 0 < 12) (by decide) c10_acts [0, 2, 4, 6, 8, 10] c10_ok hi2' hlarge
        have : (i - 2) % 12 % 2 = 0 := by omega
        have : (i - 2) % 12 < 12 := Nat.mod_lt _ (by decide)
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      · have hk2' : 2 ≤ k := by omega
        have hsum : 5 ^ i + 5 ^ 1 + 5 ^ k = 5 + 5 ^ i + 5 ^ k := by omega
        rw [hsum] at hlarge ⊢
        have h0 : (if false then (min ((i - 2) % 2) ((k - 2) % 2), max ((i - 2) % 2) ((k - 2) % 2))
                   else ((i - 2) % 2, (k - 2) % 2)) ∈ ([(0, 1)] : List (ℕ × ℕ)) := by
          have : (i - 2) % 2 = 0 := by omega
          have : (k - 2) % 2 = 1 := by omega
          simp [*]
        rcases stage2_step (by decide) (by decide) (by decide) c5_acts1 [(0, 1)] c5_rem1 c5_ok1 hi2' hk2'
            hlarge h0 with hg | h1
        · exact hg
        · rcases stage2_step (by decide) (by decide) (by decide) c5_acts2 c5_rem1 c5_rem2 c5_ok2 hi2' hk2'
              hlarge h1 with hg | h2
          · exact hg
          · rcases stage2_step (by decide) (by decide) (by decide) c5_acts3 c5_rem2 [] c5_ok3 hi2' hk2'
                hlarge h2 with hg | h3
            · exact hg
            · exact False.elim (List.not_mem_nil h3)
    · by_cases hk1 : k = 1
      · subst hk1
        have hj2' : 2 ≤ j := by omega
        have hsum : 5 ^ i + 5 ^ j + 5 ^ 1 = 5 + 5 ^ i + 5 ^ j := by omega
        rw [hsum] at hlarge ⊢
        have h0 : (if false then (min ((i - 2) % 2) ((j - 2) % 2), max ((i - 2) % 2) ((j - 2) % 2))
                   else ((i - 2) % 2, (j - 2) % 2)) ∈ ([(0, 1)] : List (ℕ × ℕ)) := by
          have : (i - 2) % 2 = 0 := by omega
          have : (j - 2) % 2 = 1 := by omega
          simp [*]
        rcases stage2_step (by decide) (by decide) (by decide) c5_acts1 [(0, 1)] c5_rem1 c5_ok1 hi2' hj2'
            hlarge h0 with hg | h1
        · exact hg
        · rcases stage2_step (by decide) (by decide) (by decide) c5_acts2 c5_rem1 c5_rem2 c5_ok2 hi2' hj2'
              hlarge h1 with hg | h2
          · exact hg
          · rcases stage2_step (by decide) (by decide) (by decide) c5_acts3 c5_rem2 [] c5_ok3 hi2' hj2'
                hlarge h2 with hg | h3
            · exact hg
            · exact False.elim (List.not_mem_nil h3)
      · have hj2' : 2 ≤ j := by omega
        have hk2' : 2 ≤ k := by omega
        have h0 : ((i - 2) % 2, min ((j - 2) % 2) ((k - 2) % 2), max ((j - 2) % 2) ((k - 2) % 2)) ∈
            ([(0, 1, 1)] : List (ℕ × ℕ × ℕ)) := by
          have : (i - 2) % 2 = 0 := by omega
          have : (j - 2) % 2 = 1 := by omega
          have : (k - 2) % 2 = 1 := by omega
          simp [*]
        rcases stage3_step (by decide) (by decide) (by decide) c3_acts1 [(0, 1, 1)] c3_rem1 c3_ok1 hi2' hj2'
            hk2' hlarge h0 with hg | h1
        · exact hg
        · rcases stage3_step (by decide) (by decide) (by decide) c3_acts2 c3_rem1 c3_rem2 c3_ok2 hi2' hj2'
              hk2' hlarge h1 with hg | h2
          · exact hg
          · rcases stage3_step (by decide) (by decide) (by decide) c3_acts3 c3_rem2 c3_rem3 c3_ok3 hi2' hj2'
                hk2' hlarge h2 with hg | h3
            · exact hg
            · rcases stage3_step (by decide) (by decide) (by decide) c3_acts4 c3_rem3 c3_rem4 c3_ok4 hi2' hj2'
                  hk2' hlarge h3 with hg | h4
              · exact hg
              · rcases stage3_step (by decide) (by decide) (by decide) c3_acts5 c3_rem4 c3_rem5 c3_ok5 hi2' hj2'
                    hk2' hlarge h4 with hg | h5
                · exact hg
                · rcases stage3_step (by decide) (by decide) (by decide) c3_acts6 c3_rem5 c3_rem6 c3_ok6 hi2'
                      hj2' hk2' hlarge h5 with hg | h6
                  · exact hg
                  · rcases stage3_step (by decide) (by decide) (by decide) c3_acts7 c3_rem6 [] c3_ok7 hi2' hj2'
                        hk2' hlarge h6 with hg | h7
                    · exact hg
                    · exact False.elim (List.not_mem_nil h7)

private theorem main_ordered (i j k : ℕ) (hi2 : i % 2 = 0) (hj2 : j % 2 = 1) (hk2 : k % 2 = 1)
    (h59 : 59 < 5 ^ i + 5 ^ j + 5 ^ k) (hmod3 : (5 ^ i + 5 ^ j + 5 ^ k) % 3 = 2) :
    Good (5 ^ i + 5 ^ j + 5 ^ k) := by
  by_cases hsm : i ≤ 5 ∧ j ≤ 5 ∧ k ≤ 5
  · exact small_cases i j k hsm.1 hsm.2.1 hsm.2.2 h59 hmod3
  · have hlarge : 15625 ≤ 5 ^ i + 5 ^ j + 5 ^ k := by
      have h6 : 6 ≤ i ∨ 6 ≤ j ∨ 6 ≤ k := by omega
      have h56 : 15625 = 5 ^ 6 := by decide
      rw [h56]
      rcases h6 with h | h | h
      · exact le_trans (Nat.pow_le_pow_right (by decide) h)
          (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      · exact le_trans (Nat.pow_le_pow_right (by decide) h)
          (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
      · exact le_trans (Nat.pow_le_pow_right (by decide) h) (Nat.le_add_left _ _)
    exact large_cases i j k hi2 hj2 hk2 h59 hlarge

private theorem main_proof : OMA.R_OeisA195441_conjecture_R1.H1 := by
  intro i j k n h59 hmod3 hprime
  dsimp only [n] at h59 hmod3 hprime ⊢
  have hm3 : (5 ^ i % 3 + 5 ^ j % 3 + 5 ^ k % 3) % 3 = 2 := by
    have : (5 ^ i + 5 ^ j + 5 ^ k) % 3 = (5 ^ i % 3 + 5 ^ j % 3 + 5 ^ k % 3) % 3 := by
      rw [Nat.add_mod (5 ^ i + 5 ^ j), Nat.add_mod (5 ^ i) (5 ^ j),
        Nat.add_mod (5 ^ i % 3 + 5 ^ j % 3), Nat.mod_mod]
    omega
  rw [pow_five_mod_three, pow_five_mod_three, pow_five_mod_three] at hm3
  have hpar : (i % 2 = 0 ∧ j % 2 = 1 ∧ k % 2 = 1) ∨
              (j % 2 = 0 ∧ i % 2 = 1 ∧ k % 2 = 1) ∨
              (k % 2 = 0 ∧ i % 2 = 1 ∧ j % 2 = 1) := by
    by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0 <;> by_cases hk : k % 2 = 0 <;>
      simp [hi, hj, hk] at hm3 <;> omega
  rcases hpar with ⟨hi, hj, hk⟩ | ⟨hj, hi, hk⟩ | ⟨hk, hi, hj⟩
  · exact main_ordered i j k hi hj hk h59 hmod3 hprime
  · have heq : 5 ^ i + 5 ^ j + 5 ^ k = 5 ^ j + 5 ^ i + 5 ^ k := by omega
    rw [heq] at h59 hmod3 hprime ⊢
    exact main_ordered j i k hj hi hk h59 hmod3 hprime
  · have heq : 5 ^ i + 5 ^ j + 5 ^ k = 5 ^ k + 5 ^ i + 5 ^ j := by omega
    rw [heq] at h59 hmod3 hprime ⊢
    exact main_ordered k i j hk hi hj h59 hmod3 hprime

end A195441H1

theorem OMA.solution : OMA.R_OeisA195441_conjecture_R1.H1 :=
  A195441H1.main_proof
