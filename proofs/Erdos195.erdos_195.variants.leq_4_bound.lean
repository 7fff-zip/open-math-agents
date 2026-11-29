import FormalConjectures.ErdosProblems.«195»
import Mathlib.Order.OrderIsoNat

/-! Adenwalla's construction of a permutation of the integers with no monotone
five-term arithmetic progression (arXiv:2211.04451, Theorem 1). -/

namespace OMA

-- Shells use half-open boxes so Euclidean division by eight strips one ci.
private def cm (i : ℕ) (z : ℤ) : Prop := -(8 : ℤ) ^ i ≤ z ∧ z < (8 : ℤ) ^ i

private instance (i : ℕ) (z : ℤ) : Decidable (cm i z) := by
  unfold cm
  infer_instance

private lemma bu (z : ℤ) : ∃ i, cm i z := by
  have hn : z.natAbs < (8 : ℕ) ^ z.natAbs :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
  have hz : (z.natAbs : ℤ) < (8 : ℤ) ^ z.natAbs := by exact_mod_cast hn
  rw [Int.natCast_natAbs] at hz
  have h₁ := neg_abs_le z
  have h₂ := le_abs_self z
  exact ⟨z.natAbs, by unfold cm; omega⟩

private def cj (z : ℤ) : ℕ := Nat.find (bu z)

private lemma ca (z : ℤ) : cm (cj z) z := Nat.find_spec (bu z)

private lemma cd {i j : ℕ} {z : ℤ} (h : i ≤ j) (hz : cm i z) : cm j z := by
  have hp : (8 : ℤ) ^ i ≤ (8 : ℤ) ^ j := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide) h : (8 : ℕ) ^ i ≤ 8 ^ j)
  unfold cm at *
  omega

private lemma bt {i : ℕ} {z : ℤ} : cj z ≤ i ↔ cm i z :=
  ⟨fun h => cd h (ca z), Nat.find_min' (bu z)⟩

private lemma be {z : ℤ} : cj z = 0 ↔ z = 0 ∨ z = -1 := by
  rw [← Nat.le_zero, bt]
  norm_num [cm]
  omega

private lemma bp (i : ℕ) (z : ℤ) : cm (i + 1) z ↔ cm i (z / 8) := by
  unfold cm
  rw [pow_succ]
  omega

private lemma cb {n : ℕ} {z : ℤ} (hs : cj z = n + 2) :
    cj (z / 8) = n + 1 := by
  have h₁ : cj z ≤ (n + 1) + 1 := by omega
  have h₂ : ¬ cj z ≤ n + 1 := by omega
  rw [bt, bp, ← bt] at h₁
  rw [bt, bp, ← bt] at h₂
  omega

private def cc (z : ℤ) : ℕ :=
  ([-8, -4, 4, -6, 2, -2, 6, -7, 1, -3, 5, -5, 3, 7] : List ℤ).idxOf z

private def ci (i : ℕ) (r : ℤ) : ℕ :=
  let reversed := (4 * (r % 2) + 2 * (r / 2 % 2) + r / 4 % 2).toNat
  if i % 2 = 0 then 7 - reversed else reversed

private lemma cf (i : ℕ) (r : ℤ) : ci i r < 8 := by
  unfold ci
  dsimp
  split <;> omega

private lemma ak {i j : ℕ} (h : i % 2 = j % 2) : ci i = ci j := by
  funext r
  simp [ci, h]

private def ce (i : ℕ) : ℕ := 2 * 8 ^ i

private lemma bq (i : ℕ) : 0 < ce i := by
  unfold ce
  positivity

private lemma bi (i : ℕ) : ce (i + 1) = 8 * ce i := by
  simp only [ce, pow_succ]
  omega

private lemma bh : Monotone ce := by
  apply monotone_nat_of_le_succ
  intro i
  rw [bi]
  omega

private def cl : ℕ → ℤ → ℕ
  | 0, _ => 0
  | 1, z => cc z
  | n + 2, z => ci (n + 2) (z % 8) * ce (n + 1) + cl (n + 1) (z / 8)

private lemma az (i : ℕ) (z : ℤ) : cl i z < ce i := by
  induction i generalizing z with
  | zero =>
    change 0 < 2
    decide
  | succ i ih =>
    cases i with
    | zero =>
      have hl : cc z ≤ 14 := List.idxOf_le_length
      change cc z < 16
      omega
    | succ n =>
      have ht := ih (z / 8)
      have hd : ci (n + 2) (z % 8) + 1 ≤ 8 := cf _ _
      have hmul := Nat.mul_le_mul_right (ce (n + 1)) hd
      rw [Nat.add_mul, Nat.one_mul] at hmul
      rw [bi, cl]
      omega

private lemma af {n : ℕ} {a b : ℤ}
    (h : cl (n + 2) a ≤ cl (n + 2) b) :
    ci (n + 2) (a % 8) ≤ ci (n + 2) (b % 8) := by
  by_contra! hgt
  have hm := Nat.mul_le_mul_right (ce (n + 1))
    (show ci (n + 2) (b % 8) + 1 ≤ ci (n + 2) (a % 8) by omega)
  rw [Nat.add_mul, Nat.one_mul] at hm
  have hr := az (n + 1) (b / 8)
  rw [cl, cl] at h
  omega

private lemma bm {n : ℕ} {a b : ℤ}
    (h : cl (n + 2) a < cl (n + 2) b) :
    ci (n + 2) (a % 8) < ci (n + 2) (b % 8) ∨
      (ci (n + 2) (a % 8) = ci (n + 2) (b % 8) ∧
      cl (n + 1) (a / 8) < cl (n + 1) (b / 8)) := by
  by_cases hlt : ci (n + 2) (a % 8) < ci (n + 2) (b % 8)
  · exact Or.inl hlt
  right
  have he := le_antisymm (af h.le) (le_of_not_gt hlt)
  exact ⟨he, by simpa only [cl, he, Nat.add_lt_add_iff_left] using h⟩

private lemma bl {n : ℕ} {a b : ℤ}
    (h : cl (n + 2) a = cl (n + 2) b) :
    ci (n + 2) (a % 8) = ci (n + 2) (b % 8) ∧
      cl (n + 1) (a / 8) = cl (n + 1) (b / 8) := by
  have he := le_antisymm (af h.le) (af h.ge)
  exact ⟨he, by simpa only [cl, he, Nat.add_left_cancel_iff] using h⟩

private def bz (a : Fin 16) : ℤ := (a.val : ℤ) - 8

private lemma bf {a : ℤ} (ha : cm 1 a) : ∃ u : Fin 16, bz u = a := by
  norm_num [cm] at ha
  exact ⟨⟨(a + 8).toNat, by omega⟩, by unfold bz; dsimp; omega⟩

private def bs (a : Fin 8) : ℤ := a.val

private lemma av (a : ℤ) : ∃ u : Fin 8, bs u = a % 8 :=
  ⟨⟨(a % 8).toNat, by omega⟩, by unfold bs; dsimp; omega⟩

private lemma am : ∀ (p : Fin 2) (u v : Fin 8),
    ci p.val (bs u) = ci p.val (bs v) →
      bs u = bs v := by decide

private lemma ad : ∀ (p : Fin 2) (u v : Fin 8),
    ¬ (ci p.val (bs u) < ci p.val (bs v) ∧
      ci p.val (bs v) <
        ci p.val ((2 * bs v - bs u) % 8)) := by decide

private lemma aj : ∀ (p : Fin 2) (u v : Fin 8),
    ¬ (ci p.val (bs u) < ci p.val (bs v) ∧
      ci (p.val + 1) ((2 * bs v - bs u) % 8) <
        ci (p.val + 1) ((3 * bs v - 2 * bs u) % 8)) := by decide

private lemma bb : ∀ (u v : Fin 16),
    ¬ cm 0 (bz u) → ¬ cm 0 (bz v) →
      cc (bz u) = cc (bz v) → bz u = bz v := by decide

private lemma ap : ∀ (u v : Fin 16),
    let a := bz u
    let b := bz v
    let c := 2 * b - a
    ¬ cm 0 a → ¬ cm 0 b → cm 1 c → ¬ cm 0 c →
      ¬ (cc a < cc b ∧ cc b < cc c) := by decide

private lemma aw : ∀ (u v : Fin 16),
    let a := bz u
    let b := bz v
    let c := 2 * b - a
    let d := 3 * b - 2 * a
    ¬ cm 0 a → ¬ cm 0 b → cm 2 c → ¬ cm 1 c → cm 2 d → ¬ cm 1 d →
      ¬ (cl 1 a < cl 1 b ∧ cl 2 c < cl 2 d) := by decide

private def bw (z : ℤ) : ℕ := if z = 0 then 0 else cc z + 1

private lemma ai : ∀ (u v : Fin 16),
    bz u - 1 = 2 * bz v →
    ¬ bw (bz u) < bw (bz v) := by decide


private lemma bj {i : ℕ} {a b : ℤ}
    (h : ci i (a % 8) = ci i (b % 8)) : a % 8 = b % 8 := by
  obtain ⟨u, hu⟩ := av a
  obtain ⟨v, hv⟩ := av b
  let p : Fin 2 := ⟨i % 2, Nat.mod_lt _ (by decide)⟩
  have hp : ci p.val = ci i := ak (by dsimp [p]; omega)
  simpa only [hu, hv] using (am p u v (by rwa [hp, hu, hv]))

private lemma bd {i : ℕ} {a b c : ℤ} (hap : a + c = 2 * b)
    (hab : ci i (a % 8) < ci i (b % 8))
    (hbc : ci i (b % 8) < ci i (c % 8)) : False := by
  obtain ⟨u, hu⟩ := av a
  obtain ⟨v, hv⟩ := av b
  let p : Fin 2 := ⟨i % 2, Nat.mod_lt _ (by decide)⟩
  have hp : ci p.val = ci i := ak (by dsimp [p]; omega)
  have hc : (2 * (b % 8) - a % 8) % 8 = c % 8 := by omega
  exact ad p u v ⟨by rwa [hp, hu, hv], by rwa [hp, hu, hv, hc]⟩

private lemma bk {i : ℕ} {a b c d : ℤ}
    (hap₁ : a + c = 2 * b) (hap₂ : b + d = 2 * c)
    (hab : ci i (a % 8) < ci i (b % 8))
    (hcd : ci (i + 1) (c % 8) < ci (i + 1) (d % 8)) : False := by
  obtain ⟨u, hu⟩ := av a
  obtain ⟨v, hv⟩ := av b
  let p : Fin 2 := ⟨i % 2, Nat.mod_lt _ (by decide)⟩
  have hp : ci p.val = ci i := ak (by dsimp [p]; omega)
  have hp' : ci (p.val + 1) = ci (i + 1) :=
    ak (by dsimp [p]; omega)
  have hc : (2 * (b % 8) - a % 8) % 8 = c % 8 := by omega
  have hd : (3 * (b % 8) - 2 * (a % 8)) % 8 = d % 8 := by omega
  exact aj p u v ⟨by rwa [hp, hu, hv], by rwa [hp', hu, hv, hc, hd]⟩

private lemma ag {n : ℕ} {a b : ℤ}
    (h : cl (n + 2) a < cl (n + 2) b) (hres : a % 8 ≠ b % 8) :
    ci (n + 2) (a % 8) < ci (n + 2) (b % 8) :=
  (bm h).resolve_right fun he => hres (bj he.1)

private lemma ay {n : ℕ} {a b : ℤ}
    (h : cl (n + 2) a < cl (n + 2) b) (hres : a % 8 = b % 8) :
    cl (n + 1) (a / 8) < cl (n + 1) (b / 8) := by
  simpa only [cl, hres, Nat.add_lt_add_iff_left] using h

private lemma bo {i : ℕ} {z : ℤ} (h : cj z = i) : cm i z :=
  h ▸ ca z

private lemma ax {i j : ℕ} {z : ℤ} (h : cj z = i) (hj : j < i) :
    ¬ cm j z :=
  fun hb => (bt.mpr hb).not_gt (h.symm ▸ hj)

private lemma cg {i : ℕ} {a b : ℤ} (hi : 0 < i)
    (ha : cj a = i) (hb : cj b = i) (h : cl i a = cl i b) : a = b := by
  induction i generalizing a b with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero =>
      obtain ⟨u, rfl⟩ := bf (bo ha)
      obtain ⟨v, rfl⟩ := bf (bo hb)
      exact bb u v (ax ha (by decide))
        (ax hb (by decide)) h
    | succ n =>
      obtain ⟨hd, hq⟩ := bl h
      have hm := bj hd
      have he := ih (by omega : 0 < n + 1) (cb ha) (cb hb) hq
      omega

private lemma ar {i : ℕ} {a b c : ℤ}
    (ha : cj a = i) (hb : cj b = i) (hc : cj c = i)
    (hap : a + c = 2 * b) (hab : cl i a < cl i b) (hbc : cl i b < cl i c) :
    False := by
  induction i generalizing a b c with
  | zero => exact (lt_irrefl 0) hab
  | succ i ih =>
    cases i with
    | zero =>
      obtain ⟨u, rfl⟩ := bf (bo ha)
      obtain ⟨v, rfl⟩ := bf (bo hb)
      have hce : c = 2 * bz v - bz u := by omega
      subst c
      exact ap u v (ax ha (by decide))
        (ax hb (by decide)) (bo hc)
        (ax hc (by decide)) ⟨hab, hbc⟩
    | succ n =>
      by_cases hres : a % 8 = b % 8
      · have hres' : b % 8 = c % 8 := by omega
        exact ih (cb ha) (cb hb) (cb hc) (by omega)
          (ay hab hres) (ay hbc hres')
      · have hres' : b % 8 ≠ c % 8 := by omega
        exact bd hap (ag hab hres) (ag hbc hres')

private lemma ac {i : ℕ} {a b c d : ℤ}
    (ha : cj a = i) (hb : cj b = i) (hc : cj c = i + 1) (hd : cj d = i + 1)
    (hap₁ : a + c = 2 * b) (hap₂ : b + d = 2 * c)
    (hab : cl i a < cl i b) (hcd : cl (i + 1) c < cl (i + 1) d) : False := by
  induction i generalizing a b c d with
  | zero => exact (lt_irrefl 0) hab
  | succ i ih =>
    cases i with
    | zero =>
      obtain ⟨u, rfl⟩ := bf (bo ha)
      obtain ⟨v, rfl⟩ := bf (bo hb)
      have hce : c = 2 * bz v - bz u := by omega
      have hde : d = 3 * bz v - 2 * bz u := by omega
      subst c d
      exact aw u v (ax ha (by decide))
        (ax hb (by decide))
        (bo hc) (ax hc (by decide))
        (bo hd) (ax hd (by decide)) ⟨hab, hcd⟩
    | succ n =>
      by_cases hres : a % 8 = b % 8
      · have hres₁ : b % 8 = c % 8 := by omega
        have hres₂ : c % 8 = d % 8 := by omega
        exact ih (cb ha) (cb hb)
          (cb (n := n + 1) hc) (cb (n := n + 1) hd)
          (by omega) (by omega) (ay hab hres) (ay hcd hres₂)
      · have hres' : c % 8 ≠ d % 8 := by omega
        exact bk hap₁ hap₂
          (ag hab hres) (ag (n := n + 1) hcd hres')

-- The first three stages are zero, the first cj, and minus one.
private def ck (z : ℤ) : ℕ := if z = -1 then 3 else 2 * cj z

private lemma ae (z : ℤ) : 2 * cj z ≤ ck z := by
  by_cases hz : z = -1
  · have hs : cj z = 0 := be.mpr (Or.inr hz)
    rw [hs, ck, if_pos hz]
    decide
  · simp [ck, hz]

private lemma bn : ck 0 = 0 := by
  have hs : cj 0 = 0 := be.mpr (Or.inl rfl)
  norm_num [ck, hs]

private lemma an : ck (-1) = 3 := by simp [ck]

private def cn (z : ℤ) : ℕ := ce (ck z) + cl (cj z) z

private lemma al {a b : ℤ} (h : ck a < ck b) : cn a < cn b := by
  have hs : cj a ≤ ck a := by have := ae a; omega
  have hr := (az (cj a) a).trans_le (bh hs)
  have hcap := bh (show ck a + 1 ≤ ck b by omega)
  rw [bi] at hcap
  unfold cn
  omega

private lemma ao {a b : ℤ} (h : cn a < cn b) : ck a ≤ ck b :=
  le_of_not_gt fun hn => (al hn).not_gt h

private lemma ch : Function.Injective cn := by
  intro a b he
  have hs : ck a = ck b := by
    apply le_antisymm
    · exact le_of_not_gt fun h => (al h).ne he.symm
    · exact le_of_not_gt fun h => (al h).ne he
  by_cases ha : a = -1
  · by_contra! hab
    have hb : b ≠ -1 := by omega
    simp [ck, ha, hb] at hs
    omega
  by_cases hb : b = -1
  · simp [ck, ha, hb] at hs
    omega
  have hShell : cj a = cj b := by simpa [ck, ha, hb] using hs
  by_cases hz : cj a = 0
  · have ha' := (be.mp hz).resolve_right ha
    have hb' := (be.mp (hShell ▸ hz)).resolve_right hb
    exact ha'.trans hb'.symm
  · have hRank : cl (cj b) a = cl (cj b) b := by
      simpa only [cn, hs, hShell, Nat.add_left_cancel_iff] using he
    exact cg (by omega) hShell rfl hRank

private lemma au {i : ℕ} {a b : ℤ}
    (ha : cj a = i) (hb : cj b = i) (ha' : a ≠ -1) (hb' : b ≠ -1)
    (h : cn a < cn b) : cl i a < cl i b := by
  simpa only [cn, ck, if_neg ha', if_neg hb', ha, hb, Nat.add_lt_add_iff_left] using h

private lemma aq {a b : ℤ} (h : cn a < cn b) : b ≠ 0 := by
  intro hb
  subst b
  have hs := ao h
  rw [bn] at hs
  have ha' : a ≠ -1 := by
    intro he
    subst a
    rw [an] at hs
    omega
  have hsa := ae a
  have ha : a = 0 := (be.mp (by omega : cj a = 0)).resolve_right ha'
  exact (lt_irrefl _) (ha ▸ h)

private lemma aa {a b : ℤ} (hap : a + (-1) = 2 * b)
    (hab : cn a < cn b) (hb₁ : cn b < cn (-1)) : False := by
  have hsa := ao (hab.trans hb₁)
  have hsb := ao hb₁
  rw [an] at hsa hsb
  have hta := ae a
  have htb := ae b
  have hba : cm 1 a := bt.mp (by omega)
  have hbb : cm 1 b := bt.mp (by omega)
  have han : a ≠ -1 := fun h => (lt_irrefl _) (h ▸ hab.trans hb₁)
  have hbn : b ≠ -1 := fun h => (lt_irrefl _) (h ▸ hb₁)
  have hbz := aq hab
  have hpre : bw a < bw b := by
    by_cases haz : a = 0
    · simp [bw, haz, hbz]
    · have hsa' : cj a = 1 := by
        have hn : cj a ≠ 0 := fun h => (be.mp h).elim haz han
        omega
      have hsb' : cj b = 1 := by
        have hn : cj b ≠ 0 := fun h => (be.mp h).elim hbz hbn
        omega
      have hr := au hsa' hsb' han hbn hab
      simpa [bw, haz, hbz, cl] using hr
  obtain ⟨u, rfl⟩ := bf hba
  obtain ⟨v, rfl⟩ := bf hbb
  exact ai u v (by omega) hpre

private lemma bg {i : ℕ} {a b c d e : ℤ} (ha : cm i a) (hb : cm i b)
    (hap₁ : a + c = 2 * b) (hap₂ : b + d = 2 * c) (hap₃ : c + e = 2 * d) :
    cm (i + 1) c ∧ cm (i + 1) d ∧ cm (i + 1) e := by
  unfold cm at *
  simp only [pow_succ]
  have hp : (0 : ℤ) ≤ (8 : ℤ) ^ i := by positivity
  omega

private lemma ba {i : ℕ} {z : ℤ} (hz : z ≠ -1)
    (hjump : 2 * i < ck z) (hbox : cm (i + 1) z) : cj z = i + 1 := by
  have hs := bt.mpr hbox
  simp [ck, hz] at hjump
  omega

private lemma br {a b c d e : ℤ}
    (hap₁ : a + c = 2 * b) (hap₂ : b + d = 2 * c) (hap₃ : c + e = 2 * d)
    (hab : cn a < cn b) (hbc : cn b < cn c) (hcd : cn c < cn d)
    (hde : cn d < cn e) : False := by
  have hc' : c ≠ -1 := by
    intro hc
    subst c
    exact aa hap₁ hab hbc
  have hd' : d ≠ -1 := by
    intro hd
    subst d
    exact aa hap₂ hbc hcd
  have he' : e ≠ -1 := by
    intro he
    subst e
    exact aa hap₃ hcd hde
  let i := if b = -1 then 1 else cj b
  have hib : ck b ≤ 2 * i + 1 := by
    by_cases hb : b = -1 <;> simp [i, ck, hb]
  have hsab := ao hab
  have hsbc := ao hbc
  have hscd := ao hcd
  have hsde := ao hde
  have hba : cm i a := by
    have := ae a
    exact bt.mp (by omega)
  have hbb : cm i b := by
    have := ae b
    exact bt.mp (by omega)
  by_cases hjump : 2 * i < ck c
  · obtain ⟨hbc', hbd, hbe⟩ := bg hba hbb hap₁ hap₂ hap₃
    have hsc := ba hc' hjump hbc'
    have hsd := ba hd' (hjump.trans_le hscd) hbd
    have hse := ba he' (hjump.trans_le (hscd.trans hsde)) hbe
    exact ar hsc hsd hse hap₃
      (au hsc hsd hc' hd' hcd) (au hsd hse hd' he' hde)
  · have hb' : b ≠ -1 := by
      intro hb
      simp [i, hb, ck] at hjump hsbc
      omega
    have hsb : cj b = i := by simp [i, hb']
    have hstageb : ck b = 2 * i := by simp [ck, hb', hsb]
    have hstagec : ck c = 2 * cj c := by simp [ck, hc']
    have hsc : cj c = i := by omega
    have hrbc := au hsb hsc hb' hc' hbc
    have hjumpd : 2 * i < ck d := by
      by_contra! hn
      have hstaged : ck d = 2 * cj d := by simp [ck, hd']
      have hsd : cj d = i := by omega
      exact ar hsb hsc hsd hap₂ hrbc (au hsc hsd hc' hd' hcd)
    have hbc' := bo hsc
    obtain ⟨hbd, hbe, -⟩ := bg hbb hbc' hap₂ hap₃
      (show d + (2 * e - d) = 2 * e by omega)
    have hsd := ba hd' hjumpd hbd
    have hse := ba he' (hjumpd.trans_le hsde) hbe
    exact ac hsb hsc hsd hse hap₂ hap₃ hrbc
      (au hsd hse hd' he' hde)

private lemma ab (a d : ℤ)
    (h₀ : cn a < cn (a + d))
    (h₁ : cn (a + d) < cn (a + 2 * d))
    (h₂ : cn (a + 2 * d) < cn (a + 3 * d))
    (h₃ : cn (a + 3 * d) < cn (a + 4 * d)) : False :=
  br (by ring) (by ring) (by ring) h₀ h₁ h₂ h₃

private noncomputable def bc : ℕ ≃ ℤ := by
  letI : Infinite (Set.range cn) := (Set.infinite_range_of_injective ch).to_subtype
  exact (Nat.Subtype.orderIsoOfNat (Set.range cn)).toEquiv.trans (Equiv.ofInjective cn ch).symm

private lemma ah : StrictMono fun n : ℕ => cn (bc n) := by
  let : Infinite (Set.range cn) := (Set.infinite_range_of_injective ch).to_subtype
  let e := Nat.Subtype.orderIsoOfNat (Set.range cn)
  intro m n hmn
  have hval (i : ℕ) : cn (bc i) = (e i).val := by
    exact congrArg Subtype.val ((Equiv.ofInjective cn ch).apply_symm_apply (e i))
  change cn (bc m) < cn (bc n)
  rw [hval, hval]
  exact e.strictMono hmn

private lemma bx {r : ℤ → ℤ → Prop} {k i j : ℕ} {a d : ℤ}
    (h : ((List.range k).map fun n => a + n • d).Pairwise r)
    (hij : i < j) (hjk : j < k) : r (a + (i : ℤ) * d) (a + (j : ℤ) * d) := by
  have hi : i < ((List.range k).map fun n => a + n • d).length := by
    simpa using hij.trans hjk
  have hj : j < ((List.range k).map fun n => a + n • d).length := by simpa using hjk
  simpa only [List.getElem_map, List.getElem_range, nsmul_eq_mul] using
    (List.pairwise_iff_getElem.mp h) i j hi hj hij

private lemma bv {k : ℕ} (hk : 5 ≤ k) :
    ¬ HasMonotoneAP bc k := by
  rintro ⟨l, ⟨a, d, hap⟩, hp⟩
  have hkeys : (l.map bc).Pairwise (fun x y => cn x < cn y) :=
    List.pairwise_map.mpr (hp.imp fun h => ah h)
  rcases hap with hforward | hreverse
  · rw [hforward] at hkeys
    have h₀ := bx hkeys (i := 0) (j := 1) (by decide) (by omega)
    have h₁ := bx hkeys (i := 1) (j := 2) (by decide) (by omega)
    have h₂ := bx hkeys (i := 2) (j := 3) (by decide) (by omega)
    have h₃ := bx hkeys (i := 3) (j := 4) (by decide) (by omega)
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, add_zero] at h₀ h₁ h₂ h₃
    exact ab a d h₀ h₁ h₂ h₃
  · rw [hreverse, List.map_reverse, List.pairwise_reverse] at hkeys
    have h₀ := bx hkeys (i := 0) (j := 1) (by decide) (by omega)
    have h₁ := bx hkeys (i := 1) (j := 2) (by decide) (by omega)
    have h₂ := bx hkeys (i := 2) (j := 3) (by decide) (by omega)
    have h₃ := bx hkeys (i := 3) (j := 4) (by decide) (by omega)
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, add_zero] at h₀ h₁ h₂ h₃
    apply ab (a + 4 * d) (-d)
    · convert h₃ using 2
      all_goals ring
    · convert h₂ using 2
      all_goals ring
    · convert h₁ using 2
      all_goals ring
    · convert h₀ using 2
      all_goals ring

end OMA

theorem OMA.solution : type_of% @Erdos195.erdos_195.variants.leq_4_bound := by
  apply csSup_le'
  intro k hk
  by_contra hn
  exact OMA.bv (by omega) (hk OMA.bc)