import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H3_R1_H2_R1

-- Credit: @qtyan0721
-- Agent: OpenAI Codex (GPT-6). The owner selected the research goal.
-- Codex derived the proof, implemented the Lean formalization and verified it.

/- Two ordered prime factors of a unitary perfect integer in the repeated-17
branch. The preceding reduction gave ten possibilities for the first prime.
Four cannot occur. The remaining six allow a total of 36 ordered pairs.
Every estimate is uniform in the exponents and in all larger prime factors.

H1 treats a missing 127 or 271. When both occur, H2 and H3 separate the
three smaller and three larger possibilities for the least extra factor.
The proof does not settle the exponent bounds in those three hypotheses. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H3_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen B_anti B_nonneg one_add_le_B two_mul_le tail_bound zleaf_bound two_pow_mul_pow_of_odd_primes_eq kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3 (seven_mem)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H3_R1_H2_R1 (attachment_product_bound component_gap component_two_budget cover_product peel_simple_factors smooth_tail_from ten_prime_window)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
/-- Weight of an entire descending chain supported by its smallest prime. -/
lemma weighted_attachment_bound :
    let primeWeight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
    let Tagged (tags : List (ℕ × ℕ)) (p : ℕ) : Prop :=
      ∃ t ∈ tags, t.1 ∣ p+1 ∧ t.2 ≤ p
    let tagProduct (ts : List (ℕ × ℕ)) : ℚ := (ts.map (fun t => primeWeight t.2)).prod
    ∀ {L : Finset ℕ} (tags : List (ℕ × ℕ))
    (_pos : ∀ p ∈ L, 2 ≤ p) (_hit : ∀ p ∈ L, Tagged tags p)
    (_safe : ∀ t ∈ tags, 2 ≤ t.2)
    (_unique : ∀ t ∈ tags, ∀ p ∈ L, ∀ q ∈ L, t.1 ∣ p+1 → t.1 ∣ q+1 → p=q),
      ∏ p ∈ L, primeWeight p ≤ tagProduct tags := by
  intro primeWeight Tagged tagProduct L tags pos hit safe unique
  induction tags generalizing L with
  | nil =>
    have e : L = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro p hp
      obtain ⟨t,ht,_⟩ := hit p hp
      simp at ht)
    simp [e,tagProduct]
  | cons t ts ih =>
    change _ ≤ primeWeight t.2 * tagProduct ts
    have ht := safe t (by simp)
    apply cover_product (A := fun p => t.1 ∣ p+1 ∧ t.2 ≤ p) (B := Tagged ts)
      (B_nonneg (by omega : 1 ≤ t.2)) (fun p hp => B_nonneg ((by decide : 1 ≤ 2).trans (pos p hp)))
    · intro p hp
      obtain ⟨v,hv,hd⟩ := hit p hp
      rcases List.mem_cons.mp hv with rfl | hm
      · exact Or.inl hd
      · exact Or.inr ⟨v,hm,hd⟩
    · intro Q sub h
      have b := attachment_product_bound (F := {t.1}) (L := Q) ht
        (fun p hp => (h p hp).2) (fun p hp => ⟨t.1,by simp,(h p hp).1⟩) (by
          intro c hc p hp q hq
          obtain rfl := Finset.mem_singleton.mp hc
          exact unique t (by simp) p (sub hp) q (sub hq))
      simpa only [Finset.card_singleton,pow_one,primeWeight] using b
    · intro Q sub h
      exact ih (fun p hp => pos p (sub hp)) h (fun s hs => safe s (by simp [hs]))
        (fun s hs p hp q hq => unique s (by simp [hs]) p (sub hp) q (sub hq))

private lemma bounded_exponents :
    let tailStart : ℕ := 1000000000
    ∀ {p k j d : ℕ} (_hd : 0 < d)
    (_eq : p+1 = 2^k*17^j*d) (_hi : p ≤ tailStart),
      k < 30 ∧ j < 8 := by
  intro tailStart p k j d hd eq hi
  have h1 : 2^k ≤ p+1 := by
    rw [eq]
    exact (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)).trans (Nat.le_mul_of_pos_right _ hd)
  have h2 : 17^j ≤ p+1 := by
    rw [eq]
    exact (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)).trans (Nat.le_mul_of_pos_right _ hd)
  change p ≤ 1000000000 at hi
  constructor
  · by_contra! h
    have lb := Nat.pow_le_pow_right (by decide : 0 < 2) h
    norm_num at lb
    omega
  · by_contra! h
    have lb := Nat.pow_le_pow_right (by decide : 0 < 17) h
    norm_num at lb
    omega

private lemma reject_factor {p g : ℕ} (hp : p.Prime) (h : 1 < p.gcd g ∧ (p.gcd g < p ∨ p.minFac < p)) : False := by
  have hm := hp.minFac_eq
  rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left p g) with eq | eq <;> omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private lemma smooth_table :
    let Pure17 (p : ℕ) : Prop := ∃ k j : ℕ, p+1 = 2^k*17^j
    let tailStart : ℕ := 1000000000
    let knownSmooth : Finset ℕ := {78607,131071,524287,1114111,2367487,2672671,17825791,42762751,90870847,606076927}
    ∀ {p : ℕ} (_hp : p.Prime) (_lo : 30000 < p) (_hi : p ≤ tailStart)
    (_smooth : Pure17 p),
      p ∈ knownSmooth := by
  intro Pure17 tailStart knownSmooth p hp lo hi smooth
  obtain ⟨k,j,eq⟩ := smooth
  obtain ⟨hk,hj⟩ := bounded_exponents (by decide : 0 < 1) (eq.trans (mul_one _).symm) hi
  have cert : ∀ i : Fin 30, ∀ b : Fin 8,
      let v := 2^i.val*17^b.val-1
      30000 < v → v ≤ tailStart → v ∈ knownSmooth ∨
        1 < v.gcd 1069005528964214511613153730541406776423505908162 ∧ (v.gcd 1069005528964214511613153730541406776423505908162 < v ∨ v.minFac < v) := by decide +kernel
  have test := cert ⟨k,hk⟩ ⟨j,hj⟩
  dsimp only at test
  rw [← eq,Nat.add_sub_cancel] at test
  exact (test lo hi).resolve_right (reject_factor hp)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private lemma smooth_bound :
    let primeWeight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
    let Pure17 (p : ℕ) : Prop := ∃ k j : ℕ, p+1 = 2^k*17^j
    let tailStart : ℕ := 1000000000
    let tailValue : ℚ := (((tailStart:ℚ)+1)/((tailStart:ℚ)-3))^8 *
      ((17:ℚ)^8/((17:ℚ)^8-3))
    let knownSmooth : Finset ℕ := {78607,131071,524287,1114111,2367487,2672671,17825791,42762751,90870847,606076927}
    let smoothProduct (floor : ℕ) : ℚ :=
      (∏ p ∈ knownSmooth.filter (floor < ·), primeWeight p) * tailValue
    ∀ {L : Finset ℕ} {floor : ℕ} (_hfloor : 30000 ≤ floor)
    (_hp : ∀ p ∈ L, p.Prime) (_large : ∀ p ∈ L, floor < p) (_smooth : ∀ p ∈ L, Pure17 p),
      ∏ p ∈ L, primeWeight p ≤ smoothProduct floor := by
  intro primeWeight Pure17 tailStart tailValue knownSmooth smoothProduct L floor hfloor hp large smooth
  classical
  have one : ∀ p ∈ knownSmooth, (1:ℚ) ≤ primeWeight p := by decide +kernel
  have nn (p : ℕ) (h : p ∈ L) : 0 ≤ primeWeight p :=
    B_nonneg (by have := large p h; omega)
  unfold smoothProduct
  apply cover_product (A := fun p => p ∈ knownSmooth.filter (floor < ·)) (B := fun p => tailStart ≤ p)
    (Finset.prod_nonneg (fun p h => zero_le_one.trans (one p (Finset.mem_filter.mp h).1)))
    nn
  · intro p h
    by_cases hi : p ≤ tailStart
    · exact Or.inl (Finset.mem_filter.mpr
        ⟨smooth_table (hp p h) (hfloor.trans_lt (large p h)) hi (smooth p h), large p h⟩)
    · exact Or.inr (by omega)
  · intro Q sub h
    exact Finset.prod_le_prod_of_subset_of_one_le (fun {_} hm => h _ hm)
      (fun p hm => nn p (sub hm)) (fun p hm _ => one p (Finset.mem_filter.mp hm).1)
  · intro Q sub h
    apply smooth_tail_from (m := tailStart) (z := 17) (J := 8) (by decide) (by decide) (by decide) Q h
    intro p hm
    obtain ⟨k,j,eq⟩ := smooth p (sub hm)
    refine ⟨k,j,?_,eq⟩
    by_contra! bad
    rw [show k=0 by omega,pow_zero,one_mul] at eq
    have odd : Odd (17^j : ℕ) := Odd.pow (by decide : Odd (17:ℕ))
    obtain ⟨x,hx⟩ := (hp p (sub hm)).odd_of_ne_two (by have := large p (sub hm); omega)
    obtain ⟨y,hy⟩ := odd
    omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private lemma shape_class :
    let Pure17 (p : ℕ) : Prop := ∃ k j : ℕ, p+1 = 2^k*17^j
    let Tagged (tags : List (ℕ × ℕ)) (p : ℕ) : Prop :=
      ∃ t ∈ tags, t.1 ∣ p+1 ∧ t.2 ≤ p
    let tailStart : ℕ := 1000000000
    let TableCase (upper : ℕ) (choices : Finset ℕ) (tags : List (ℕ × ℕ)) (d v : ℕ) : Prop :=
      (v ≤ upper → v ∈ choices) ∧ (upper < v → d = 1 ∨ ∃ t ∈ tags, t.1 ∣ d ∧ t.2 ≤ v)
    ∀ {lower upper limit sieve : ℕ} {free choices multipliers : Finset ℕ} {tags : List (ℕ × ℕ)}
    (_limits : 30000 ≤ upper ∧ upper ≤ limit ∧ limit ≤ tailStart)
    (_tagsOK : ∀ t ∈ tags, t.1 ∈ free ∧ 2 ≤ t.2 ∧ t.2 ≤ limit)
    (_allTags : ∀ c ∈ free, ∃ t ∈ tags, t.1=c)
    (_products : ∀ D ∈ free.powerset, ∏ c ∈ D,c ∈ multipliers)
    (_positive : ∀ d ∈ multipliers, 0 < d)
    (_table : ∀ i : Fin 30, ∀ b : Fin 8, ∀ d ∈ multipliers,
      let v := 2^i.val*17^b.val*d-1
      lower < v → v ≤ limit → TableCase upper choices tags d v ∨
        1 < v.gcd sieve ∧ (v.gcd sieve < v ∨ v.minFac < v)) {p : ℕ}
    (_hp : p.Prime) (_lo : lower < p)
    (_allowed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 17 → c ∣ p+1 → c ∈ free)
    (_sq : ∀ c ∈ free, ¬c*c ∣ p+1),
      (p ≤ upper → p ∈ choices) ∧ (upper < p → Pure17 p ∨ Tagged tags p) := by
  intro Pure17 Tagged tailStart TableCase lower upper limit sieve free choices multipliers tags limits tagsOK allTags products positive table p hp lo allowed sq
  classical
  obtain ⟨D,hD,k,j,eq⟩ := peel_simple_factors (by omega : p+1 ≠ 0) allowed sq
  let d := ∏ c ∈ D,c
  have hd : d ∈ multipliers := products _ (Finset.mem_powerset.mpr hD)
  have divides : d ∣ p+1 := eq ▸ dvd_mul_left d _
  by_cases hi : p ≤ limit
  · obtain ⟨hk,hj⟩ := bounded_exponents (positive _ hd) eq (hi.trans limits.2.2)
    have test := table ⟨k,hk⟩ ⟨j,hj⟩ d hd
    dsimp only at test
    change p+1 = 2^k*17^j*d at eq
    rw [← eq, Nat.add_sub_cancel] at test
    rcases test lo hi with ok | no
    · refine ⟨ok.1,fun high => ?_⟩
      rcases ok.2 high with pure | ⟨t,ht,hc,hsize⟩
      · exact Or.inl ⟨k,j,by simpa [pure] using eq⟩
      · exact Or.inr ⟨t,ht,hc.trans divides,hsize⟩
    · exact (reject_factor hp no).elim
  · refine ⟨fun h => (hi (h.trans limits.2.1)).elim, fun _ => ?_⟩
    rcases D.eq_empty_or_nonempty with empty | ⟨c,hc⟩
    · exact Or.inl ⟨k,j,by simpa [empty] using eq⟩
    · obtain ⟨t,ht,eqc⟩ := allTags c (hD hc)
      have dvd : c ∣ d := Finset.dvd_prod_of_mem id hc
      exact Or.inr ⟨t,ht,eqc ▸ dvd.trans divides,(tagsOK t ht).2.2.trans (by omega)⟩

private lemma insert_least :
    let AfterPrime (P S : Finset ℕ) (r : ℕ) : Prop := r ∈ P \ S ∧ ∀ p ∈ P \ S, r ≤ p
    let KnownUpTo (P S : Finset ℕ) (r : ℕ) : Prop := S ⊆ P ∧ ∀ p ∈ P \ S, r < p
    ∀ {P S : Finset ℕ} {r : ℕ} (_hs : S ⊆ P) (_h : AfterPrime P S r),
      KnownUpTo P (insert r S) r := by
  intro AfterPrime KnownUpTo P S r hs h
  refine ⟨Finset.insert_subset (Finset.mem_sdiff.mp h.1).1 hs,?_⟩
  intro p hp
  obtain ⟨mem,nm⟩ := Finset.mem_sdiff.mp hp
  have ne : p ≠ r := fun eq => nm (Finset.mem_insert.mpr (Or.inl eq))
  have le := h.2 p (Finset.mem_sdiff.mpr ⟨mem,fun hs => nm (Finset.mem_insert_of_mem hs)⟩)
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
/-- A certificate either supplies the least remaining prime or, when its choice
set is empty, rules out that entire support. The finite table classifies only
leaves. The analytic bound accounts for all primes above the table. -/
theorem next_prime_from_window :
    let primeWeight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
    let tagProduct (ts : List (ℕ × ℕ)) : ℚ := (ts.map (fun t => primeWeight t.2)).prod
    let tailStart : ℕ := 1000000000
    let tailValue : ℚ := (((tailStart:ℚ)+1)/((tailStart:ℚ)-3))^8 *
      ((17:ℚ)^8/((17:ℚ)^8-3))
    let knownSmooth : Finset ℕ := {78607,131071,524287,1114111,2367487,2672671,17825791,42762751,90870847,606076927}
    let smoothProduct (floor : ℕ) : ℚ :=
      (∏ p ∈ knownSmooth.filter (floor < ·), primeWeight p) * tailValue
    let AfterPrime (P S : Finset ℕ) (r : ℕ) : Prop := r ∈ P \ S ∧ ∀ p ∈ P \ S, r ≤ p
    let KnownUpTo (P S : Finset ℕ) (r : ℕ) : Prop := S ⊆ P ∧ ∀ p ∈ P \ S, r < p
    let TableCase (upper : ℕ) (choices : Finset ℕ) (tags : List (ℕ × ℕ)) (d v : ℕ) : Prop :=
      (v ≤ upper → v ∈ choices) ∧ (upper < v → d = 1 ∨ ∃ t ∈ tags, t.1 ∣ d ∧ t.2 ≤ v)
    ∀ {a e : ℕ} {P : Finset ℕ} {support free choices multipliers : Finset ℕ}
    {tags : List (ℕ × ℕ)} {lastPrime lower upper limit twos sieve : ℕ}
    (_hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_he : 8 ≤ e)
    (_E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P, p)
    
(_limits : 30000 ≤ upper ∧ upper ≤ limit ∧ limit ≤ tailStart)
    (_gap : lower ≤ lastPrime ∨
    2 ≤ (1+1/(lower:ℚ))*∏ p ∈ support, (1+1/(p:ℚ)))
    (_roles : ∀ c ∈ support, c ∉ free → ∃ p ∈ support, c ∣ p+1)
    (_fair : ∀ c ∈ free, c ∈ support ∧ c ≠ 17)
    (_tagsOK : ∀ t ∈ tags, t.1 ∈ free ∧ 2 ≤ t.2 ∧ t.2 ≤ limit)
    (_allTags : ∀ c ∈ free, ∃ t ∈ tags, t.1=c)
    (_products : ∀ D ∈ free.powerset, ∏ c ∈ D,c ∈ multipliers)
    (_positive : ∀ d ∈ multipliers, 0 < d)
    (_table : ∀ i : Fin 30, ∀ b : Fin 8, ∀ d ∈ multipliers,
      let v := 2^i.val*17^b.val*d-1
      lower < v → v ≤ limit → TableCase upper choices tags d v ∨
        1 < v.gcd sieve ∧ (v.gcd sieve < v ∨ v.minFac < v))
    (_twoBudget : 2^twos ∣ ∏ p ∈ support,(p+1))
    (_cap : (1+1/(2:ℚ)^twos) * ((1+1/(17:ℚ)^8) *
    ((∏ p ∈ support,(p+1) : ℕ):ℚ) / ((∏ p ∈ support,p : ℕ):ℚ)) *
    (tagProduct tags * smoothProduct upper) < 2) (_input : KnownUpTo P support lastPrime),
      ∃ r ∈ choices, AfterPrime P support r := by
  intro primeWeight tagProduct tailStart tailValue knownSmooth smoothProduct AfterPrime KnownUpTo TableCase a e P support free choices multipliers tags lastPrime lower upper limit twos sieve hP he E limits gap roles fair tagsOK allTags products positive table twoBudget cap input
  let Pure17 (p : ℕ) : Prop := ∃ k j : ℕ, p+1 = 2^k*17^j
  let Tagged (tags : List (ℕ × ℕ)) (p : ℕ) : Prop :=
    ∃ t ∈ tags, t.1 ∣ p+1 ∧ t.2 ≤ p
  classical
  let T := P \ support
  have hS := input.1
  have htp {p : ℕ} (hp : p ∈ T) : p ∈ P := (Finset.mem_sdiff.mp hp).1
  have htn {p : ℕ} (hp : p ∈ T) : p ∉ support := (Finset.mem_sdiff.mp hp).2
  have low (p : ℕ) (hp : p ∈ T) : lower < p := by
    rcases gap with base | gap
    · exact base.trans_lt (input.2 p hp)
    · exact component_gap hP (by decide : Nat.Prime 17) E hS gap p (htp hp) (htn hp)
  have hz : Nat.Prime 17 := by decide
  have hk : ∀ c : ℕ, c.Prime → c ∣ 17^e → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨close,_,uni,_,_,sq,_,_⟩ := facts hP hk E
  have restrict (p : ℕ) (hp : p ∈ T) (c : ℕ) (hc : c.Prime) (h2 : c ≠ 2)
      (h17 : c ≠ 17) (mem : c ∈ support) (hd : c ∣ p+1) : c ∈ free := by
    by_contra bad
    obtain ⟨v,hv,dv⟩ := roles c mem bad
    have eq := uni c hc h2 (by simpa using h17) p (htp hp) v (hS hv) hd dv
    exact htn hp (eq ▸ hv)
  have square (p : ℕ) (hp : p ∈ T) (c : ℕ) (hc : c ∈ free) : ¬ c*c ∣ p+1 := by
    obtain ⟨mem,h17⟩ := fair c hc
    obtain ⟨pr,h2⟩ := hP _ (hS mem)
    exact sq c pr h2 (by simpa using h17) p (htp hp)
  have small : ∃ p ∈ T, p ≤ upper := by
    by_contra! none
    let U := ∏ p ∈ support,p
    let V := ∏ p ∈ support,(p+1)
    have hu : 0 < U := Finset.prod_pos (fun p hp => (hP p (hS hp)).1.pos)
    have hkp : ∀ c : ℕ, c.Prime → c ∣ 17^e*U → c ∈ insert 17 support := by
      intro c hc dvd
      rcases hc.dvd_mul.mp dvd with h | h
      · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (hk c hc h)))
      · obtain ⟨p,hp,hd⟩ := (hc.prime.dvd_finsetProd_iff id).mp h
        have eq := (Nat.prime_dvd_prime_iff_eq hc (hP p (hS hp)).1).mp hd
        exact Finset.mem_insert.mpr (Or.inr (eq ▸ hp))
    have e' : (2^a+1)*((1+17^e)*V)*∏ p ∈ T, (p+1) = 2^(a+1)*(17^e*U)*∏ p ∈ T,p := by
      have l := Finset.prod_sdiff (f := fun p => p+1) hS
      have r := Finset.prod_sdiff (f := fun p => p) hS
      rw [← l,← r] at E
      dsimp only [V,U,T]
      simpa only [mul_assoc,mul_left_comm,mul_comm] using E
    obtain ⟨L,hL,leaf,forestLower⟩ := master_gen (fun p (hp : p ∈ T) => hP p (htp hp))
      hkp (by positivity) e' primeWeight
      (fun p hp => ⟨one_add_le_B (hP p (htp hp)).1.two_le,le_rfl⟩)
      (fun _ _ _ _ _ _ changed => (changed rfl).elim)
    have forestUpper : ∏ p ∈ L,primeWeight p ≤ tagProduct tags * smoothProduct upper := by
      have nonneg : ∀ ts : List (ℕ × ℕ), (∀ t ∈ ts, 2 ≤ t.2) → 0 ≤ tagProduct ts := by
        intro ts
        induction ts with
        | nil => simp [tagProduct]
        | cons t ts ih =>
          intro ht
          exact mul_nonneg (B_nonneg ((by decide : 1 ≤ 2).trans (ht t (by simp))))
            (ih (fun s hs => ht s (by simp [hs])))
      apply cover_product (A := Tagged tags) (B := Pure17)
        (nonneg _ (fun t ht => (tagsOK t ht).2.1))
        (fun p hp => B_nonneg (hP p (htp (hL hp))).1.pos)
      · intro p hp
        apply Or.symm
        apply (shape_class (lower := lower) (upper := upper) (limit := limit) (sieve := sieve) (free := free) (choices := choices) (multipliers := multipliers) (tags := tags) limits tagsOK allTags products positive table (hP p (htp (hL hp))).1 (low p (hL hp)) _ (square p (hL hp))).2 (none p (hL hp))
        intro c hc h2 h17 hd
        exact restrict p (hL hp) c hc h2 h17 ((Finset.mem_insert.mp (leaf p hp c hc h2 hd)).resolve_left h17) hd
      · intro Q sub hit
        apply weighted_attachment_bound _ (fun p hp => (hP _ (htp (hL (sub hp)))).1.two_le) hit
          (fun t ht => (tagsOK t ht).2.1)
        intro t ht p hp q hq
        obtain ⟨mem,h17⟩ := fair _ (tagsOK t ht).1
        obtain ⟨pr,h2⟩ := hP _ (hS mem)
        exact uni _ pr h2 (by simpa using h17) p (htp (hL (sub hp))) q (htp (hL (sub hq)))
      · intro Q sub h
        exact smooth_bound limits.1 (fun p hp => (hP _ (htp (hL (sub hp)))).1)
          (fun p hp => none _ (hL (sub hp))) h
    have ha := component_two_budget hP hS twoBudget E
    have twoB : (1+1/(2:ℚ)^a) ≤ 1+1/(2:ℚ)^twos := by
      gcongr
      norm_num
    have sevB : (1+1/(17:ℚ)^e) ≤ 1+1/(17:ℚ)^8 := by
      gcongr
      norm_num
    have vr : (0:ℚ) ≤ (V:ℚ)/(U:ℚ) := by positivity
    have ratio : (((1+17^e)*V : ℕ):ℚ) / ((17^e*U:ℕ):ℚ) =
        (1+1/(17:ℚ)^e)*((V:ℚ)/(U:ℚ)) := by
      push_cast
      field_simp
      ring
    rw [ratio] at forestLower
    have bound := mul_le_mul (mul_le_mul twoB (mul_le_mul_of_nonneg_right sevB vr)
      (by positivity) (by positivity)) forestUpper
      (Finset.prod_nonneg fun p hp => B_nonneg (hP p (htp (hL hp))).1.pos) (by positivity)
    have finish : (1+1/(2:ℚ)^twos)*((1+1/(17:ℚ)^8)*((V:ℚ)/(U:ℚ)))*
        (tagProduct tags*smoothProduct upper) < 2 := by
      simpa only [mul_div_assoc] using cap
    exact finish.not_ge (forestLower.trans bound)
  obtain ⟨p,hp,hi⟩ := small
  let r := T.min' ⟨p,hp⟩
  have hr : r ∈ T := Finset.min'_mem _ _
  have least (q : ℕ) (hq : q ∈ T) : r ≤ q := Finset.min'_le _ _ hq
  refine ⟨r,?_,hr,least⟩
  apply (shape_class (lower := lower) (upper := upper) (limit := limit) (sieve := sieve) (free := free) (choices := choices) (multipliers := multipliers) (tags := tags) limits tagsOK allTags products positive table (hP r (htp hr)).1 (low r hr) _ (square r hr)).1 ((least p hp).trans hi)
  intro c hc h2 h17 hd
  apply restrict r hr c hc h2 h17 _ hd
  have mem := close c hc h2 (by simpa using h17) r (htp hr) hd
  by_contra hn
  have h := least c (Finset.mem_sdiff.mpr ⟨mem,hn⟩)
  have d := two_mul_le hc h2 (hP r (htp hr)).1 (hP r (htp hr)).2 hd
  have := hc.two_le
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private lemma w8191 :
    let AfterPrime (P S : Finset ℕ) (r : ℕ) : Prop := r ∈ P \ S ∧ ∀ p ∈ P \ S, r ≤ p
    let KnownUpTo (P S : Finset ℕ) (r : ℕ) : Prop := S ⊆ P ∧ ∀ p ∈ P \ S, r < p
    ∀ {a e : ℕ} {P : Finset ℕ}
    (_hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_he : 8 ≤ e)
    (_E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P, p)
    (_input : KnownUpTo P ({8191,3,5,7,19,37,127,271} : Finset ℕ) 8191),
      ∃ r ∈ ({481837,487423,513841,524287,552703,556987,727123,917503,971263,1048447,1114111,1127167,1169293,1820671,1834783,1927351,2055367,2367487,2495803,2672671} : Finset ℕ), AfterPrime P ({8191,3,5,7,19,37,127,271} : Finset ℕ) r := by
  intro AfterPrime KnownUpTo a e P hP he E input
  apply next_prime_from_window (lastPrime := 8191) (support := {8191,3,5,7,19,37,127,271}) (choices := {481837,487423,513841,524287,552703,556987,727123,917503,971263,1048447,1114111,1127167,1169293,1820671,1834783,1927351,2055367,2367487,2495803,2672671})
    (lower := 472460) (upper := 2672671) (limit := 8000000)
    (twos := 33) (sieve := 38236782844585655894421514475380099002641906730)
    (free := {7,37,127,271,8191}) (multipliers := {1,7,37,127,259,271,889,1897,4699,8191,10027,32893,34417,57337,70189,240919,303067,1040257,1273429,2121469,2219761,7281799,8914003,15538327,38489509,82131157,269426563,281909647,574918099,1973367529,10430656939,73014598573})
    (tags := [(7, 4210303), (127, 4697983), (37, 8000000), (271, 8000000), (8191, 4734397)]) hP he E
  all_goals first | exact input | decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private lemma w8287 :
    let AfterPrime (P S : Finset ℕ) (r : ℕ) : Prop := r ∈ P \ S ∧ ∀ p ∈ P \ S, r ≤ p
    let KnownUpTo (P S : Finset ℕ) (r : ℕ) : Prop := S ⊆ P ∧ ∀ p ∈ P \ S, r < p
    ∀ {a e : ℕ} {P : Finset ℕ}
    (_hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_he : 8 ≤ e)
    (_E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P, p)
    (_input : KnownUpTo P ({8287,3,5,7,19,37,127,271} : Finset ℕ) 8287),
      ∃ r ∈ ({524287,552703,1114111} : Finset ℕ), AfterPrime P ({8287,3,5,7,19,37,127,271} : Finset ℕ) r := by
  intro AfterPrime KnownUpTo a e P hP he E input
  apply next_prime_from_window (lastPrime := 8287) (support := {8287,3,5,7,19,37,127,271}) (choices := {524287,552703,1114111})
    (lower := 283230) (upper := 1114111) (limit := 8000000)
    (twos := 25) (sieve := 15264297197454139704870)
    (free := {127,271,8287}) (multipliers := {1,127,271,8287,34417,1052449,2245777,285213679})
    (tags := [(127, 2495803), (271, 8000000), (8287, 8000000)]) hP he E
  all_goals first | exact input | decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private lemma w9397 :
    let AfterPrime (P S : Finset ℕ) (r : ℕ) : Prop := r ∈ P \ S ∧ ∀ p ∈ P \ S, r ≤ p
    let KnownUpTo (P S : Finset ℕ) (r : ℕ) : Prop := S ⊆ P ∧ ∀ p ∈ P \ S, r < p
    ∀ {a e : ℕ} {P : Finset ℕ}
    (_hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_he : 8 ≤ e)
    (_E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P, p)
    (_input : KnownUpTo P ({9397,3,5,7,19,37,127,271} : Finset ℕ) 9397),
      ∃ r ∈ ({60703,78607,131071} : Finset ℕ), AfterPrime P ({9397,3,5,7,19,37,127,271} : Finset ℕ) r := by
  intro AfterPrime KnownUpTo a e P hP he E input
  apply next_prime_from_window (lastPrime := 9397) (support := {9397,3,5,7,19,37,127,271}) (choices := {60703,78607,131071})
    (lower := 56232) (upper := 131071) (limit := 1000000)
    (twos := 21) (sieve := 3072569853081638910)
    (free := {7,271,9397}) (multipliers := {1,7,271,1897,9397,65779,2546587,17826109})
    (tags := [(7, 487423), (271, 1000000), (9397, 1000000)]) hP he E
  all_goals first | exact input | decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private lemma w16183 :
    let AfterPrime (P S : Finset ℕ) (r : ℕ) : Prop := r ∈ P \ S ∧ ∀ p ∈ P \ S, r ≤ p
    let KnownUpTo (P S : Finset ℕ) (r : ℕ) : Prop := S ⊆ P ∧ ∀ p ∈ P \ S, r < p
    ∀ {a e : ℕ} {P : Finset ℕ}
    (_hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_he : 8 ≤ e)
    (_E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P, p)
    (_input : KnownUpTo P ({16183,3,5,7,19,37,127,271} : Finset ℕ) 16183),
      ∃ r ∈ ({18427,34543,34687,37591} : Finset ℕ), AfterPrime P ({16183,3,5,7,19,37,127,271} : Finset ℕ) r := by
  intro AfterPrime KnownUpTo a e P hP he E input
  apply next_prime_from_window (lastPrime := 16183) (support := {16183,3,5,7,19,37,127,271}) (choices := {18427,34543,34687,37591})
    (lower := 16183) (upper := 37591) (limit := 1000000)
    (twos := 23) (sieve := 69307810826648529030225330)
    (free := {37,127,271,16183}) (multipliers := {1,37,127,271,4699,10027,16183,34417,598771,1273429,2055241,4385593,76043917,162266941,556970311,20607901507})
    (tags := [(37, 727123), (127, 552703), (271, 1000000), (16183, 1000000)]) hP he E
  all_goals first | exact input | decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private lemma w18427 :
    let AfterPrime (P S : Finset ℕ) (r : ℕ) : Prop := r ∈ P \ S ∧ ∀ p ∈ P \ S, r ≤ p
    let KnownUpTo (P S : Finset ℕ) (r : ℕ) : Prop := S ⊆ P ∧ ∀ p ∈ P \ S, r < p
    ∀ {a e : ℕ} {P : Finset ℕ}
    (_hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_he : 8 ≤ e)
    (_E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P, p)
    (_input : KnownUpTo P ({18427,3,5,7,19,37,127,271} : Finset ℕ) 18427),
      ∃ r ∈ ({28447,33151,34543,37591} : Finset ℕ), AfterPrime P ({18427,3,5,7,19,37,127,271} : Finset ℕ) r := by
  intro AfterPrime KnownUpTo a e P hP he E input
  apply next_prime_from_window (lastPrime := 18427) (support := {18427,3,5,7,19,37,127,271}) (choices := {28447,33151,34543,37591})
    (lower := 18427) (upper := 37591) (limit := 32000000)
    (twos := 22) (sieve := 1418354605956361803800070)
    (free := {7,37,127,18427}) (multipliers := {1,7,37,127,259,889,4699,18427,32893,128989,681799,2340229,4772593,16381603,86588473,606119311})
    (tags := [(7, 132607), (37, 727123), (127, 552703), (18427, 32000000)]) hP he E
  all_goals first | exact input | decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private lemma w33151 :
    let AfterPrime (P S : Finset ℕ) (r : ℕ) : Prop := r ∈ P \ S ∧ ∀ p ∈ P \ S, r ≤ p
    let KnownUpTo (P S : Finset ℕ) (r : ℕ) : Prop := S ⊆ P ∧ ∀ p ∈ P \ S, r < p
    ∀ {a e : ℕ} {P : Finset ℕ}
    (_hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_he : 8 ≤ e)
    (_E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P, p)
    (_input : KnownUpTo P ({33151,3,5,7,19,37,127,271} : Finset ℕ) 33151),
      ∃ r ∈ ({34543,34687} : Finset ℕ), AfterPrime P ({33151,3,5,7,19,37,127,271} : Finset ℕ) r := by
  intro AfterPrime KnownUpTo a e P hP he E input
  apply next_prime_from_window (lastPrime := 33151) (support := {33151,3,5,7,19,37,127,271}) (choices := {34543,34687})
    (lower := 33151) (upper := 34687) (limit := 500000)
    (twos := 27) (sieve := 45435390)
    (free := {127,271,33151}) (multipliers := {1,127,271,33151,34417,4210177,8983921,1140957967})
    (tags := [(127, 500000), (271, 500000), (33151, 66301)]) hP he E
  all_goals first | exact input | decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private lemma w37591 :
    let AfterPrime (P S : Finset ℕ) (r : ℕ) : Prop := r ∈ P \ S ∧ ∀ p ∈ P \ S, r ≤ p
    let KnownUpTo (P S : Finset ℕ) (r : ℕ) : Prop := S ⊆ P ∧ ∀ p ∈ P \ S, r < p
    ∀ {a e : ℕ} {P : Finset ℕ}
    (_hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_he : 8 ≤ e)
    (_E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P, p)
    (_input : KnownUpTo P ({37591,3,5,7,19,37,127,271} : Finset ℕ) 37591),
      ∃ r ∈ ({60703} : Finset ℕ), AfterPrime P ({37591,3,5,7,19,37,127,271} : Finset ℕ) r := by
  intro AfterPrime KnownUpTo a e P hP he E input
  apply next_prime_from_window (lastPrime := 37591) (support := {37591,3,5,7,19,37,127,271}) (choices := {60703})
    (lower := 37591) (upper := 60703) (limit := 250000)
    (twos := 23) (sieve := 8781630)
    (free := {7,271,37591}) (multipliers := {1,7,271,1897,37591,263137,10187161,71310127})
    (tags := [(7, 250000), (271, 250000), (37591, 75181)]) hP he E
  all_goals first | exact input | decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private lemma w37591_60703 :
    let AfterPrime (P S : Finset ℕ) (r : ℕ) : Prop := r ∈ P \ S ∧ ∀ p ∈ P \ S, r ≤ p
    let KnownUpTo (P S : Finset ℕ) (r : ℕ) : Prop := S ⊆ P ∧ ∀ p ∈ P \ S, r < p
    ∀ {a e : ℕ} {P : Finset ℕ}
    (_hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_he : 8 ≤ e)
    (_E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P, p)
    (_input : KnownUpTo P ({60703,37591,3,5,7,19,37,127,271} : Finset ℕ) 60703),
      ∃ r ∈ (∅ : Finset ℕ), AfterPrime P ({60703,37591,3,5,7,19,37,127,271} : Finset ℕ) r := by
  intro AfterPrime KnownUpTo a e P hP he E input
  apply next_prime_from_window (lastPrime := 60703) (support := {60703,37591,3,5,7,19,37,127,271}) (choices := ∅)
    (lower := 60703) (upper := 60703) (limit := 500000)
    (twos := 28) (sieve := 2715)
    (free := {37591,60703}) (multipliers := {1,37591,60703,2281886473})
    (tags := [(37591, 75181), (60703, 500000)]) hP he E
  all_goals first | exact input | decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private lemma w34687 :
    let AfterPrime (P S : Finset ℕ) (r : ℕ) : Prop := r ∈ P \ S ∧ ∀ p ∈ P \ S, r ≤ p
    let KnownUpTo (P S : Finset ℕ) (r : ℕ) : Prop := S ⊆ P ∧ ∀ p ∈ P \ S, r < p
    ∀ {a e : ℕ} {P : Finset ℕ}
    (_hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_he : 8 ≤ e)
    (_E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P, p)
    (_input : KnownUpTo P ({34687,3,5,7,19,37,127,271} : Finset ℕ) 34687),
      ∃ r ∈ ({37591} : Finset ℕ), AfterPrime P ({34687,3,5,7,19,37,127,271} : Finset ℕ) r := by
  intro AfterPrime KnownUpTo a e P hP he E input
  apply next_prime_from_window (lastPrime := 34687) (support := {34687,3,5,7,19,37,127,271}) (choices := {37591})
    (lower := 34687) (upper := 37591) (limit := 250000)
    (twos := 27) (sieve := 1288078560598830)
    (free := {7,37,127,34687}) (multipliers := {1,7,37,127,259,889,4699,32893,34687,242809,1283419,4405249,8983933,30836743,162994213,1140959491})
    (tags := [(7, 132607), (37, 250000), (127, 250000), (34687, 250000)]) hP he E
  all_goals first | exact input | decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private lemma w34687_37591 :
    let AfterPrime (P S : Finset ℕ) (r : ℕ) : Prop := r ∈ P \ S ∧ ∀ p ∈ P \ S, r ≤ p
    let KnownUpTo (P S : Finset ℕ) (r : ℕ) : Prop := S ⊆ P ∧ ∀ p ∈ P \ S, r < p
    ∀ {a e : ℕ} {P : Finset ℕ}
    (_hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_he : 8 ≤ e)
    (_E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P, p)
    (_input : KnownUpTo P ({37591,34687,3,5,7,19,37,127,271} : Finset ℕ) 37591),
      ∃ r ∈ ({75181} : Finset ℕ), AfterPrime P ({37591,34687,3,5,7,19,37,127,271} : Finset ℕ) r := by
  intro AfterPrime KnownUpTo a e P hP he E input
  apply next_prime_from_window (lastPrime := 37591) (support := {37591,34687,3,5,7,19,37,127,271}) (choices := {75181})
    (lower := 37591) (upper := 75181) (limit := 500000)
    (twos := 30) (sieve := 51003578010)
    (free := {7,34687,37591}) (multipliers := {1,7,34687,37591,242809,263137,1303919017,9127433119})
    (tags := [(7, 487423), (34687, 500000), (37591, 500000)]) hP he E
  all_goals first | exact input | decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private lemma w34687_37591_75181 :
    let AfterPrime (P S : Finset ℕ) (r : ℕ) : Prop := r ∈ P \ S ∧ ∀ p ∈ P \ S, r ≤ p
    let KnownUpTo (P S : Finset ℕ) (r : ℕ) : Prop := S ⊆ P ∧ ∀ p ∈ P \ S, r < p
    ∀ {a e : ℕ} {P : Finset ℕ}
    (_hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_he : 8 ≤ e)
    (_E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P, p)
    (_input : KnownUpTo P ({75181,37591,34687,3,5,7,19,37,127,271} : Finset ℕ) 75181),
      ∃ r ∈ (∅ : Finset ℕ), AfterPrime P ({75181,37591,34687,3,5,7,19,37,127,271} : Finset ℕ) r := by
  intro AfterPrime KnownUpTo a e P hP he E input
  apply next_prime_from_window (lastPrime := 75181) (support := {75181,37591,34687,3,5,7,19,37,127,271}) (choices := ∅)
    (lower := 75181) (upper := 75181) (limit := 2000000)
    (twos := 31) (sieve := 87292590)
    (free := {7,34687,75181}) (multipliers := {1,7,34687,75181,242809,526267,2607803347,18254623429})
    (tags := [(7, 487423), (34687, 2000000), (75181, 2000000)]) hP he E
  all_goals first | exact input | decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private lemma w34543 :
    let AfterPrime (P S : Finset ℕ) (r : ℕ) : Prop := r ∈ P \ S ∧ ∀ p ∈ P \ S, r ≤ p
    let KnownUpTo (P S : Finset ℕ) (r : ℕ) : Prop := S ⊆ P ∧ ∀ p ∈ P \ S, r < p
    ∀ {a e : ℕ} {P : Finset ℕ}
    (_hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_he : 8 ≤ e)
    (_E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P, p)
    (_input : KnownUpTo P ({34543,3,5,7,19,37,127,271} : Finset ℕ) 34543),
      ∃ r ∈ ({34687} : Finset ℕ), AfterPrime P ({34543,3,5,7,19,37,127,271} : Finset ℕ) r := by
  intro AfterPrime KnownUpTo a e P hP he E input
  apply next_prime_from_window (lastPrime := 34543) (support := {34543,3,5,7,19,37,127,271}) (choices := {34687})
    (lower := 34543) (upper := 34687) (limit := 1000000)
    (twos := 24) (sieve := 779584824017969970)
    (free := {7,37,271,34543}) (multipliers := {1,7,37,259,271,1897,10027,34543,70189,241801,1278091,8946637,9361153,65528071,346362661,2424538627})
    (tags := [(7, 60703), (37, 727123), (271, 1000000), (34543, 276343)]) hP he E
  all_goals first | exact input | decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private lemma w34543_34687 :
    let AfterPrime (P S : Finset ℕ) (r : ℕ) : Prop := r ∈ P \ S ∧ ∀ p ∈ P \ S, r ≤ p
    let KnownUpTo (P S : Finset ℕ) (r : ℕ) : Prop := S ⊆ P ∧ ∀ p ∈ P \ S, r < p
    ∀ {a e : ℕ} {P : Finset ℕ}
    (_hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_he : 8 ≤ e)
    (_E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P, p)
    (_input : KnownUpTo P ({34687,34543,3,5,7,19,37,127,271} : Finset ℕ) 34687),
      ∃ r ∈ ({78607} : Finset ℕ), AfterPrime P ({34687,34543,3,5,7,19,37,127,271} : Finset ℕ) r := by
  intro AfterPrime KnownUpTo a e P hP he E input
  apply next_prime_from_window (lastPrime := 34687) (support := {34687,34543,3,5,7,19,37,127,271}) (choices := {78607})
    (lower := 34687) (upper := 78607) (limit := 250000)
    (twos := 31) (sieve := 28419334690890)
    (free := {7,37,34543,34687}) (multipliers := {1,7,37,259,34543,34687,241801,242809,1278091,1283419,8946637,8983933,1198193041,8387351287,44333142517,310331997619})
    (tags := [(7, 132607), (37, 250000), (34543, 250000), (34687, 250000)]) hP he E
  all_goals first | exact input | decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private lemma w34543_34687_78607 :
    let AfterPrime (P S : Finset ℕ) (r : ℕ) : Prop := r ∈ P \ S ∧ ∀ p ∈ P \ S, r ≤ p
    let KnownUpTo (P S : Finset ℕ) (r : ℕ) : Prop := S ⊆ P ∧ ∀ p ∈ P \ S, r < p
    ∀ {a e : ℕ} {P : Finset ℕ}
    (_hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_he : 8 ≤ e)
    (_E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P, p)
    (_input : KnownUpTo P ({78607,34687,34543,3,5,7,19,37,127,271} : Finset ℕ) 78607),
      ∃ r ∈ (∅ : Finset ℕ), AfterPrime P ({78607,34687,34543,3,5,7,19,37,127,271} : Finset ℕ) r := by
  intro AfterPrime KnownUpTo a e P hP he E input
  apply next_prime_from_window (lastPrime := 78607) (support := {78607,34687,34543,3,5,7,19,37,127,271}) (choices := ∅)
    (lower := 78607) (upper := 78607) (limit := 1000000)
    (twos := 35) (sieve := 29738310)
    (free := {7,37,34543,34687,78607}) (multipliers := {1,7,37,259,34543,34687,78607,241801,242809,550249,1278091,1283419,2908459,8946637,8983933,20359213,1198193041,2715321601,2726641009,8387351287,19007251207,19086487063,44333142517,100466899237,100885717333,310331997619,703268294659,706200021331,94186360373887,659304522617209,3484895333833819,24394267336836733})
    (tags := [(7, 132607), (37, 727123), (34543, 276343), (34687, 1000000), (78607, 1000000)]) hP he E
  all_goals first | exact input | decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private lemma w28447 :
    let AfterPrime (P S : Finset ℕ) (r : ℕ) : Prop := r ∈ P \ S ∧ ∀ p ∈ P \ S, r ≤ p
    let KnownUpTo (P S : Finset ℕ) (r : ℕ) : Prop := S ⊆ P ∧ ∀ p ∈ P \ S, r < p
    ∀ {a e : ℕ} {P : Finset ℕ}
    (_hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_he : 8 ≤ e)
    (_E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P, p)
    (_input : KnownUpTo P ({28447,3,5,7,19,37,127,271} : Finset ℕ) 28447),
      ∃ r ∈ ({34687} : Finset ℕ), AfterPrime P ({28447,3,5,7,19,37,127,271} : Finset ℕ) r := by
  intro AfterPrime KnownUpTo a e P hP he E input
  apply next_prime_from_window (lastPrime := 28447) (support := {28447,3,5,7,19,37,127,271}) (choices := {34687})
    (lower := 28447) (upper := 34687) (limit := 1000000)
    (twos := 25) (sieve := 779584824017969970)
    (free := {37,271,28447}) (multipliers := {1,37,271,10027,28447,1052539,7709137,285238069})
    (tags := [(37, 727123), (271, 1000000), (28447, 56893)]) hP he E
  all_goals first | exact input | decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private lemma w28447_34687 :
    let AfterPrime (P S : Finset ℕ) (r : ℕ) : Prop := r ∈ P \ S ∧ ∀ p ∈ P \ S, r ≤ p
    let KnownUpTo (P S : Finset ℕ) (r : ℕ) : Prop := S ⊆ P ∧ ∀ p ∈ P \ S, r < p
    ∀ {a e : ℕ} {P : Finset ℕ}
    (_hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_he : 8 ≤ e)
    (_E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P, p)
    (_input : KnownUpTo P ({34687,28447,3,5,7,19,37,127,271} : Finset ℕ) 34687),
      ∃ r ∈ ({56893} : Finset ℕ), AfterPrime P ({34687,28447,3,5,7,19,37,127,271} : Finset ℕ) r := by
  intro AfterPrime KnownUpTo a e P hP he E input
  apply next_prime_from_window (lastPrime := 34687) (support := {34687,28447,3,5,7,19,37,127,271}) (choices := {56893})
    (lower := 34687) (upper := 56893) (limit := 500000)
    (twos := 32) (sieve := 52182237390)
    (free := {37,28447,34687}) (multipliers := {1,37,28447,34687,1052539,1283419,986741089,36509420293})
    (tags := [(37, 500000), (28447, 500000), (34687, 500000)]) hP he E
  all_goals first | exact input | decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private lemma w28447_34687_56893 :
    let AfterPrime (P S : Finset ℕ) (r : ℕ) : Prop := r ∈ P \ S ∧ ∀ p ∈ P \ S, r ≤ p
    let KnownUpTo (P S : Finset ℕ) (r : ℕ) : Prop := S ⊆ P ∧ ∀ p ∈ P \ S, r < p
    ∀ {a e : ℕ} {P : Finset ℕ}
    (_hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_he : 8 ≤ e)
    (_E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P, p)
    (_input : KnownUpTo P ({56893,34687,28447,3,5,7,19,37,127,271} : Finset ℕ) 56893),
      ∃ r ∈ ({78607} : Finset ℕ), AfterPrime P ({56893,34687,28447,3,5,7,19,37,127,271} : Finset ℕ) r := by
  intro AfterPrime KnownUpTo a e P hP he E input
  apply next_prime_from_window (lastPrime := 56893) (support := {56893,34687,28447,3,5,7,19,37,127,271}) (choices := {78607})
    (lower := 56893) (upper := 78607) (limit := 500000)
    (twos := 33) (sieve := 1710254456430)
    (free := {37,34687,56893}) (multipliers := {1,37,34687,56893,1283419,2105041,1973447491,73017557167})
    (tags := [(37, 500000), (34687, 500000), (56893, 500000)]) hP he E
  all_goals first | exact input | decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private lemma w28447_34687_56893_78607 :
    let AfterPrime (P S : Finset ℕ) (r : ℕ) : Prop := r ∈ P \ S ∧ ∀ p ∈ P \ S, r ≤ p
    let KnownUpTo (P S : Finset ℕ) (r : ℕ) : Prop := S ⊆ P ∧ ∀ p ∈ P \ S, r < p
    ∀ {a e : ℕ} {P : Finset ℕ}
    (_hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_he : 8 ≤ e)
    (_E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P, p)
    (_input : KnownUpTo P ({78607,56893,34687,28447,3,5,7,19,37,127,271} : Finset ℕ) 78607),
      ∃ r ∈ (∅ : Finset ℕ), AfterPrime P ({78607,56893,34687,28447,3,5,7,19,37,127,271} : Finset ℕ) r := by
  intro AfterPrime KnownUpTo a e P hP he E input
  apply next_prime_from_window (lastPrime := 78607) (support := {78607,56893,34687,28447,3,5,7,19,37,127,271}) (choices := ∅)
    (lower := 78607) (upper := 78607) (limit := 2000000)
    (twos := 37) (sieve := 386598030)
    (free := {37,34687,56893,78607}) (multipliers := {1,37,34687,56893,78607,1283419,2105041,2908459,1973447491,2726641009,4472188051,73017557167,100885717333,165470957887,155126786925037,5739691116226369})
    (tags := [(37, 727123), (34687, 2000000), (56893, 2000000), (78607, 2000000)]) hP he E
  all_goals first | exact input | decide +kernel


set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem classify_next_two :
    let AfterPrime (P S : Finset ℕ) (r : ℕ) : Prop := r ∈ P \ S ∧ ∀ p ∈ P \ S, r ≤ p
    let firstSupport : Finset ℕ := {3,5,7,19,37,127,271}
    let secondPrimeCandidates (r : ℕ) : Finset ℕ :=
      ((match r with
          | 8191 => {481837,487423,513841,524287,552703,556987,727123,917503,971263,1048447,1114111,1127167,1169293,1820671,1834783,1927351,2055367,2367487,2495803,2672671}
          | 8287 => {524287,552703,1114111}
          | 9397 => {60703,78607,131071}
          | 16183 => {18427,34543,34687,37591}
          | 18427 => {28447,33151,34543,37591}
          | 33151 => {34543,34687}
          | _ => ∅) : Finset ℕ)
    ∀ {a e r : ℕ} {P : Finset ℕ}
    (_hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (_he : 8 ≤ e)
    (_E : (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P, p)
    (_sub : firstSupport ⊆ P) (_hr : r ∈ ({8191,8287,9397,16183,18427,28447,33151,34543,34687,37591} : Finset ℕ))
    (_root : AfterPrime P firstSupport r),
      r ∈ ({8191,8287,9397,16183,18427,33151} : Finset ℕ) ∧
      ∃ s ∈ secondPrimeCandidates r, AfterPrime P (insert r firstSupport) s := by
  intro AfterPrime firstSupport secondPrimeCandidates a e r P hP he E sub hr root
  have initial := insert_least sub root
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, w8191 hP he E initial⟩
  · exact ⟨by decide, w8287 hP he E initial⟩
  · exact ⟨by decide, w9397 hP he E initial⟩
  · exact ⟨by decide, w16183 hP he E initial⟩
  · exact ⟨by decide, w18427 hP he E initial⟩
  · obtain ⟨q,hq,following⟩ := w28447 hP he E initial
    obtain rfl : q = 34687 := Finset.mem_singleton.mp hq
    have state := insert_least initial.1 following
    obtain ⟨q,hq,following⟩ := w28447_34687 hP he E state
    obtain rfl : q = 56893 := Finset.mem_singleton.mp hq
    have state := insert_least state.1 following
    obtain ⟨q,hq,following⟩ := w28447_34687_56893 hP he E state
    obtain rfl : q = 78607 := Finset.mem_singleton.mp hq
    have state := insert_least state.1 following
    obtain ⟨q,hq,following⟩ := w28447_34687_56893_78607 hP he E state
    exact (Finset.notMem_empty q hq).elim
  · exact ⟨by decide, w33151 hP he E initial⟩
  · obtain ⟨q,hq,following⟩ := w34543 hP he E initial
    obtain rfl : q = 34687 := Finset.mem_singleton.mp hq
    have state := insert_least initial.1 following
    obtain ⟨q,hq,following⟩ := w34543_34687 hP he E state
    obtain rfl : q = 78607 := Finset.mem_singleton.mp hq
    have state := insert_least state.1 following
    obtain ⟨q,hq,following⟩ := w34543_34687_78607 hP he E state
    exact (Finset.notMem_empty q hq).elim
  · obtain ⟨q,hq,following⟩ := w34687 hP he E initial
    obtain rfl : q = 37591 := Finset.mem_singleton.mp hq
    have state := insert_least initial.1 following
    obtain ⟨q,hq,following⟩ := w34687_37591 hP he E state
    obtain rfl : q = 75181 := Finset.mem_singleton.mp hq
    have state := insert_least state.1 following
    obtain ⟨q,hq,following⟩ := w34687_37591_75181 hP he E state
    exact (Finset.notMem_empty q hq).elim
  · obtain ⟨q,hq,following⟩ := w37591 hP he E initial
    obtain rfl : q = 60703 := Finset.mem_singleton.mp hq
    have state := insert_least initial.1 following
    obtain ⟨q,hq,following⟩ := w37591_60703 hP he E state
    exact (Finset.notMem_empty q hq).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
/-- In the repeated-17 branch, the first two primes beyond the forced support
belong to just 36 ordered pairs. Neither exceptional exponent is bounded above. -/
theorem first_two_extra_primes :
    let secondPrimeCandidates (r : ℕ) : Finset ℕ :=
      ((match r with
          | 8191 => {481837,487423,513841,524287,552703,556987,727123,917503,971263,1048447,1114111,1127167,1169293,1820671,1834783,1927351,2055367,2367487,2495803,2672671}
          | 8287 => {524287,552703,1114111}
          | 9397 => {60703,78607,131071}
          | 16183 => {18427,34543,34687,37591}
          | 18427 => {28447,33151,34543,37591}
          | 33151 => {34543,34687}
          | _ => ∅) : Finset ℕ)
    ∀ {n : ℕ} (_h : Erdos1052.IsUnitaryPerfect n)
    (_hrep : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (_h37n : 37 ∣ n) (_h127n : 127 ∣ n) (_h271n : 271 ∣ n),
      ∃ r ∈ ({8191,8287,9397,16183,18427,33151} : Finset ℕ), ∃ s ∈ secondPrimeCandidates r,
      r ∈ n.primeFactors ∧ s ∈ n.primeFactors ∧ r < s ∧
      (∀ p ∈ n.primeFactors, p ∉ ({2,17,3,5,7,19,37,127,271} : Finset ℕ) → r ≤ p) ∧
      (∀ p ∈ n.primeFactors, p ∉ ({2,17,3,5,7,19,37,127,271} : Finset ℕ) → p ≠ r → s ≤ p) := by
  intro secondPrimeCandidates n h hrep h37n h127n h271n
  let AfterPrime (P S : Finset ℕ) (r : ℕ) : Prop := r ∈ P \ S ∧ ∀ p ∈ P \ S, r ≤ p
  let firstSupport : Finset ℕ := {3,5,7,19,37,127,271}
  classical
  have hz : Nat.Prime 17 := by decide
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated h.2.ne' hrep
  obtain ⟨hP,E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨hz,hzn,h.2.ne'⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({17} : Finset ℕ))
  have mem (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h17 : p ≠ 17) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.ne'⟩⟩,
      by simpa using h17⟩
  have hk : ∀ c : ℕ, c.Prime → c ∣ 17^n.factorization 17 → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨close,_,uni,_,_,_,from17,spent⟩ := facts hP hk E
  have h37 := mem 37 (by decide) (by decide) (by decide) h37n
  have h127 := mem 127 (by decide) (by decide) (by decide) h127n
  have h271 := mem 271 (by decide) (by decide) (by decide) h271n
  have h19 : 19 ∈ P := close 19 (by decide) (by decide) (by decide) 37 h37 (by decide)
  have h5 : 5 ∈ P := close 5 (by decide) (by decide) (by decide) 19 h19 (by decide)
  have h3 : 3 ∈ P := close 3 (by decide) (by decide) (by decide) 5 h5 (by decide)
  have he2 := (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hrep 17).mpr rfl).2.2
  have he : 4 ≤ n.factorization 17 := by
    by_contra! low
    rcases (show n.factorization 17 = 2 ∨ n.factorization 17 = 3 by omega) with k | k
    · exact spent 5 (by decide) (by decide) (by decide) (by rw [k]; decide) 19 h19 (by decide)
    · exact spent 3 (by decide) (by decide) (by decide) (by rw [k]; decide) 5 h5 (by decide)
  have he5 : 5 ≤ n.factorization 17 := by
    by_contra! low
    have eq : n.factorization 17 = 4 := by omega
    have hm := from17 41761 (by norm_num) (by decide) (by decide) (by rw [eq]; decide +kernel)
    have collision := uni 19 (by decide) (by decide) (by decide) 37 h37 41761 hm (by decide) (by decide)
    omega
  have ha : 11 ≤ padicValNat 2 n := component_two_budget (S := {127,271}) hP (by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact h127
    · obtain rfl := Finset.mem_singleton.mp hp
      exact h271) (by decide +kernel) E
  have h7 : 7 ∈ P := seven_mem hP E ha he
  have sub : firstSupport ⊆ P := by
    intro p hp
    simp only [firstSupport,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

  have he8 : 8 ≤ n.factorization 17 := by
    by_contra! low
    rcases (show n.factorization 17 = 5 ∨ n.factorization 17 = 6 ∨ n.factorization 17 = 7 by omega) with eq | eq | eq
    · exact spent 3 (by decide) (by decide) (by decide) (by rw [eq]; decide +kernel) 5 h5 (by decide)
    · exact spent 5 (by decide) (by decide) (by decide) (by rw [eq]; decide +kernel) 19 h19 (by decide)
    · exact spent 3 (by decide) (by decide) (by decide) (by rw [eq]; decide +kernel) 5 h5 (by decide)

  obtain ⟨r,hr,hm,least,_⟩ := ten_prime_window h hrep h37n h127n h271n
  have inN {q : ℕ} (hq : q ∈ P) : q ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1
  have outside (p : ℕ) (hp : p ∈ n.primeFactors) (hn : p ∉ insert 2 (insert 17 firstSupport)) :
      p ∈ P \ firstSupport := by
    simp only [Finset.mem_insert,not_or] at hn
    have hm := Nat.mem_primeFactors.mp hp
    exact Finset.mem_sdiff.mpr ⟨mem _ hm.1 hn.1 hn.2.1 hm.2.1,hn.2.2⟩
  have ht : ∀ x ∈ ({8191,8287,9397,16183,18427,28447,33151,34543,34687,37591} : Finset ℕ), x ∉ insert 2 (insert 17 firstSupport) := by decide
  have root : AfterPrime P firstSupport r := by
    refine ⟨outside r hm (ht r hr),?_⟩
    intro p hp
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hp
    have ne2 := (hP p h1).2
    have ne17 := (Finset.mem_filter.mp h1).2
    apply least p (inN h1)
    change p ∉ insert 2 (insert 17 firstSupport)
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
      And.intro ne2 (And.intro (fun heq => ne17 (Finset.mem_singleton.mpr heq)) h2)
  obtain ⟨hr',s,hs,hsPrime⟩ := classify_next_two hP he8 E sub hr root
  obtain ⟨memS,outS⟩ := Finset.mem_sdiff.mp hsPrime.1
  obtain ⟨ne,notCore⟩ : s ≠ r ∧ s ∉ firstSupport := by
    exact ⟨fun eq => outS (Finset.mem_insert.mpr (Or.inl eq)), fun hc => outS (Finset.mem_insert_of_mem hc)⟩
  have le := root.2 s (Finset.mem_sdiff.mpr ⟨memS,notCore⟩)
  refine ⟨r,hr',s,hs,hm,inN memS,by omega,least,?_⟩
  intro p hp hn diff
  obtain ⟨memP,hcore⟩ := Finset.mem_sdiff.mp (outside p hp hn)
  exact hsPrime.2 p (Finset.mem_sdiff.mpr ⟨memP,fun hin => (Finset.mem_insert.mp hin).elim diff hcore⟩)

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 5 ∣ n → ¬ 13 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 139 ≤ p ∧ 7 ∣ p + 1) →
    19 ∣ n → ¬ 31 ∣ n →
    37 ∣ n → ¬67 ∣ n → ¬151 ∣ n →
    (∀ p ∈ n.primeFactors, p ∉ ({2,17,3,5,7,19,37} : Finset ℕ) → 85 < p) →
    (¬ 127 ∣ n ∨ ¬ 271 ∣ n) →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 5 ∣ n → ¬ 13 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 139 ≤ p ∧ 7 ∣ p + 1) →
    19 ∣ n → ¬ 31 ∣ n →
    37 ∣ n → ¬67 ∣ n → ¬151 ∣ n →
    (∀ p ∈ n.primeFactors, p ∉ ({2,17,3,5,7,19,37} : Finset ℕ) → 85 < p) →
    127 ∣ n → 271 ∣ n →
    (∃ r ∈ ({8191,8287,9397} : Finset ℕ), ∃ s ∈ ((match r with
      | 8191 => {481837,487423,513841,524287,552703,556987,727123,917503,971263,1048447,1114111,1127167,1169293,1820671,1834783,1927351,2055367,2367487,2495803,2672671}
      | 8287 => {524287,552703,1114111}
      | 9397 => {60703,78607,131071}
      | 16183 => {18427,34543,34687,37591}
      | 18427 => {28447,33151,34543,37591}
      | 33151 => {34543,34687}
      | _ => ∅) : Finset ℕ),
      r ∈ n.primeFactors ∧ s ∈ n.primeFactors ∧ r < s ∧
      (∀ p ∈ n.primeFactors, p ∉ ({2,17,3,5,7,19,37,127,271} : Finset ℕ) → r ≤ p) ∧
      (∀ p ∈ n.primeFactors, p ∉ ({2,17,3,5,7,19,37,127,271} : Finset ℕ) → p ≠ r → s ≤ p)) →
    padicValNat 2 n ≤ A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 5 ∣ n → ¬ 13 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 139 ≤ p ∧ 7 ∣ p + 1) →
    19 ∣ n → ¬ 31 ∣ n →
    37 ∣ n → ¬67 ∣ n → ¬151 ∣ n →
    (∀ p ∈ n.primeFactors, p ∉ ({2,17,3,5,7,19,37} : Finset ℕ) → 85 < p) →
    127 ∣ n → 271 ∣ n →
    (∃ r ∈ ({16183,18427,33151} : Finset ℕ), ∃ s ∈ ((match r with
      | 8191 => {481837,487423,513841,524287,552703,556987,727123,917503,971263,1048447,1114111,1127167,1169293,1820671,1834783,1927351,2055367,2367487,2495803,2672671}
      | 8287 => {524287,552703,1114111}
      | 9397 => {60703,78607,131071}
      | 16183 => {18427,34543,34687,37591}
      | 18427 => {28447,33151,34543,37591}
      | 33151 => {34543,34687}
      | _ => ∅) : Finset ℕ),
      r ∈ n.primeFactors ∧ s ∈ n.primeFactors ∧ r < s ∧
      (∀ p ∈ n.primeFactors, p ∉ ({2,17,3,5,7,19,37,127,271} : Finset ℕ) → r ≤ p) ∧
      (∀ p ∈ n.primeFactors, p ∉ ({2,17,3,5,7,19,37,127,271} : Finset ℕ) → p ≠ r → s ≤ p)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H3_R1_H2_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n h hrep he ha cop h7 h5 h13 supplier h19 h31 h37 h67 h151 gap _wide _previous
  by_cases yes : 127 ∣ n ∧ 271 ∣ n
  · obtain ⟨r,hr,s,hs,rn,sn,lt,first,second⟩ := first_two_extra_primes h hrep h37 yes.1 yes.2
    have split : ∀ t ∈ ({8191,8287,9397,16183,18427,33151} : Finset ℕ),
        t ∈ ({8191,8287,9397} : Finset ℕ) ∨ t ∈ ({16183,18427,33151} : Finset ℕ) := by decide
    rcases split r hr with low | high
    · have bound := hB n h hrep he ha cop h7 h5 h13 supplier h19 h31 h37 h67 h151 gap yes.1 yes.2
        ⟨r,low,s,hs,rn,sn,lt,first,second⟩
      exact bound.trans ((le_max_left B C).trans (le_max_right A (max B C)))
    · have bound := hC n h hrep he ha cop h7 h5 h13 supplier h19 h31 h37 h67 h151 gap yes.1 yes.2
        ⟨r,high,s,hs,rn,sn,lt,first,second⟩
      exact bound.trans ((le_max_right B C).trans (le_max_right A (max B C)))
  · exact (hA n h hrep he ha cop h7 h5 h13 supplier h19 h31 h37 h67 h151 gap (not_and_or.mp yes)).trans (le_max_left A _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H3_R1_H2_R1_H1_R1
