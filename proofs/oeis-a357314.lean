import OMAStatements.S_oeis_a357314

namespace OMA.S_oeis_a357314.Proof
open List

private def Period (w : List ℕ) (h : ℕ) := w.drop h=w.take (w.length-h)

private theorem period_iff {w : List ℕ} {h : ℕ} : Period w h ↔ w.HasPeriod h := by
  constructor
  · intro he
    have hd : w.drop h <+: w := (List.prefix_iff_eq_take).2 (by simpa [Period] using he)
    unfold List.HasPeriod
    have := (List.prefix_append_right_inj (w.take h)).2 hd
    simpa using this
  · intro hp
    simpa [Period] using (List.prefix_iff_eq_take.1 (hp.drop_prefix h))

/-- The digits appended to a word by a palindromic extension of length at
most that of the word are forced by its prefix. -/
private theorem extension {w v : List ℕ} (hw : w.reverse=w) (hl : v.length ≤ w.length) :
    (w++v).reverse=w++v ↔ v=(w.take v.length).reverse ∧ Period w v.length := by
  have hvlen : (w.take v.length).length=v.length := by simp [hl]
  have hrev : (w.take v.length).reverse=w.drop (w.length-v.length) := by rw [List.reverse_take,hw]
  have hmid : (w.drop v.length).reverse=w.take (w.length-v.length) := by rw [List.reverse_drop,hw]
  constructor
  · intro hh
    have hh' : v.reverse++w=w++v := by simpa [hw] using hh
    have htake := congrArg (List.take v.length) hh'
    have hv : v.reverse=w.take v.length := by
      simpa [List.take_append_of_le_length,hl] using htake
    have hrest := congrArg (List.drop v.length) hh'
    have hper : w.drop v.length <+: w := by
      refine ⟨v,?_⟩
      simpa [List.drop_append_of_le_length,hl] using hrest.symm
    exact ⟨by rw [← hv,List.reverse_reverse],by simpa [Period] using List.prefix_iff_eq_take.1 hper⟩
  · rintro ⟨hv,hp⟩
    have hm : (w.drop v.length).reverse=w.drop v.length := hmid.trans hp.symm
    have hw' : w++v = w.take v.length ++ w.drop v.length ++ (w.take v.length).reverse := by
      rw [List.take_append_drop,← hv]
    rw [hw']
    simp only [List.reverse_append,List.reverse_reverse,hm,List.append_assoc]

private def cont (w : List ℕ) (h : ℕ) := Nat.ofDigits 10 (w.take h)

private theorem digits_cont {w : List ℕ} (hw : ∀ x ∈ w, 0 < x ∧ x < 10) (h : ℕ) :
    dstr (cont w h)=(w.take h).reverse := by
  unfold dstr cont
  rw [Nat.digits_ofDigits 10 (by decide) _ (fun x hx => (hw x (List.mem_of_mem_take hx)).2)]
  intro hne
  exact (hw _ (List.mem_of_mem_take (List.getLast_mem hne))).1.ne'

private theorem len_cont {w : List ℕ} (hw : ∀ x ∈ w, 0 < x ∧ x < 10) {h : ℕ} (hle : h ≤ w.length) :
    (dstr (cont w h)).length=h := by rw [digits_cont hw,List.length_reverse,List.length_take,min_eq_left hle]

private theorem dstr_inj {x y : ℕ} (h : dstr x=dstr y) : x=y := by
  have hh := congrArg List.reverse h
  simp [dstr] at hh
  exact hh

private theorem len_mono {x y : ℕ} (h : x ≤ y) : (dstr x).length ≤ (dstr y).length := by
  simpa [dstr] using Nat.le_length_digits_le 10 x y h

private theorem lt_of_len {x y : ℕ} (h : (dstr x).length < (dstr y).length) : x < y :=
  lt_of_not_ge (fun hh => h.not_ge (len_mono hh))

/-- The three smallest strictly positive periods of the current cumulative palindrome. -/
private structure Front (l : List ℕ) (d e f : ℕ) : Prop where
  pal : (concat l).reverse=concat l
  valid : ∀ x ∈ concat l, 0 < x ∧ x < 10
  last : dstr (l.getLastD 0)=((concat l).take d).reverse
  ld : 0 < d
  de : d < e
  ef : e < f
  fs : f ≤ (concat l).length
  short : f < 2*d
  periods : ∀ p, 0 < p → p ≤ f → (Period (concat l) p ↔ p=d ∨ p=e ∨ p=f)

private theorem concat_snoc (l : List ℕ) (v : ℕ) : concat (l++[v])=concat l++dstr v := by
  simp [concat]

private theorem admissible_cont {l : List ℕ} {d e f : ℕ} (st : Front l d e f)
    {h : ℕ} (hd : d < h) (hf : h ≤ f) (hp : Period (concat l) h) :
    Admissible l (cont (concat l) h) := by
  let w := concat l
  have hds : d ≤ w.length := st.de.le.trans (st.ef.le.trans st.fs)
  have hhs : h ≤ w.length := hf.trans st.fs
  have hl : (dstr (cont w h)).length=h := len_cont st.valid hhs
  constructor
  · apply lt_of_len
    rw [st.last,hl]
    rw [List.length_reverse,List.length_take,min_eq_left hds]; exact hd
  · rw [concat_snoc]
    apply (extension st.pal (v:=dstr (cont w h)) (hl.le.trans hhs)).2
    rw [hl]
    exact ⟨digits_cont st.valid h,hp⟩

private theorem second_cont {l : List ℕ} {d e f : ℕ} (st : Front l d e f) :
    Nat.nth (Admissible l) 1 = cont (concat l) f := by
  classical
  let w := concat l
  let b := cont w e
  let c := cont w f
  have ld := st.ld
  have de := st.de
  have ef := st.ef
  have hs := st.fs
  have hd : d ≤ w.length := de.le.trans (ef.le.trans hs)
  have he : e ≤ w.length := ef.le.trans hs
  have hlen (h : ℕ) (hh : h ≤ w.length) : (dstr (cont w h)).length=h := len_cont st.valid hh
  have hlast : (dstr (l.getLastD 0)).length=d := by rw [st.last,List.length_reverse,List.length_take,min_eq_left hd]
  have hb : Admissible l b := admissible_cont st de ef.le ((st.periods _ (by omega) ef.le).2 (by simp))
  have hc : Admissible l c := admissible_cont st (by omega) le_rfl ((st.periods _ (by omega) le_rfl).2 (by simp))
  have hbc : b< c := lt_of_len (by change (dstr (cont w e)).length < (dstr (cont w f)).length; rwa [hlen e he,hlen f hs])
  have hfilter : ((Finset.range c).filter (Admissible l))={b} := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
    constructor
    · rintro ⟨hxc,hx⟩
      let p := (dstr x).length
      have hpL : d ≤ p := hlast ▸ len_mono hx.1.le
      have hpU : p ≤ f := (len_mono hxc.le).trans_eq (hlen f hs)
      have hh := hx.2
      rw [concat_snoc] at hh
      obtain ⟨hword,hper⟩ := (extension st.pal (hpU.trans hs)).1 hh
      rcases (st.periods p (by omega) hpU).1 hper with h|h|h
      · have hxlast : x=l.getLastD 0 := dstr_inj (hword.trans (by change (w.take p).reverse=_; rw [h,st.last]))
        exact False.elim (hx.1.ne hxlast.symm)
      · apply dstr_inj
        exact hword.trans (by change (w.take p).reverse=_; rw [h]; exact (digits_cont st.valid e).symm)
      · have hxc' : x=c := dstr_inj (hword.trans (by change (w.take p).reverse=_; rw [h]; exact (digits_cont st.valid f).symm))
        exact False.elim (hxc.ne hxc')
    · rintro rfl; exact ⟨hbc,hb⟩
  have hcount : Nat.count (Admissible l) c=1 := by rw [Nat.count_eq_card_filter_range,hfilter]; simp
  rw [← hcount]
  exact Nat.nth_count hc

/-- The new palindrome has period f. A shorter period p would force a
period gcd(p,f) of the old word. This contradicts f < 2d, since that gcd
is a proper divisor of f and d is the old word's least period. -/
private theorem front_step {l : List ℕ} {d e f : ℕ} (st : Front l d e f) :
    Front (l++[cont (concat l) f]) f (f+d) (f+e) := by
  let w := concat l
  let v := dstr (cont w f)
  let w' := w++v
  have hd := st.ld
  have de := st.de
  have ef := st.ef
  have fs : f ≤ w.length := st.fs
  have hshort := st.short
  have hfpos : 0 < f := by omega
  have hv : v=(w.take f).reverse := digits_cont st.valid f
  have hlen : v.length=f := by simp [hv,fs]
  have hnewlen : w'.length=w.length+f := by simp [w',hlen]
  have hpal : w'.reverse=w' := by
    apply (extension st.pal (hlen ▸ fs)).2
    rw [hlen]
    exact ⟨hv,(st.periods f hfpos le_rfl).2 (by simp)⟩
  have hother : w'=w.take f++w := by
    calc
      _ = w'.reverse := hpal.symm
      _ = _ := by simp [w',hv,show w.reverse=w from st.pal]
  have hshift (h : ℕ) : Period w' (f+h) ↔ Period w h := by
    have hle : w'.length-(f+h) ≤ w.length := by omega
    unfold Period
    rw [show w'.drop (f+h)=w.drop h by
      rw [hother]
      have hlen' : (w.take f).length=f := by simp [fs]
      simpa only [hlen'] using List.drop_length_add_append (l₁:=w.take f) (l₂:=w) h]
    rw [show w'.take (w'.length-(f+h))=w.take (w.length-h) by
      change (w++v).take (w'.length-(f+h))=_
      rw [List.take_append_of_le_length hle]
      congr 1; omega]
  have hper : Period w' f := by
    simpa using (hshift 0).2 (by simp [Period])
  have minper (p : ℕ) (hp : 0 < p) (hlt : p < f) (h : Period w' p) : False := by
    let g := p.gcd f
    have hgp : g ∣ p := Nat.gcd_dvd_left _ _
    have hgf : g ∣ f := Nat.gcd_dvd_right _ _
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hp
    have hgp' : g ≤ p := Nat.le_of_dvd hp hgp
    have hg2 : 2*g ≤ f := by
      obtain ⟨b,hb⟩ := hgf
      have hh : 2 ≤ b := by
        by_contra! hlt'
        interval_cases b <;> simp only [Nat.mul_zero,Nat.mul_one] at hb <;> omega
      nlinarith only [hb,Nat.mul_le_mul_left g hh]
    have hgw' := (period_iff.1 h).gcd (period_iff.1 hper) (by omega)
    have hwhole : (([]:List ℕ)++w++v).HasPeriod g := by simpa [w'] using hgw'
    have hgw : Period w g := period_iff.2 hwhole.factor
    rcases (st.periods g hgpos (by omega)).1 hgw with he|he|he <;> omega
  have hconcat : concat (l++[cont w f])=w' := concat_snoc _ _
  constructor
  · rwa [hconcat]
  · rw [hconcat]
    intro x hx
    rcases List.mem_append.1 hx with hx|hx
    · exact st.valid x hx
    · rw [hv,List.mem_reverse] at hx
      exact st.valid x (List.mem_of_mem_take hx)
  · rw [hconcat,List.getLastD_concat]
    change v=((w++v).take f).reverse
    rwa [List.take_append_of_le_length fs]
  · omega
  · omega
  · omega
  · rw [hconcat,hnewlen]; omega
  · omega
  · rw [hconcat]
    intro p hp hle
    by_cases hlt : p< f
    · constructor
      · exact fun h => (minper p hp hlt h).elim
      · rintro (hh|hh|hh) <;> omega
    · obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le (by omega : f ≤ p)
      rw [hshift]
      by_cases hz : h=0
      · simp [hz,Period]
      · have hh := st.periods h (by omega) (by omega)
        rw [hh]
        omega


private theorem initial_second : Nat.nth (Admissible [1]) 1=21 := by
  let P (n : ℕ) := 1 < n ∧ (concat ([1]++[n])).reverse=concat ([1]++[n])
  change Nat.nth P 1=21
  have h : Nat.count P 21=1 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel : P 21)

private theorem initial_third : Nat.nth (Admissible [1,21]) 1=1121 := by
  let P (n : ℕ) := 21 < n ∧ (concat ([1,21]++[n])).reverse=concat ([1,21]++[n])
  change Nat.nth P 1=1121
  have h : Nat.count P 1121=1 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (by decide +kernel : P 1121)

private theorem terms_two : terms 2=[1,21,1121] := by simp [terms,initial_second,initial_third]

private theorem base_front : Front (terms 2) 4 6 7 := by
  rw [terms_two]
  constructor
  · decide
  · change ∀ x ∈ [1,2,1,1,1,2,1], _
    simp
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro p hp hf
    interval_cases p <;> unfold Period <;> decide

private theorem all_front (m : ℕ) : Front (terms (m+2)) (trib (m+5))
    (trib (m+5)+trib (m+4)) (trib (m+6)) := by
  induction m with
  | zero => exact base_front
  | succ m ih =>
    obtain he := second_cont ih
    have hs := front_step ih
    rw [← he] at hs
    change Front _ _ _ (trib (m+7))
    rw [show trib (m+7)=trib (m+6)+(trib (m+5)+trib (m+4)) by
      exact (show trib (m+7)=trib (m+6)+trib (m+5)+trib (m+4) from rfl).trans (Nat.add_assoc ..)]
    exact hs

theorem tribonacci_lengths (n : ℕ) (hn : 1 ≤ n) :
    (Nat.digits 10 (a n)).length=trib (n+2) := by
  match n with
  | 0 => omega
  | 1 => decide +kernel
  | 2 =>
    simp only [a,terms,initial_second]
    decide +kernel
  | m+3 =>
    have hs := all_front m
    have h := congrArg List.length hs.last
    simp only [dstr,List.length_reverse,List.length_take] at h
    have hle := hs.de.le.trans (hs.ef.le.trans hs.fs)
    simpa [a,Nat.add_sub_cancel,min_eq_left hle] using h


/-- One decimal term and the cumulative decimal word, indexed from zero. -/
noncomputable def chunk (m : ℕ) := dstr ((terms m).getLastD 0)
noncomputable def cumulative (m : ℕ) := concat (terms m)

private theorem cumulative_succ (m : ℕ) : cumulative (m+1)=cumulative m++chunk (m+1) := by
  unfold cumulative chunk
  rw [terms,concat_snoc,List.getLastD_concat]

private theorem chunk_length (m : ℕ) : (chunk m).length=trib (m+3) := by
  simpa only [a,Nat.succ_sub_one,dstr,List.length_reverse,chunk] using tribonacci_lengths (m+1) (by omega)

private theorem chunk_suffix (m : ℕ) : chunk m <:+ cumulative m := by
  cases m with
  | zero => exact ⟨[],rfl⟩
  | succ m => exact ⟨_,(cumulative_succ m).symm⟩

private theorem chunk_rec (m : ℕ) : chunk (m+3)=chunk m++chunk (m+1)++chunk (m+2) := by
  let w := cumulative (m+2)
  let f := trib (m+6)
  have st := all_front m
  have hv : chunk (m+3)=(w.take f).reverse := by
    unfold chunk
    rw [show terms (m+3)=terms (m+2)++[cont w f] by rw [terms,second_cont st]; rfl,List.getLastD_concat]
    exact digits_cont st.valid _
  have hw : w.reverse=w := st.pal
  rw [hv,List.reverse_take,hw]
  obtain ⟨r,hr⟩ := chunk_suffix m
  have hparts : w = r++(chunk m++chunk (m+1)++chunk (m+2)) := by
    dsimp [w]
    rw [cumulative_succ,cumulative_succ,← hr]
    simp [List.append_assoc]
  have hlen : (chunk m++chunk (m+1)++chunk (m+2)).length=f := by
    simp only [List.length_append,chunk_length]
    change trib (m+3)+trib (m+4)+trib (m+5)=trib (m+5)+trib (m+4)+trib (m+3)
    omega
  rw [hparts,List.length_append,hlen,Nat.add_sub_cancel,List.drop_append_length]

/-- Finite iterates of the standard tribonacci substitution. -/
def morph (i : ℕ) : List ℕ := if i=1 then [1,2] else if i=2 then [1,3] else [1]
def tribWord : ℕ → List ℕ
  | 0 => [1]
  | m+1 => (tribWord m).flatMap morph

def coded (i : ℕ) := if i=2 then 2 else 1

private theorem tribWord_rec (m : ℕ) :
    tribWord (m+3)=tribWord (m+2)++tribWord (m+1)++tribWord m := by
  induction m with
  | zero => rfl
  | succ m ih => change (tribWord (m+3)).flatMap morph=_
                 conv_lhs => rw [ih,List.flatMap_append,List.flatMap_append]
                 rfl

private theorem coded_chunks : ∀ m, (chunk m).reverse=(tribWord m).map coded
  | 0 => rfl
  | 1 => by simp only [chunk,terms,initial_second]; decide +kernel
  | 2 => by rw [chunk,terms_two]; decide +kernel
  | m+3 => by
    rw [chunk_rec,List.reverse_append,List.reverse_append,tribWord_rec,List.map_append,List.map_append,
      coded_chunks m,coded_chunks (m+1),coded_chunks (m+2),List.append_assoc]

/-- At every stage the decimal concatenation begins with the corresponding
coded tribonacci iterate. Their lengths are unbounded. -/
theorem cumulative_tribonacci_prefix (m : ℕ) :
    (tribWord m).map coded <+: cumulative m := by
  rw [← coded_chunks]
  have hw : (cumulative m).reverse=cumulative m := by
    match m with
    | 0 => rfl
    | 1 => simp only [cumulative,terms,initial_second]; decide +kernel
    | k+2 => exact (all_front k).pal
  obtain ⟨r,hr⟩ := chunk_suffix m
  refine ⟨r.reverse,?_⟩
  rw [← List.reverse_append,hr,hw]

/-- Every finite digit position lies in one of the matched prefixes. -/
theorem prefixes_unbounded (N : ℕ) : ∃ m, N ≤ (tribWord m).length := by
  have grow (m : ℕ) : m ≤ trib (m+5) := by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have st := all_front m
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (st.de.trans st.ef))
  refine ⟨N+2,?_⟩
  have h := congrArg List.length (coded_chunks (N+2))
  simp only [List.length_reverse,List.length_map,chunk_length] at h
  exact h ▸ grow N

end OMA.S_oeis_a357314.Proof

open OMA.S_oeis_a357314.Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a357314.main := tribonacci_lengths
