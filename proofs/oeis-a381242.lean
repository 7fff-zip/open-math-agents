import OMAStatements.S_oeis_a381242

/-!
# No nine in McCarty's product-substring sequence

McCarty's March 2025 entry supplies the greedy substring definition and the
earlier digit restrictions. We force every 2(10^k+1), so any two distinct
two-digit windows of the double of a term must admit a clean sum for at
least one incoming carry. The five verified multipliers and two low square
digits then exclude a nine. The finite state table allows forgetting some
old windows. Every outgoing transition of every certificate row is checked
and every retained window must actually occur in the input.
-/

namespace McCarty
open OMA.S_oeis_a381242

def Clean (x : ℕ) : Prop := 2 ∉ Nat.digits 10 x ∧ 3 ∉ Nat.digits 10 x

theorem digit_mem {x i : ℕ} (hx : 0 < x / 10^i) :
    x / 10^i % 10 ∈ Nat.digits 10 x := by
  induction i generalizing x with
  | zero =>
    simp only [pow_zero,Nat.div_one] at *
    rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : x ≠ 0)]
    simp
  | succ i ih =>
    rw [pow_succ',← Nat.div_div_eq_div_mul] at hx ⊢
    have hn : x ≠ 0 := by rintro rfl; simp at hx
    rw [Nat.digits_eq_cons_digits_div (by decide) hn]
    exact List.mem_cons_of_mem _ (ih hx)

theorem clean_digit {x : ℕ} (h : Clean x) (i : ℕ) :
    x/10^i%10 ≠ 2 ∧ x/10^i%10 ≠ 3 := by
  by_cases hz : x/10^i=0
  · simp [hz]
  have hm := digit_mem (lt_of_le_of_ne (Nat.zero_le _) (Ne.symm hz))
  constructor <;> intro he
  · exact h.1 (he ▸ hm)
  · exact h.2 (he ▸ hm)

theorem forbidden_band {x i c : ℕ} (h : Clean x)
    (lo : (10*c+2)*10^i ≤ x) (hi : x < (10*c+4)*10^i) : False := by
  have hp : 0 < 10^i := by positivity
  have h1 := (Nat.le_div_iff_mul_le hp).mpr lo
  have h2 := (Nat.div_lt_iff_lt_mul hp).mpr hi
  have hf := clean_digit h i
  omega

theorem leading {x l : ℕ} (hm : 10^l ≤ x) (hM : x < 10*10^l)
    (h₂ : Clean (2*x)) (h₃ : Clean (3*x)) (hs : Clean (x*x)) :
    2*10^l ≤ x ∧ x < 4*10^l := by
  set p := 10^l with hp
  have pos : 0<p := by positivity
  constructor
  · by_contra! hn
    apply forbidden_band (i:=l) (c:=0) h₂ <;> omega
  · by_contra! hn
    by_cases ha : 2*x < 9*p
    · apply forbidden_band (i:=l) (c:=1) h₃ <;> omega
    by_cases hb : x < 6*p
    · have hlow := Nat.mul_self_le_mul_self (show 9*p ≤ 2*x by omega)
      have hhigh := Nat.mul_self_lt_mul_self hb
      apply forbidden_band (i:=2*l+1) (c:=0) hs <;> rw [pow_succ,two_mul,pow_add,←hp] <;> nlinarith
    by_cases hc : x < 7*p
    · apply forbidden_band (i:=l) (c:=1) h₂ <;> omega
    · apply forbidden_band (i:=l+1) (c:=0) h₃ <;> rw [pow_succ,←hp] <;> omega

theorem digit23_of_leading {x l : ℕ} (hl : 2*10^l ≤ x) (hu : x<4*10^l) :
    2 ∈ Nat.digits 10 x ∨ 3 ∈ Nat.digits 10 x := by
  by_contra! hf
  exact forbidden_band (i:=l) (c:=0) hf hl hu

theorem shift_clean {x : ℕ} (hx : 0 < x) (h : Clean x) (k : ℕ) : Clean (10^k*x) := by
  simpa [Clean,Nat.digits_base_pow_mul (by decide : 1<10) hx] using h

theorem repeat_clean {x k : ℕ} (hx : 0<x) (hk : x<10^k) (h : Clean x) :
    Clean ((10^k+1)*x) := by
  have hl := (Nat.digits_length_le_iff (by decide : 1<10) x).mpr hk
  have he := Nat.digits_append_zeroes_append_digits (b:=10) (n:=x) (k:=k-(Nat.digits 10 x).length)
    (by decide) hx
  rw [Nat.add_sub_of_le hl] at he
  rw [show (10^k+1)*x=x+10^k*x by ring, Clean, ←he]
  simpa [Clean] using h

end McCarty

namespace McCarty
open OMA.S_oeis_a381242
noncomputable abbrev seq (n : ℕ) := next (terms n)

theorem valid_mono {L M : List ℕ} (v : Valid M) (sub : L ⊆ M) : Valid L :=
  fun _ hx _ hy _ hz => v _ (sub hx) _ (sub hy) _ (sub hz)

theorem clean_prod {L : List ℕ} (v : Valid L) (two : 2∈L) (three : 3∈L)
    {x y : ℕ} (hx : x∈L) (hy : y∈L) : Clean (x*y) := by
  constructor
  · intro hc
    exact v 2 two x hx y hy (by simpa [Nat.digits_of_lt 10 2 (by decide) (by decide),
      List.singleton_infix_iff] using hc)
  · intro hc
    exact v 3 three x hx y hy (by simpa [Nat.digits_of_lt 10 3 (by decide) (by decide),
      List.singleton_infix_iff] using hc)

theorem significant {x : ℕ} (hx : 0<x) (a : Clean (2*x)) (b : Clean (3*x))
    (c : Clean (x*x)) : 2 ∈ Nat.digits 10 x ∨ 3 ∈ Nat.digits 10 x :=
  by
   have z := leading (Nat.pow_log_le_self 10 hx.ne') (by simpa [pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<10) x) a b c
   exact digit23_of_leading z.1 z.2

theorem valid_of_products {L : List ℕ} (two : 2∈L) (three : 3∈L)
    (pos : ∀ x∈L, 0<x) (h : ∀ x∈L, ∀ y∈L, Clean (x*y)) : Valid L := by
  intro x hx y hy z hz infx
  rcases significant (pos x hx) (h _ two _ hx) (h _ three _ hx) (h _ hx _ hx) with h₂|h₃
  · exact (h _ hy _ hz).1 (infx.subset h₂)
  · exact (h _ hy _ hz).2 (infx.subset h₃)

theorem extend {L : List ℕ} (v : Valid L) (two : 2∈L) (three : 3∈L) (pos : ∀ x∈L, 0<x)
    {t : ℕ} (ht : 0<t) (self : Clean (t*t)) (cross : ∀ x∈L, Clean (t*x)) : Valid (t::L) := by
  apply valid_of_products (List.mem_cons_of_mem _ two) (List.mem_cons_of_mem _ three)
  · intro x hx; rcases List.mem_cons.mp hx with rfl|hx
    · exact ht
    · exact pos _ hx
  · intro x hx y hy
    rcases List.mem_cons.mp hx with e|hx <;> rcases List.mem_cons.mp hy with f|hy
    · simpa [e,f] using self
    · simpa [e] using cross _ hy
    · simpa [f,mul_comm] using cross _ hx
    · exact clean_prod v two three hx hy

def Eligible (L : List ℕ) (x : ℕ) : Prop := 1<x ∧ x∉L ∧ Valid (x::L)

theorem selected {L : List ℕ} {k : ℕ} (ok : Eligible L k) :
    Eligible L (next L) ∧ next L ≤ k :=
  ⟨Nat.sInf_mem (s:={x | Eligible L x}) ⟨k,ok⟩,Nat.sInf_le (s:={x | Eligible L x}) ok⟩

instance validDec (L : List ℕ) : Decidable (Valid L) := by unfold Valid; infer_instance
instance cleanDec (n : ℕ) : Decidable (Clean n) := by unfold Clean; infer_instance

theorem base : terms 2 = [2,3] := by
  have v2 : Valid [2] := by decide +kernel
  have e2 : Eligible [] 2 := ⟨by decide,by decide,v2⟩
  obtain ⟨⟨h,_,_⟩,h'⟩ := selected e2
  have two : next [] = 2 := by omega
  have v3 : Valid [3,2] := by decide +kernel
  have e3 : Eligible [2] 3 := ⟨by decide,by decide,v3⟩
  obtain ⟨⟨h,hn,_⟩,h'⟩ := selected e3
  have three : next [2] = 3 := by simp at hn; omega
  simp [terms,two,three]

theorem subset_terms {m n : ℕ} (h : m ≤ n) : terms m ⊆ terms n := by
  induction h with
  | refl => exact fun _ h => h
  | step _ ih => exact fun _ h => List.mem_append_left _ (ih h)

theorem mem_terms {n i : ℕ} (h : i<n) : seq i ∈ terms n :=
  subset_terms h (by simp [seq,terms])

theorem sum_bound {x : ℕ} {L : List ℕ} (h : x∈L) : x ≤ L.sum := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · simpa using (Nat.le_add_left L.sum a |> (ih h).trans)

theorem next_exists {L : List ℕ} (v : Valid L) (two : 2∈L) (three : 3∈L)
    (pos : ∀ x∈L, 0<x) : ∃ k, Eligible L k := by
  let e := L.sum+1
  have hp : L.sum < 10^e := (Nat.lt_pow_self (n:=L.sum) (by decide : 1<10)).trans_le
    (pow_le_pow_right₀ (by decide : 1≤10) (by dsimp [e]; omega))
  let t := 10^e*2
  have gt : L.sum<t := by dsimp [t]; omega
  have hp0 : 0 < 10^e := by positivity
  refine ⟨t,by dsimp [t]; omega,
    fun ht => (not_le_of_gt gt) (sum_bound ht),extend v two three pos (by omega) ?_ ?_⟩
  · have := shift_clean (x:=4) (by decide) (by decide +kernel) (e+e)
    convert this using 1; dsimp [t]; rw [pow_add]; ring
  · intro x hx
    simpa [t,mul_assoc] using shift_clean (x:=2*x) (by have := pos x hx; omega)
      (clean_prod v two three two hx) e

end McCarty

namespace McCarty
open OMA.S_oeis_a381242

theorem constants {n : ℕ} (hn : 2≤n) : 2 ∈ terms n ∧ 3 ∈ terms n :=
  ⟨subset_terms hn (by rw [base]; decide), subset_terms hn (by rw [base]; decide)⟩

theorem good {n : ℕ} (hn : 2≤n) : Valid (terms n) ∧ ∀ x∈terms n, 1<x := by
  induction n,hn using Nat.le_induction with
  | base =>
    rw [base]
    exact ⟨by decide +kernel, by decide +kernel⟩
  | succ n hn ih =>
    obtain ⟨two,three⟩ := constants hn
    obtain ⟨k,hk⟩ := next_exists ih.1 two three (fun x hx => (ih.2 x hx).trans_le' (by decide : 0≤1))
    obtain ⟨⟨hs,_,hv⟩,_⟩ := selected hk
    have sub : terms (n+1) ⊆ seq n :: terms n := by
      intro x hx
      simpa [terms,seq,or_comm] using hx
    refine ⟨valid_mono hv sub,?_⟩
    intro x hx
    rcases List.mem_cons.mp (sub hx) with rfl|hx
    · exact hs
    · exact ih.2 _ hx

theorem older_good (n : ℕ) : Valid (terms n) ∧ ∀ x∈terms n, 1<x := by
  obtain hn|hn := le_total 2 n
  · exact good hn
  · have h := good (n:=2) (by decide)
    exact ⟨valid_mono h.1 (subset_terms hn),fun x hx => h.2 x (subset_terms hn hx)⟩

theorem eligible (n : ℕ) : Eligible (terms n) (seq n) := by
  by_cases hn : 2≤n
  · obtain ⟨k,hk⟩ := next_exists (good hn).1 (constants hn).1 (constants hn).2
      (fun x hx => by have := (good hn).2 x hx; omega)
    exact (selected hk).1
  · have one : terms 1 = [2] := by
      have hh := base
      change terms 1 ++ [seq 1] = [2,3] at hh
      change [seq 0] = [2]
      change [seq 0,seq 1] = [2,3] at hh
      simpa using congrArg List.head? hh
    have zer : seq 0 = 2 := by simpa [terms,seq] using one
    have fir : seq 1 = 3 := by
      have hh := base
      change terms 1 ++ [seq 1] = [2,3] at hh
      simpa [one] using hh
    interval_cases n
    · rw [zer]; exact ⟨by decide,by decide,by decide +kernel⟩
    · rw [fir,one]; exact ⟨by decide,by decide,by decide +kernel⟩

theorem seq_strict : StrictMono seq := by
  intro i j hij
  obtain ⟨hj,hnj,hvj⟩ := eligible j
  have sub := subset_terms hij.le
  have ok : Eligible (terms i) (seq j) :=
    ⟨hj,fun h => hnj (sub h),valid_mono hvj (by
      intro x hx; rcases List.mem_cons.mp hx with rfl|hx
      · simp
      · exact List.mem_cons_of_mem _ (sub hx))⟩
  have hne : seq i ≠ seq j := fun he => hnj (he ▸ mem_terms hij)
  exact lt_of_le_of_ne (selected ok).2 hne

theorem member_earlier {x n : ℕ} (hx : x∈terms n) : ∃ j<n, seq j=x := by
  induction n with
  | zero => simp [terms] at hx
  | succ n ih =>
    change x∈terms n ++ [seq n] at hx
    simp only [List.mem_append,List.mem_singleton] at hx
    rcases hx with hx|rfl
    · obtain ⟨j,hj,eq⟩ := ih hx
      exact ⟨j,by omega,eq⟩
    · exact ⟨n,by omega,rfl⟩

theorem seq_products (i j : ℕ) : Clean (seq i * seq j) := by
  let n := max i j+2
  have hi : i<n := by dsimp [n]; omega
  have hj : j<n := by dsimp [n]; omega
  have h : 2≤n := by dsimp [n]; omega
  exact clean_prod (good h).1 (constants h).1 (constants h).2 (mem_terms hi) (mem_terms hj)

theorem leading_seq {x : ℕ} {n : ℕ} (hx : x∈terms n) :
    2*10^(Nat.log 10 x)≤x ∧ x<4*10^(Nat.log 10 x) := by
  let m := n+2
  have hn : 2 ≤ m := by dsimp [m]; omega
  have hv := (good hn).1
  have hm : x∈terms m := subset_terms (show n ≤ m by dsimp [m]; omega) hx
  have hpos : 0<x := by have := (good hn).2 x hm; omega
  have hc {u v : ℕ} (hu : u ∈ terms m) (hv' : v ∈ terms m) := clean_prod hv (constants hn).1 (constants hn).2 hu hv'
  exact leading (Nat.pow_log_le_self _ hpos.ne') (by simpa [pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<10) x)
    (hc (constants hn).1 hm) (hc (constants hn).2 hm) (hc hm hm)

end McCarty

namespace McCarty
open OMA.S_oeis_a381242

theorem join_clean {u v k : ℕ} (hv : 0<v) (bound : u<10^k) (hu : Clean u) (hc : Clean v) :
    Clean (u+10^k*v) := by
  have hl := (Nat.digits_length_le_iff (by decide : 1<10) u).mpr bound
  have eq := Nat.digits_append_zeroes_append_digits (b:=10) (n:=u) (k:=k-(Nat.digits 10 u).length)
    (by decide) hv
  rw [Nat.add_sub_of_le hl] at eq
  simp [Clean,←eq] at hu hc ⊢
  tauto

theorem sparse_square {k : ℕ} (hk : 0<k) :
    Clean ((2*(10^k+1))*(2*(10^k+1))) := by
  have big : 10 ≤ 10^k := by simpa using (pow_le_pow_right₀ (by decide : 1≤(10:ℕ)) hk)
  have j := join_clean (k:=k) (u:=8) (v:=4) (by decide) (by omega)
    (by decide +kernel) (by decide +kernel)
  have j' := join_clean (k:=k) (u:=4) (v:=8+10^k*4) (by positivity) (by omega) (by decide +kernel) j
  convert j' using 1; ring

theorem forced_term {k : ℕ} (hk : 0<k) : ∃ j, seq j=2*(10^k+1) := by
  let t := 2*(10^k+1)
  have big : 10≤10^k := by simpa using (pow_le_pow_right₀ (by decide : 1≤(10:ℕ)) hk)
  have ex : ∃ i, t ≤ seq i := ⟨t,seq_strict.id_le t⟩
  let n := Nat.find ex
  have hn : t ≤ seq n := Nat.find_spec ex
  have before : ∀ j<n, seq j < t := fun j hj => lt_of_not_ge (Nat.find_min ex hj)
  have first : seq 0=2 ∧ seq 1=3 := by
    have eq := base
    change [seq 0,seq 1]=[2,3] at eq
    simpa using eq
  have hn2 : 2 ≤ n := by
    by_contra! hh
    dsimp [t] at hn
    rcases (show n=0 ∨ n=1 by omega) with ez|ez <;> rw [ez] at hn <;> omega
  obtain ⟨two,three⟩ := constants hn2
  obtain ⟨valid,pos⟩ := good hn2
  have prior : ∀ x∈terms n, x < t := by
    intro x hx; obtain ⟨j,hj,rfl⟩ := member_earlier hx
    exact before j hj
  have tc : ∀ x∈terms n, Clean (t*x) := by
    intro x hx
    have hp := pos x hx
    have h2 := clean_prod valid two three two hx
    by_cases small : x<10^k
    · have hlog : Nat.log 10 x < k := by
        have := Nat.pow_log_le_self 10 (show x≠0 by omega)
        by_contra! hh
        have := pow_le_pow_right₀ (by decide : 1≤(10:ℕ)) hh
        omega
      have bound := (leading_seq hx).2
      have maxpow := pow_le_pow_right₀ (by decide : 1≤(10:ℕ)) (show Nat.log 10 x+1 ≤ k by omega)
      rw [pow_succ] at maxpow
      have hh := repeat_clean (x:=2*x) (k:=k) (by omega) (by omega) h2
      simpa [t,mul_assoc,mul_comm,mul_left_comm] using hh
    · have lt := prior x hx
      change x<2*(10^k+1) at lt
      have hl := (leading (l:=k) (x:=x) (by omega) (by omega) h2
        (clean_prod valid two three three hx) (clean_prod valid two three hx hx)).1
      have xeq : x=2*10^k := by
        have hd := (clean_digit h2 0).1
        simp only [pow_zero,Nat.div_one] at hd
        have hm : 10 ∣ 10^k := dvd_pow_self _ hk.ne'
        omega
      rw [xeq]
      have r := repeat_clean (k:=k) (x:=4) (by decide) (by omega) (by decide +kernel)
      have hr := shift_clean (x:=(10^k+1)*4) (by positivity) r k
      convert hr using 1; dsimp [t]; ring
  have goodT : Eligible (terms n) t :=
    ⟨by dsimp [t]; omega, fun ht => (Nat.lt_irrefl _) (prior t ht),
    extend valid two three (fun x hx => by have := pos x hx; omega)
      (by dsimp [t]; omega) (sparse_square hk) tc⟩
  exact ⟨n,le_antisymm (selected goodT).2 hn⟩
end McCarty

namespace McCarty

theorem window_ok (x : ℕ) (h : ∀ k : ℕ, 0<k → Clean ((1+10^k)*(2*x)))
    (a b : ℕ) (hab : a<b) :
    ∃ c : ℕ, c≤1 ∧
      (((100*(2*x)/10^a%100)+(100*(2*x)/10^b%100)+c)/10%10 ≠ 2) ∧
      (((100*(2*x)/10^a%100)+(100*(2*x)/10^b%100)+c)/10%10 ≠ 3) := by
  let y := 100*(2*x)
  let k := b-a
  let s := 10^k
  let t := 10^b
  have kp : 0<k := by dsimp [k]; omega
  have he : t = s*10^a := by
    dsimp [t,s]; rw [←pow_add]; congr 1; dsimp [k]; omega
  have sp : 0<s := by dsimp [s]; positivity
  have tp : 0<t := by dsimp [t]; positivity
  have hq : s*y/t = y/10^a := by rw [he,Nat.mul_div_mul_left _ _ sp]
  have hz : Clean (y+s*y) := by
    by_cases hx : x=0
    · simp [hx,y,Clean]
    · have hc := shift_clean (x:=(1+10^k)*(2*x)) (by positivity) (h k kp) 2
      convert hc using 1; dsimp [y,s]; ring
  have hf := clean_digit hz (b+1)
  rw [pow_succ,←Nat.div_div_eq_div_mul] at hf
  change (y+s*y)/t/10%10 ≠ 2 ∧ (y+s*y)/t/10%10 ≠ 3 at hf
  let c := (y%t + (s*y)%t)/t
  have cy : c ≤ 1 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul tp).mpr
    have := Nat.mod_lt y tp
    have := Nat.mod_lt (s*y) tp
    omega
  have eq : (y+s*y)/t = y/t + (s*y)/t + c := by
    have hsum : y+s*y = t*(y/t+(s*y)/t)+(y%t+(s*y)%t) := by
      have hy := Nat.mod_add_div y t
      have hy' := Nat.mod_add_div (s*y) t
      rw [Nat.mul_add]; omega
    rw [hsum,Nat.mul_add_div tp]
  rw [eq,hq] at hf
  refine ⟨c,cy,?_⟩
  change (y/10^a%100+y/t%100+c)/10%10 ≠ 2 ∧ (y/10^a%100+y/t%100+c)/10%10 ≠ 3
  omega

theorem strip_clean {n : ℕ} (hn : Clean (10*n)) : Clean n := by
  by_cases h : n=0
  · simp [h,Clean]
  · simpa [Clean,Nat.digits_base_mul (by decide : 1<10) (Nat.pos_of_ne_zero h)] using hn

theorem normalize (x : ℕ) (hx : 0<x) :
    ∃ u j : ℕ, 0<u ∧ u%10≠0 ∧ x=10^j*u := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hd : x%10=0
    · have hu : 0<x/10 := by omega
      obtain ⟨u,j,hp,hm,he⟩ := ih (x/10) (Nat.div_lt_self hx (by decide)) hu
      exact ⟨u,j+1,hp,hm,by rw [pow_succ]; nlinarith [Nat.mod_add_div x 10,congrArg (fun z => 10*z) he]⟩
    · exact ⟨x,0,hx,hd,by simp⟩

theorem unshift_clean {n : ℕ} (j : ℕ) (h : Clean (10^j*n)) : Clean n := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    exact ih (strip_clean (by convert h using 1; rw [pow_succ]; ring))

end McCarty

namespace McCarty
open OMA.S_oeis_a381242

theorem prefix_step {n k lo : ℕ} {L : List ℕ} (prev : terms n=L) (two : 2∈L) (three : 3∈L)
    (last : lo∈L) (hk : 1<k ∧ k∉L ∧ Clean (k*k) ∧ ∀ m∈L, Clean (k*m))
    (no : ∀ i : Fin (k-lo-1), ¬Clean ((lo+1+i.val)*(lo+1+i.val)) ∨
      ∃ m∈L, ¬Clean (m*(lo+1+i.val))) : terms (n+1)=L++[k] := by
  subst L
  have hn := eligible n
  have h := older_good n
  have ok : Eligible (terms n) k := ⟨hk.1,hk.2.1,extend h.1 two three
    (fun x hx => by have := h.2 x hx; omega) (by omega) hk.2.2.1 hk.2.2.2⟩
  have le := (selected ok).2
  change seq n≤k at le
  have eq : seq n=k := by
    by_contra! hh
    have hi : seq n<k := by omega
    obtain ⟨j,hj,hl⟩ := member_earlier last
    have greater : lo<seq n := hl ▸ seq_strict hj
    let i : Fin (k-lo-1) := ⟨seq n-lo-1,by omega⟩
    have eval : lo+1+i.val=seq n := by dsimp [i]; omega
    have bad := no i
    rw [eval] at bad
    obtain h|⟨m,hm,h⟩ := bad
    · exact h (seq_products n n)
    · obtain ⟨u,_,rfl⟩ := member_earlier hm
      exact h (seq_products u n)
  simp [terms,←eq,seq]

theorem prefix3 : terms 3 = [2,3,20] := by
  apply prefix_step (n:=2) (k:=20) (lo:=3) base (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix4 : terms 4 = [2,3,20,22] := by
  apply prefix_step (n:=3) (k:=22) (lo:=20) prefix3 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix5 : terms 5 = [2,3,20,22,28] := by
  apply prefix_step (n:=4) (k:=28) (lo:=22) prefix4 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix6 : terms 6 = [2,3,20,22,28,30] := by
  apply prefix_step (n:=5) (k:=30) (lo:=28) prefix5 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix7 : terms 7 = [2,3,20,22,28,30,200] := by
  apply prefix_step (n:=6) (k:=200) (lo:=30) prefix6 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix8 : terms 8 = [2,3,20,22,28,30,200,202] := by
  apply prefix_step (n:=7) (k:=202) (lo:=200) prefix7 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix9 : terms 9 = [2,3,20,22,28,30,200,202,220] := by
  apply prefix_step (n:=8) (k:=220) (lo:=202) prefix8 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix10 : terms 10 = [2,3,20,22,28,30,200,202,220,248] := by
  apply prefix_step (n:=9) (k:=248) (lo:=220) prefix9 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix11 : terms 11 = [2,3,20,22,28,30,200,202,220,248,280] := by
  apply prefix_step (n:=10) (k:=280) (lo:=248) prefix10 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix12 : terms 12 = [2,3,20,22,28,30,200,202,220,248,280,300] := by
  apply prefix_step (n:=11) (k:=300) (lo:=280) prefix11 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix13 : terms 13 = [2,3,20,22,28,30,200,202,220,248,280,300,2000] := by
  apply prefix_step (n:=12) (k:=2000) (lo:=300) prefix12 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix14 : terms 14 = [2,3,20,22,28,30,200,202,220,248,280,300,2000,2002] := by
  apply prefix_step (n:=13) (k:=2002) (lo:=2000) prefix13 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix15 : terms 15 = [2,3,20,22,28,30,200,202,220,248,280,300,2000,2002,2020] := by
  apply prefix_step (n:=14) (k:=2020) (lo:=2002) prefix14 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix16 : terms 16 = [2,3,20,22,28,30,200,202,220,248,280,300,2000,2002,2020,2022] := by
  apply prefix_step (n:=15) (k:=2022) (lo:=2020) prefix15 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix17 : terms 17 = [2,3,20,22,28,30,200,202,220,248,280,300,2000,2002,2020,2022,2200] := by
  apply prefix_step (n:=16) (k:=2200) (lo:=2022) prefix16 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix18 : terms 18 = [2,3,20,22,28,30,200,202,220,248,280,300,2000,2002,2020,2022,2200,2480] := by
  apply prefix_step (n:=17) (k:=2480) (lo:=2200) prefix17 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix19 : terms 19 = [2,3,20,22,28,30,200,202,220,248,280,300,2000,2002,2020,2022,2200,2480,2800] := by
  apply prefix_step (n:=18) (k:=2800) (lo:=2480) prefix18 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix20 : terms 20 = [2,3,20,22,28,30,200,202,220,248,280,300,2000,2002,2020,2022,2200,2480,2800,3000] := by
  apply prefix_step (n:=19) (k:=3000) (lo:=2800) prefix19 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix21 : terms 21 = [2,3,20,22,28,30,200,202,220,248,280,300,2000,2002,2020,2022,2200,2480,2800,3000,3252] := by
  apply prefix_step (n:=20) (k:=3252) (lo:=3000) prefix20 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix22 : terms 22 = [2,3,20,22,28,30,200,202,220,248,280,300,2000,2002,2020,2022,2200,2480,2800,3000,3252,3272] := by
  apply prefix_step (n:=21) (k:=3272) (lo:=3252) prefix21 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem early_multipliers : ∀ m∈([2,3,28,248,3272] : List ℕ), ∃ j, seq j=m := by
  intro m hm
  have sub : ([2,3,28,248,3272] : List ℕ) ⊆ terms 22 := by rw [prefix22]; decide
  obtain ⟨j,_,hj⟩ := member_earlier (sub hm)
  exact ⟨j,hj⟩

end McCarty

namespace McCarty.Nine

def mult : Fin 5 → ℕ := ![2,3,28,248,3272]

structure State where
  carry : Fin 5 → ℕ
  prev : ℕ
  nine : Bool
  tag : ℕ
  hist : List ℕ

def row (a b c d e p : ℕ) (s : Bool) (t : ℕ) (xs : List ℕ) : State :=
  ⟨![a,b,c,d,e],p,s,t,xs⟩

def start := row 0 0 0 0 0 0 false 11 [0]

def safe (d : ℕ) := (d % 10 != 2) && (d % 10 != 3)
def compatible (u v : ℕ) := safe ((u+v)/10) || safe ((u+v+1)/10)

def column (s : State) (d : ℕ) (m : Fin 5) := mult m*d+s.carry m
def window (s : State) (d : ℕ) := 10*(column s d 0%10)+s.prev

def tagOK (t d : ℕ) := if t=11 then d != 0 && safe (d*d)
  else if t<10 then safe (((10*d+t)^2)/10) else true

def tagAfter (t d : ℕ) := if t=11 then d else 10

def allowed (s : State) (d : ℕ) :=
  tagOK s.tag d && decide (∀ m : Fin 5, safe (column s d m)=true) &&
    s.hist.all (fun v=>compatible v (window s d))

def covers (s t : State) (d : ℕ) :=
  decide (∀ m : Fin 5, t.carry m=column s d m/10) &&
    (t.prev==column s d 0%10) && (t.nine==(s.nine || d==9)) &&
    (t.tag==tagAfter s.tag d) && t.hist.all (fun v=> (window s d :: s.hist).contains v)

def goodEnd (s : State) := !(s.nine && (s.prev==0) && decide (∀ m : Fin 5,s.carry m=0))

end McCarty.Nine

namespace McCarty.Nine
private def stateAt_0 (i : ℕ) : State :=
(if i<16 then (if i<8 then (if i<4 then (if i<2 then (if i=0 then row 0 0 0 0 0 0 false 10 [0,4,40] else row 0 0 0 0 0 0 false 10 [0,5,40,44,54]) else (if i=2 then row 0 0 0 0 0 0 false 10 [0,6,60] else row 0 0 0 0 0 0 false 10 [0,5,56,60])) else (if i<6 then (if i=4 then row 0 0 0 0 0 0 false 10 [0,6,40,44,54,65] else row 0 0 0 0 0 0 false 10 [0,4,49,60,96]) else (if i=6 then row 0 0 0 0 0 0 false 11 [0] else row 0 0 0 0 1 0 false 10 [0,4,6,40,64]))) else (if i<12 then (if i<10 then (if i=8 then row 0 0 0 0 1 0 false 10 [0,5,6,10,40,41,44,54,64] else row 0 0 0 0 1 0 false 10 [0,4,6,40,50,65]) else (if i=10 then row 0 0 0 0 1 0 false 10 [0,4,6,40,54,65] else row 0 0 0 0 1 0 false 10 [0,6,40,44,54,65])) else (if i<14 then (if i=12 then row 0 0 0 0 1 0 false 10 [0,4,7,40,70] else row 0 0 0 0 1 0 false 10 [0,4,7,10,40,71]) else (if i=14 then row 0 0 0 0 6 0 false 10 [0,4,40] else row 0 0 0 0 6 0 false 10 [0,4,6,10,41,60])))) else (if i<24 then (if i<20 then (if i<18 then (if i=16 then row 0 0 0 0 6 0 false 10 [0,4,5,10,41,56,60] else row 0 0 0 0 7 0 false 10 [0,4,40,44]) else (if i=18 then row 0 0 0 0 7 0 false 10 [0,4,10,40,46,61] else row 0 0 0 0 7 0 false 10 [0,4,40,46,64])) else (if i<22 then (if i=20 then row 0 0 0 0 7 0 false 10 [0,4,40,46,50,65] else row 0 0 0 0 7 0 false 10 [0,4,14,40,46,51,65]) else (if i=22 then row 0 0 0 0 7 0 false 10 [0,4,40,46,54,65] else row 0 0 0 0 7 0 false 10 [0,4,10,40,47,71]))) else (if i<28 then (if i<26 then (if i=24 then row 0 0 0 0 8 0 false 10 [0,4,5,40,54] else row 0 0 0 0 8 0 false 10 [0,5,40,44,54]) else (if i=26 then row 0 0 0 0 8 0 false 10 [0,5,6,10,41,54,60] else row 0 0 0 0 8 0 false 10 [0,5,10,41,54,56,60])) else (if i<30 then (if i=28 then row 0 0 0 0 8 0 false 10 [0,4,49,60,96] else row 0 0 0 0 9 0 false 10 [0,6,60]) else (if i=30 then row 0 0 0 0 9 0 false 10 [0,5,56,60] else row 0 0 0 0 9 0 false 10 [0,4,6,10,40,61])))))

private def stateAt_32 (i : ℕ) : State :=
(if i<48 then (if i<40 then (if i<36 then (if i<34 then (if i=32 then row 0 0 0 0 9 0 false 10 [0,5,6,10,40,44,54,61] else row 0 0 0 0 9 0 false 10 [0,4,5,10,40,56,61]) else (if i=34 then row 0 0 0 0 9 0 false 10 [0,5,10,40,44,54,56,61] else row 0 0 0 0 10 0 false 10 [0,4,6,40,64])) else (if i<38 then (if i=36 then row 0 0 0 0 10 0 false 10 [0,5,6,10,40,41,44,54,64] else row 0 0 0 0 10 0 false 10 [0,4,6,40,50,65]) else (if i=38 then row 0 0 0 0 10 0 false 10 [0,4,6,40,54,65] else row 0 0 0 0 10 0 false 10 [0,6,40,44,54,65]))) else (if i<44 then (if i<42 then (if i=40 then row 0 0 0 0 11 0 false 10 [0,4,7,40,70] else row 0 0 0 0 11 0 false 10 [0,4,7,10,40,71]) else (if i=42 then row 0 0 0 0 12 0 false 10 [0,4,7,40,64,76] else row 0 0 0 0 12 0 false 10 [0,4,7,40,70,77])) else (if i<46 then (if i=44 then row 0 0 0 0 12 0 true 10 [0,6,7,10,60,79,91] else row 0 0 0 0 12 0 true 10 [0,7,10,60,79,89,91,96,98]) else (if i=46 then row 0 0 0 0 12 0 true 10 [0,7,10,60,79,91,96,99] else row 0 0 0 0 13 0 true 10 [0,7,60,79,89,96,98])))) else (if i<56 then (if i<52 then (if i<50 then (if i=48 then row 0 0 0 0 13 0 true 10 [0,6,7,60,79,90,99] else row 0 0 0 0 13 0 true 10 [0,7,60,79,96,99]) else (if i=50 then row 0 0 0 0 13 0 true 10 [0,6,7,10,60,79,91,97,99] else row 0 0 0 4 65 0 false 10 [0,4,40])) else (if i<54 then (if i=52 then row 0 0 0 5 66 0 false 10 [0,4,40] else row 0 0 0 5 67 0 false 10 [0,4,10,40,41]) else (if i=54 then row 0 0 0 5 67 0 false 10 [0,4,6,10,41,60] else row 0 0 0 5 67 0 false 10 [0,4,5,10,41,56,60]))) else (if i<60 then (if i<58 then (if i=56 then row 0 0 0 5 71 0 false 10 [0,4,40,44] else row 0 0 0 5 72 0 false 10 [0,4,40,44]) else (if i=58 then row 0 0 0 5 72 0 false 10 [0,4,6,10,41,44,60] else row 0 0 0 5 72 0 false 10 [0,4,5,10,41,44,56,60])) else (if i<62 then (if i=60 then row 0 0 0 5 75 0 false 10 [0,4,10,40,46,61] else row 0 0 0 5 75 0 false 10 [0,4,40,46,64]) else (if i=62 then row 0 0 0 5 76 0 false 10 [0,4,40,46,50,65] else row 0 0 0 5 76 0 false 10 [0,4,14,40,46,51,65])))))

private def stateAt_64 (i : ℕ) : State :=
(if i<80 then (if i<72 then (if i<68 then (if i<66 then (if i=64 then row 0 0 0 5 76 0 false 10 [0,4,40,46,54,65] else row 0 0 0 5 77 0 false 10 [0,4,10,40,47,71]) else (if i=66 then row 0 0 0 6 81 0 false 10 [0,4,49,60,96] else row 0 0 0 6 88 0 false 10 [0,4,5,40,54])) else (if i<70 then (if i=68 then row 0 0 0 6 88 0 false 10 [0,5,40,44,54] else row 0 0 0 6 88 0 false 10 [0,5,6,10,41,54,60]) else (if i=70 then row 0 0 0 6 88 0 false 10 [0,5,10,41,54,56,60] else row 0 0 0 6 89 0 false 10 [0,4,5,40,44,54]))) else (if i<76 then (if i<74 then (if i=72 then row 0 0 0 6 89 0 false 10 [0,5,10,40,41,44,54] else row 0 0 0 6 89 0 false 10 [0,5,6,10,41,44,54,60]) else (if i=74 then row 0 0 0 6 89 0 false 10 [0,5,10,41,44,54,56,60] else row 0 0 0 6 89 0 false 10 [0,5,6,40,44,54,65])) else (if i<78 then (if i=76 then row 0 0 0 6 89 0 false 10 [0,4,5,40,46,54,65] else row 0 0 0 6 89 0 false 10 [0,5,40,44,46,54,65]) else (if i=78 then row 0 0 0 6 91 0 false 10 [0,5,56,60] else row 0 0 0 6 91 0 false 10 [0,4,5,10,40,56,61])))) else (if i<88 then (if i<84 then (if i<82 then (if i=80 then row 0 0 0 6 91 0 false 10 [0,5,10,40,44,54,56,61] else row 0 0 0 7 98 0 false 10 [0,6,60]) else (if i=82 then row 0 0 0 7 99 0 false 10 [0,4,5,6,40,54,60] else row 0 0 0 7 99 0 false 10 [0,5,6,40,44,54,60])) else (if i<86 then (if i=84 then row 0 0 0 7 99 0 false 10 [0,4,6,10,40,61] else row 0 0 0 7 99 0 false 10 [0,5,6,10,40,44,54,61]) else (if i=86 then row 0 0 0 7 104 0 false 10 [0,4,6,40,64] else row 0 0 0 7 104 0 false 10 [0,5,6,10,40,41,44,54,64]))) else (if i<92 then (if i<90 then (if i=88 then row 0 0 0 8 106 0 false 10 [0,4,6,40,50,65] else row 0 0 0 8 106 0 false 10 [0,4,6,40,54,65]) else (if i=90 then row 0 0 0 8 106 0 false 10 [0,5,6,40,44,54,65] else row 0 0 0 8 107 0 false 10 [0,4,6,40,54,65])) else (if i<94 then (if i=92 then row 0 0 0 8 107 0 false 10 [0,6,40,44,54,65] else row 0 0 0 8 114 0 false 10 [0,4,7,40,70]) else (if i=94 then row 0 0 0 8 115 0 false 10 [0,4,7,40,70] else row 0 0 0 8 116 0 false 10 [0,4,7,10,40,71])))))

private def stateAt_96 (i : ℕ) : State :=
(if i<112 then (if i<104 then (if i<100 then (if i<98 then (if i=96 then row 0 0 1 9 124 0 false 10 [0,4,7,40,64,76] else row 0 0 1 9 125 0 false 10 [0,4,7,10,40,41,64,76]) else (if i=98 then row 0 0 1 9 125 0 false 10 [0,4,7,40,70,77] else row 0 0 1 9 126 0 false 10 [0,4,7,40,70,77])) else (if i<102 then (if i=100 then row 0 0 1 9 129 0 true 10 [0,6,7,10,60,79,91] else row 0 0 1 9 129 0 true 10 [0,7,10,60,79,89,91,96,98]) else (if i=102 then row 0 0 1 9 129 0 true 10 [0,7,10,60,79,91,96,99] else row 0 0 1 9 130 0 true 10 [0,7,60,79,89,96,98]))) else (if i<108 then (if i<106 then (if i=104 then row 0 0 1 9 130 0 true 10 [0,6,7,60,79,90,99] else row 0 0 1 9 130 0 true 10 [0,7,60,79,96,99]) else (if i=106 then row 0 0 1 9 130 0 true 10 [0,6,7,10,60,79,91,97,99] else row 0 0 1 12 163 1 false 10 [0,4,10,40])) else (if i<110 then (if i=108 then row 0 0 1 12 163 1 false 10 [0,5,10,40,44,54] else row 0 0 1 12 163 1 false 10 [0,6,10,60]) else (if i=110 then row 0 0 1 12 163 1 false 10 [0,5,10,56,60] else row 0 0 1 12 163 1 false 10 [0,6,10,40,44,54,65])))) else (if i<120 then (if i<116 then (if i<114 then (if i=112 then row 0 0 1 12 163 1 false 10 [0,4,10,49,60,96] else row 0 0 1 12 164 1 false 10 [0,4,5,10,40,54]) else (if i=114 then row 0 0 1 12 164 1 false 10 [0,5,10,40,44,54] else row 0 0 1 12 164 1 false 10 [0,6,10,60])) else (if i<118 then (if i=116 then row 0 0 1 12 164 1 false 10 [0,5,10,56,60] else row 0 0 1 12 164 1 false 10 [0,4,6,10,40,64]) else (if i=118 then row 0 0 1 12 164 1 false 10 [0,4,6,10,40,50,65] else row 0 0 1 12 164 1 false 10 [0,4,6,10,40,54,65]))) else (if i<124 then (if i<122 then (if i=120 then row 0 0 1 12 164 1 false 10 [0,6,10,40,44,54,65] else row 0 0 1 12 164 1 false 10 [0,4,7,10,40,70]) else (if i=122 then row 0 0 1 12 164 1 false 10 [0,4,7,10,40,64,76] else row 0 0 1 12 164 1 false 10 [0,4,10,49,60,96])) else (if i<126 then (if i=124 then row 0 0 1 12 164 1 true 10 [0,7,10,60,79,89,96,98] else row 0 0 1 12 164 1 true 10 [0,6,7,10,60,79,90,99]) else (if i=126 then row 0 0 1 12 164 1 true 10 [0,7,10,60,79,96,99] else row 0 0 1 12 170 1 false 10 [0,4,10,40])))))

private def stateAt_128 (i : ℕ) : State :=
(if i<144 then (if i<136 then (if i<132 then (if i<130 then (if i=128 then row 0 0 1 12 171 1 false 10 [0,4,10,40,46,64] else row 0 0 1 13 171 1 false 10 [0,4,10,49,60,96]) else (if i=130 then row 0 0 1 13 172 1 false 10 [0,4,5,10,40,54] else row 0 0 1 13 172 1 false 10 [0,5,10,40,44,54])) else (if i<134 then (if i=132 then row 0 0 1 13 172 1 false 10 [0,5,10,56,60] else row 0 0 1 13 173 1 false 10 [0,6,10,60]) else (if i=134 then row 0 0 1 13 174 1 false 10 [0,4,6,10,40,64] else row 0 0 5 49 654 4 false 2 [0,40]))) else (if i<140 then (if i<138 then (if i=136 then row 0 0 5 49 654 4 false 10 [0,4,40] else row 0 0 5 49 654 4 false 10 [0,5,40,44,54]) else (if i=138 then row 0 0 5 49 654 4 false 10 [0,6,40,60] else row 0 0 5 49 654 4 false 10 [0,5,40,56,60])) else (if i<142 then (if i=140 then row 0 0 5 49 654 4 false 10 [0,6,40,44,54,65] else row 0 0 5 49 655 4 false 10 [0,4,40]) else (if i=142 then row 0 0 5 49 655 4 false 10 [0,5,6,10,40,41,44,54,64] else row 0 0 5 49 655 4 false 10 [0,6,40,44,54,65])))) else (if i<152 then (if i<148 then (if i<146 then (if i=144 then row 0 0 5 50 660 4 false 10 [0,4,40] else row 0 0 5 50 661 4 false 10 [0,4,40]) else (if i=146 then row 0 0 5 50 662 4 false 10 [0,4,40,46,50,65] else row 0 0 5 50 662 4 false 10 [0,4,14,40,46,51,65])) else (if i<150 then (if i=148 then row 0 0 5 50 662 4 false 10 [0,4,40,46,54,65] else row 0 0 5 50 662 4 false 10 [0,4,10,40,47,71]) else (if i=150 then row 0 0 5 50 665 4 false 10 [0,4,6,40,50,65] else row 0 0 5 50 665 4 false 10 [0,4,6,40,54,65]))) else (if i<156 then (if i<154 then (if i=152 then row 0 0 5 50 665 4 false 10 [0,6,40,44,54,65] else row 0 0 5 50 665 4 false 10 [0,4,7,40,70]) else (if i=154 then row 0 0 5 50 666 4 false 10 [0,4,7,10,40,71] else row 0 0 5 50 666 4 false 10 [0,4,7,40,64,76])) else (if i<158 then (if i=156 then row 0 0 5 50 666 4 false 10 [0,4,7,40,70,77] else row 0 0 5 50 667 4 false 10 [0,4,7,40,70,77]) else (if i=158 then row 0 0 5 50 670 4 false 10 [0,4,10,40,41] else row 0 0 5 50 670 4 false 10 [0,5,10,40,41,44,54])))))

private def stateAt_160 (i : ℕ) : State :=
(if i<176 then (if i<168 then (if i<164 then (if i<162 then (if i=160 then row 0 0 5 50 670 4 false 10 [0,6,10,41,60] else row 0 0 5 50 670 4 false 10 [0,5,10,41,56,60]) else (if i=162 then row 0 0 5 50 670 4 false 10 [0,6,10,40,41,44,54,65] else row 0 0 5 50 671 4 false 10 [0,4,10,40,41])) else (if i<166 then (if i=164 then row 0 0 5 50 671 4 false 10 [0,5,10,40,41,44,54] else row 0 0 5 50 671 4 false 10 [0,6,10,41,60]) else (if i=166 then row 0 0 5 50 671 4 false 10 [0,5,10,41,56,60] else row 0 0 6 54 719 4 false 10 [0,40,44]))) else (if i<172 then (if i<170 then (if i=168 then row 0 0 6 54 720 4 false 10 [0,4,40,44] else row 0 0 6 54 720 4 false 10 [0,6,40,44,54,65]) else (if i=170 then row 0 0 6 54 721 4 false 10 [0,4,10,40,41,44] else row 0 0 6 54 721 4 false 10 [0,5,10,40,41,44,54])) else (if i<174 then (if i=172 then row 0 0 6 54 721 4 false 10 [0,6,10,41,44,60] else row 0 0 6 54 721 4 false 10 [0,5,10,41,44,56,60]) else (if i=174 then row 0 0 6 54 721 4 false 10 [0,6,10,40,41,44,54,65] else row 0 0 6 54 721 4 false 10 [0,4,7,10,40,44,71])))) else (if i<184 then (if i<180 then (if i<178 then (if i=176 then row 0 0 6 57 752 4 false 10 [0,4,40,46,60] else row 0 0 6 57 752 4 false 10 [0,5,40,44,46,54,60]) else (if i=178 then row 0 0 6 57 753 4 false 10 [0,4,5,40,46,54,60] else row 0 0 6 57 753 4 false 10 [0,5,40,44,46,54,60])) else (if i<182 then (if i=180 then row 0 0 6 57 754 4 false 10 [0,4,10,40,46,61] else row 0 0 6 57 754 4 false 10 [0,5,10,40,44,46,54,61]) else (if i=182 then row 0 0 6 57 759 4 false 10 [0,4,40,46,64] else row 0 0 6 57 759 4 false 10 [0,40,44,46,64]))) else (if i<188 then (if i<186 then (if i=184 then row 0 0 6 57 760 4 false 10 [0,4,40,46,50,65] else row 0 0 6 57 760 4 false 10 [0,4,14,40,46,51,65]) else (if i=186 then row 0 0 6 57 760 4 false 10 [0,5,40,44,46,50,54,65] else row 0 0 6 57 761 4 false 10 [0,4,40,46,54,65])) else (if i<190 then (if i=188 then row 0 0 6 57 761 4 false 10 [0,40,44,46,54,65] else row 0 0 6 58 770 4 false 10 [0,4,10,40,47,71]) else (if i=190 then row 0 0 6 61 811 4 false 10 [0,49,60,96] else row 0 0 6 61 816 4 true 10 [0,19,49,60,91,96,99])))))

private def stateAt_192 (i : ℕ) : State :=
(if i<208 then (if i<200 then (if i<196 then (if i<194 then (if i=192 then row 0 0 6 61 817 4 true 10 [0,19,49,60,91,96,99] else row 0 0 7 62 818 5 false 10 [0,4,40,50]) else (if i=194 then row 0 0 7 62 818 5 false 10 [0,5,40,44,50,54] else row 0 0 7 62 818 5 false 10 [0,6,50,60])) else (if i<198 then (if i=196 then row 0 0 7 62 818 5 false 10 [0,5,50,56,60] else row 0 0 7 62 818 5 false 10 [0,6,40,44,50,54,65]) else (if i=198 then row 0 0 7 62 818 5 false 10 [0,4,49,50,60,96] else row 0 0 7 62 819 5 false 10 [0,4,6,40,50,64]))) else (if i<204 then (if i<202 then (if i=200 then row 0 0 7 62 819 5 false 10 [0,5,6,10,40,41,44,50,54,64] else row 0 0 7 62 819 5 false 10 [0,4,6,40,50,65]) else (if i=202 then row 0 0 7 62 819 5 false 10 [0,6,40,44,50,54,65] else row 0 0 7 62 824 5 false 10 [0,4,40,50])) else (if i<206 then (if i=204 then row 0 0 7 62 824 5 false 10 [0,4,6,10,41,50,60] else row 0 0 7 62 824 5 false 10 [0,4,5,10,41,50,56,60]) else (if i=206 then row 0 0 7 62 825 5 false 10 [0,4,40,44,50] else row 0 0 7 62 825 5 false 10 [0,4,10,40,46,50,61])))) else (if i<216 then (if i<212 then (if i<210 then (if i=208 then row 0 0 7 62 825 5 false 10 [0,4,40,46,50,64] else row 0 0 7 62 825 5 false 10 [0,4,40,46,50,65]) else (if i=210 then row 0 0 7 62 826 5 false 10 [0,4,5,40,50,54] else row 0 0 7 62 826 5 false 10 [0,5,40,44,50,54])) else (if i<214 then (if i=212 then row 0 0 7 62 826 5 false 10 [0,5,6,10,41,50,54,60] else row 0 0 7 62 826 5 false 10 [0,5,10,41,50,54,56,60]) else (if i=214 then row 0 0 7 62 826 5 false 10 [0,4,49,50,60,96] else row 0 0 7 62 827 5 false 10 [0,6,50,60]))) else (if i<220 then (if i<218 then (if i=216 then row 0 0 7 62 827 5 false 10 [0,5,50,56,60] else row 0 0 7 62 827 5 false 10 [0,4,6,10,40,50,61]) else (if i=218 then row 0 0 7 62 827 5 false 10 [0,5,6,10,40,44,50,54,61] else row 0 0 7 62 827 5 false 10 [0,4,5,10,40,50,56,61])) else (if i<222 then (if i=220 then row 0 0 7 62 827 5 false 10 [0,5,10,40,44,50,54,56,61] else row 0 0 7 62 828 5 false 10 [0,4,6,40,50,64]) else (if i=222 then row 0 0 7 62 828 5 false 10 [0,5,6,10,40,41,44,50,54,64] else row 0 0 7 62 828 5 false 10 [0,4,6,40,50,65])))))

private def stateAt_224 (i : ℕ) : State :=
(if i<240 then (if i<232 then (if i<228 then (if i<226 then (if i=224 then row 0 0 7 62 828 5 false 10 [0,6,40,44,50,54,65] else row 0 0 7 63 840 5 false 10 [0,4,14,40,51]) else (if i=226 then row 0 0 7 66 883 5 false 10 [0,4,40,54] else row 0 0 7 66 883 5 false 10 [0,5,40,44,54])) else (if i<230 then (if i=228 then row 0 0 7 66 883 5 false 10 [0,6,40,54,60] else row 0 0 7 66 883 5 false 10 [0,5,40,54,56,60]) else (if i=230 then row 0 0 7 66 883 5 false 10 [0,6,40,44,54,65] else row 0 0 7 67 884 5 false 10 [0,4,40,54]))) else (if i<236 then (if i<234 then (if i=232 then row 0 0 7 67 884 5 false 10 [0,6,40,44,54,65] else row 0 0 7 67 885 5 false 10 [0,4,10,40,41,54]) else (if i=234 then row 0 0 7 67 885 5 false 10 [0,5,10,40,41,44,54] else row 0 0 7 67 885 5 false 10 [0,6,10,41,54,60])) else (if i<238 then (if i=236 then row 0 0 7 67 885 5 false 10 [0,5,10,41,54,56,60] else row 0 0 7 67 885 5 false 10 [0,6,10,40,41,44,54,65]) else (if i=238 then row 0 0 7 67 889 5 false 10 [0,40,44,54] else row 0 0 7 67 890 5 false 10 [0,4,40,44,54])))) else (if i<248 then (if i<244 then (if i<242 then (if i=240 then row 0 0 7 67 890 5 false 10 [0,5,10,40,41,44,54] else row 0 0 7 67 890 5 false 10 [0,6,10,41,44,54,60]) else (if i=242 then row 0 0 7 67 890 5 false 10 [0,5,10,41,44,54,56,60] else row 0 0 7 67 890 5 false 10 [0,6,40,44,54,65])) else (if i<246 then (if i=244 then row 0 0 7 67 893 5 false 10 [0,4,10,40,46,54,61] else row 0 0 7 67 893 5 false 10 [0,5,10,40,44,46,54,61]) else (if i=246 then row 0 0 7 67 893 5 false 10 [0,4,40,46,54,64] else row 0 0 7 67 893 5 false 10 [0,40,44,46,54,64]))) else (if i<252 then (if i<250 then (if i=248 then row 0 0 7 67 894 5 false 10 [0,4,40,46,54,65] else row 0 0 7 67 894 5 false 10 [0,40,44,46,54,65]) else (if i=250 then row 0 0 7 69 916 5 false 10 [0,56,60] else row 0 0 7 69 917 5 false 10 [0,4,5,40,54,56,60])) else (if i<254 then (if i=252 then row 0 0 7 69 917 5 false 10 [0,5,40,44,54,56,60] else row 0 0 7 69 917 5 false 10 [0,4,10,40,56,61]) else (if i=254 then row 0 0 7 69 917 5 false 10 [0,5,10,40,44,54,56,61] else row 0 0 8 72 958 5 true 10 [0,56,58,60,85])))))

private def stateAt_256 (i : ℕ) : State :=
(if i<272 then (if i<264 then (if i<260 then (if i<258 then (if i=256 then row 0 0 8 74 981 6 false 3 [0,60] else row 0 0 8 74 981 6 false 10 [0,4,40,60]) else (if i=258 then row 0 0 8 74 981 6 false 10 [0,5,40,44,54,60] else row 0 0 8 74 982 6 false 10 [0,4,5,40,54,60])) else (if i<262 then (if i=260 then row 0 0 8 74 982 6 false 10 [0,5,40,44,54,60] else row 0 0 8 74 988 6 false 10 [0,4,40,60]) else (if i=262 then row 0 0 8 75 990 6 false 10 [0,4,5,40,54,60] else row 0 0 8 75 990 6 false 10 [0,5,40,44,54,60]))) else (if i<268 then (if i<266 then (if i=264 then row 0 0 8 75 997 6 false 10 [0,4,10,40,61] else row 0 0 8 75 997 6 false 10 [0,5,10,40,44,54,61]) else (if i=266 then row 0 0 8 75 998 6 false 10 [0,4,10,40,61] else row 0 0 8 75 998 6 false 10 [0,5,10,40,44,54,61])) else (if i<270 then (if i=268 then row 0 0 8 79 1047 6 false 10 [0,4,40,64] else row 0 0 8 79 1048 6 false 10 [0,4,10,40,41,64]) else (if i=270 then row 0 0 8 79 1048 6 false 10 [0,5,10,40,41,44,54,64] else row 0 0 9 79 1053 6 false 10 [0,40,44,64])))) else (if i<280 then (if i<276 then (if i<274 then (if i=272 then row 0 0 9 80 1063 6 false 10 [0,4,40,50,65] else row 0 0 9 80 1063 6 false 10 [0,5,40,44,50,54,65]) else (if i=274 then row 0 0 9 80 1064 6 false 10 [0,4,40,50,65] else row 0 0 9 80 1065 6 false 10 [0,4,14,40,51,65])) else (if i<278 then (if i=276 then row 0 0 9 81 1069 6 false 10 [0,4,40,54,65] else row 0 0 9 81 1069 6 false 10 [0,5,40,44,54,65]) else (if i=278 then row 0 0 9 81 1070 6 false 10 [0,4,40,54,65] else row 0 0 9 81 1070 6 false 10 [0,40,44,54,65]))) else (if i<284 then (if i<282 then (if i=280 then row 0 1 9 86 1145 7 false 10 [0,4,40,70] else row 0 1 9 86 1146 7 false 10 [0,4,7,40,70,77]) else (if i=282 then row 0 1 9 87 1156 7 false 10 [0,4,7,40,70] else row 0 1 9 87 1157 7 false 10 [0,4,7,40,70,77])) else (if i<286 then (if i=284 then row 0 1 9 88 1161 7 false 10 [0,4,10,40,71] else row 0 1 9 88 1168 7 false 10 [0,4,14,40,71]) else (if i=286 then row 0 1 10 88 1168 7 false 10 [0,14,40,44,71] else row 0 1 10 94 1249 7 false 10 [0,4,40,64,76])))))

private def stateAt_288 (i : ℕ) : State :=
(if i<304 then (if i<296 then (if i<292 then (if i<290 then (if i=288 then row 0 1 10 94 1250 7 false 10 [0,4,10,40,41,64,76] else row 0 1 10 95 1259 7 false 10 [0,4,40,70,77]) else (if i=290 then row 0 1 10 95 1260 7 false 10 [0,4,7,40,70,77] else row 0 1 10 95 1262 7 false 10 [0,4,14,40,71,77])) else (if i<294 then (if i=292 then row 0 1 11 97 1292 7 true 10 [0,6,60,79,90] else row 0 1 11 97 1292 7 true 10 [0,7,60,79,89,90,96,98]) else (if i=294 then row 0 1 11 97 1292 7 true 10 [0,7,60,79,90,96,99] else row 0 1 11 98 1293 7 true 10 [0,7,60,79,89,90,96,98]))) else (if i<300 then (if i<298 then (if i=296 then row 0 1 11 98 1293 7 true 10 [0,6,7,60,79,90,99] else row 0 1 11 98 1293 7 true 10 [0,7,60,79,90,96,99]) else (if i=298 then row 0 1 11 98 1294 7 true 10 [0,6,10,60,79,91] else row 0 1 11 98 1294 7 true 10 [0,7,10,60,79,89,91,96,98])) else (if i<302 then (if i=300 then row 0 1 11 98 1294 7 true 10 [0,7,10,60,79,91,96,99] else row 0 1 11 98 1295 7 true 10 [0,18,60,79,89,91,96]) else (if i=302 then row 0 1 11 98 1305 7 true 10 [0,60,79,89,96,97,98] else row 0 1 11 98 1305 7 true 10 [0,6,60,79,90,97,99])))) else (if i<312 then (if i<308 then (if i<306 then (if i=304 then row 0 1 11 98 1305 7 true 10 [0,7,60,79,90,96,97,99] else row 0 1 11 98 1305 7 true 10 [0,19,60,79,91,96,97,99]) else (if i=306 then row 0 1 11 98 1305 7 true 10 [0,18,60,79,89,91,96,97,99] else row 0 1 11 98 1305 7 true 10 [0,6,10,60,79,89,91,97,98,99])) else (if i<310 then (if i=308 then row 0 1 11 99 1307 7 true 10 [0,60,79,89,96,98] else row 0 1 11 99 1307 7 true 10 [0,6,60,79,90,99]) else (if i=310 then row 0 1 11 99 1307 7 true 10 [0,7,60,79,90,96,99] else row 0 1 11 99 1307 7 true 10 [0,19,60,79,91,96,99]))) else (if i<316 then (if i<314 then (if i=312 then row 0 1 11 99 1307 7 true 10 [0,18,60,79,89,91,96,99] else row 0 1 11 99 1307 7 true 10 [0,6,10,60,79,89,91,97,98,99]) else (if i=314 then row 0 1 11 99 1308 7 true 10 [0,6,7,60,79,90,99] else row 0 1 11 99 1308 7 true 10 [0,60,79,96,99])) else (if i<318 then (if i=316 then row 0 1 11 99 1308 7 true 10 [0,6,60,79,90,97,99] else row 0 1 11 99 1308 7 true 10 [0,6,10,60,79,91,97,99]) else (if i=318 then row 0 1 13 119 1570 9 false 10 [0,60,96] else row 0 1 13 121 1601 9 true 10 [0,6,10,60,79,91,97])))))

private def stateAt_320 (i : ℕ) : State :=
(if i<336 then (if i<328 then (if i<324 then (if i<322 then (if i=320 then row 0 1 13 121 1601 9 true 10 [0,18,60,79,89,91,96,97] else row 0 1 13 121 1601 9 true 10 [0,7,60,79,89,90,96,97,98]) else (if i=322 then row 0 1 13 121 1601 9 true 10 [0,7,10,60,79,89,91,96,97,98] else row 0 1 13 121 1601 9 true 10 [0,6,7,60,79,90,97,99])) else (if i<326 then (if i=324 then row 0 1 13 121 1601 9 true 10 [0,7,60,79,90,96,97,99] else row 0 1 13 121 1601 9 true 10 [0,7,10,60,79,91,96,97,99]) else (if i=326 then row 0 1 13 121 1602 9 true 10 [0,60,79,89,96,97,98] else row 0 1 13 121 1602 9 true 10 [0,6,60,79,90,97,99]))) else (if i<332 then (if i<330 then (if i=328 then row 0 1 13 121 1602 9 true 10 [0,7,60,79,90,96,97,99] else row 0 1 13 121 1602 9 true 10 [0,19,60,79,91,96,97,99]) else (if i=330 then row 0 1 13 121 1602 9 true 10 [0,18,60,79,89,91,96,97,99] else row 0 1 13 121 1602 9 true 10 [0,6,10,60,79,89,91,97,98,99])) else (if i<334 then (if i=332 then row 0 1 13 121 1603 9 true 10 [0,60,79,89,96,97,98] else row 0 1 13 121 1603 9 true 10 [0,6,60,79,90,97,99]) else (if i=334 then row 0 1 13 121 1603 9 true 10 [0,7,60,79,90,96,97,99] else row 0 1 13 121 1603 9 true 10 [0,19,60,79,91,96,97,99])))) else (if i<344 then (if i<340 then (if i<338 then (if i=336 then row 0 1 13 121 1603 9 true 10 [0,18,60,79,89,91,96,97,99] else row 0 1 13 121 1603 9 true 10 [0,6,10,60,79,89,91,97,98,99]) else (if i=338 then row 0 1 13 122 1618 9 true 10 [0,60,89,96,98] else row 0 1 13 122 1619 9 true 10 [0,60,89,96,98])) else (if i<342 then (if i=340 then row 0 1 13 122 1619 9 true 10 [0,6,60,90,99] else row 0 1 13 122 1619 9 true 10 [0,5,56,60,90,99]) else (if i=342 then row 0 1 13 122 1619 9 true 10 [0,4,49,60,90,96,99] else row 0 1 13 122 1619 9 true 10 [0,7,60,79,90,96,99]))) else (if i<348 then (if i<346 then (if i=344 then row 0 1 13 122 1619 9 true 10 [0,18,56,60,85,89,91,98,99] else row 0 1 13 122 1619 9 true 10 [0,6,10,60,79,89,91,97,98,99]) else (if i=346 then row 0 1 13 122 1620 9 true 10 [0,6,7,60,79,90,99] else row 0 1 13 122 1620 9 true 10 [0,7,60,79,90,96,99])) else (if i<350 then (if i=348 then row 0 1 13 122 1622 9 true 10 [0,18,56,60,85,91,99] else row 0 1 13 122 1622 9 true 10 [0,18,60,89,91,96,99]) else (if i=350 then row 0 1 13 123 1622 9 true 10 [0,19,60,91,96,99] else row 0 1 13 123 1629 9 true 10 [0,60,96,99])))))

private def stateAt_352 (i : ℕ) : State :=
(if i<368 then (if i<360 then (if i<356 then (if i<354 then (if i=352 then row 0 1 13 123 1632 9 true 10 [0,6,60,79,90,97,99] else row 0 1 13 123 1632 9 true 10 [0,6,10,60,79,91,97,99]) else (if i=354 then row 0 1 13 123 1632 9 true 10 [0,7,60,79,90,96,97,99] else row 0 1 13 123 1632 9 true 10 [0,7,10,60,79,91,96,97,99])) else (if i<358 then (if i=356 then row 0 1 13 123 1632 9 true 10 [0,19,60,79,91,96,97,99] else row 0 1 13 123 1632 9 true 10 [0,18,60,79,89,91,96,97,99]) else (if i=358 then row 0 1 13 123 1632 9 true 10 [0,60,79,89,96,97,98,99] else row 0 1 13 123 1634 9 true 10 [0,6,7,60,79,90,99]))) else (if i<364 then (if i<362 then (if i=360 then row 0 1 13 123 1634 9 true 10 [0,18,56,60,85,91,99] else row 0 1 13 123 1634 9 true 10 [0,7,60,79,90,96,99]) else (if i=362 then row 0 1 13 123 1634 9 true 10 [0,19,60,91,96,99] else row 0 1 13 123 1634 9 true 10 [0,18,60,89,91,96,99])) else (if i<366 then (if i=364 then row 0 1 13 123 1635 9 true 10 [0,6,7,60,79,90,99] else row 0 1 13 123 1635 9 true 10 [0,18,56,60,85,91,99]) else (if i=366 then row 0 1 13 123 1635 9 true 10 [0,7,60,79,90,96,99] else row 0 1 13 123 1635 9 true 10 [0,19,60,91,96,99])))) else (if i<376 then (if i<372 then (if i<370 then (if i=368 then row 0 1 13 123 1635 9 true 10 [0,18,60,89,91,96,99] else row 0 1 13 123 1635 9 true 10 [0,6,60,79,90,97,99]) else (if i=370 then row 0 1 13 123 1635 9 true 10 [0,6,10,60,79,91,97,99] else row 0 1 13 123 1635 9 true 10 [0,7,10,60,79,91,96,97,99])) else (if i<374 then (if i=372 then row 0 1 13 123 1635 9 true 10 [0,60,79,89,96,97,98,99] else row 1 1 14 124 1636 0 false 5 [0]) else (if i=374 then row 1 1 14 124 1636 0 false 10 [0,4,40] else row 1 1 14 124 1636 0 false 10 [0,5,40,44,54]))) else (if i<380 then (if i<378 then (if i=376 then row 1 1 14 124 1636 0 false 10 [0,6,60] else row 1 1 14 124 1636 0 false 10 [0,5,56,60]) else (if i=378 then row 1 1 14 124 1636 0 false 10 [0,6,40,44,54,65] else row 1 1 14 124 1636 0 false 10 [0,4,49,60,96])) else (if i<382 then (if i=380 then row 1 1 14 124 1637 0 false 10 [0,4,6,40,64] else row 1 1 14 124 1637 0 false 10 [0,5,6,10,40,41,44,54,64]) else (if i=382 then row 1 1 14 124 1637 0 false 10 [0,4,6,40,50,65] else row 1 1 14 124 1637 0 false 10 [0,4,6,40,54,65])))))

private def stateAt_384 (i : ℕ) : State :=
(if i<400 then (if i<392 then (if i<388 then (if i<386 then (if i=384 then row 1 1 14 124 1637 0 false 10 [0,6,40,44,54,65] else row 1 1 14 124 1637 0 false 10 [0,4,7,40,70]) else (if i=386 then row 1 1 14 124 1637 0 false 10 [0,4,7,10,40,71] else row 1 1 14 124 1642 0 false 10 [0,4,40])) else (if i<390 then (if i=388 then row 1 1 14 124 1642 0 false 10 [0,4,6,10,41,60] else row 1 1 14 124 1642 0 false 10 [0,4,5,10,41,56,60]) else (if i=390 then row 1 1 14 124 1643 0 false 10 [0,4,40,44] else row 1 1 14 124 1643 0 false 10 [0,4,10,40,46,61]))) else (if i<396 then (if i<394 then (if i=392 then row 1 1 14 124 1643 0 false 10 [0,4,40,46,64] else row 1 1 14 124 1643 0 false 10 [0,4,40,46,50,65]) else (if i=394 then row 1 1 14 124 1643 0 false 10 [0,4,14,40,46,51,65] else row 1 1 14 124 1643 0 false 10 [0,4,40,46,54,65])) else (if i<398 then (if i=396 then row 1 1 14 124 1643 0 false 10 [0,4,10,40,47,71] else row 1 1 14 124 1644 0 false 10 [0,4,5,40,54]) else (if i=398 then row 1 1 14 124 1644 0 false 10 [0,5,40,44,54] else row 1 1 14 124 1644 0 false 10 [0,5,6,10,41,54,60])))) else (if i<408 then (if i<404 then (if i<402 then (if i=400 then row 1 1 14 124 1644 0 false 10 [0,5,10,41,54,56,60] else row 1 1 14 124 1644 0 false 10 [0,4,49,60,96]) else (if i=402 then row 1 1 14 124 1645 0 false 10 [0,6,60] else row 1 1 14 124 1645 0 false 10 [0,5,56,60])) else (if i<406 then (if i=404 then row 1 1 14 124 1645 0 false 10 [0,4,6,10,40,61] else row 1 1 14 124 1645 0 false 10 [0,5,6,10,40,44,54,61]) else (if i=406 then row 1 1 14 124 1645 0 false 10 [0,4,5,10,40,56,61] else row 1 1 14 124 1645 0 false 10 [0,5,10,40,44,54,56,61]))) else (if i<412 then (if i<410 then (if i=408 then row 1 1 14 124 1646 0 false 10 [0,4,6,40,64] else row 1 1 14 124 1646 0 false 10 [0,5,6,10,40,41,44,54,64]) else (if i=410 then row 1 1 14 124 1646 0 false 10 [0,4,6,40,50,65] else row 1 1 14 124 1646 0 false 10 [0,4,6,40,54,65])) else (if i<414 then (if i=412 then row 1 1 14 124 1646 0 false 10 [0,6,40,44,54,65] else row 1 1 14 124 1647 0 false 10 [0,4,7,40,70]) else (if i=414 then row 1 1 14 124 1647 0 false 10 [0,4,7,10,40,71] else row 1 1 14 124 1648 0 false 10 [0,4,7,40,64,76])))))

private def stateAt_416 (i : ℕ) : State :=
(if i<432 then (if i<424 then (if i<420 then (if i<418 then (if i=416 then row 1 1 14 124 1648 0 false 10 [0,4,7,40,70,77] else row 1 1 14 124 1648 0 true 10 [0,6,7,10,60,79,91]) else (if i=418 then row 1 1 14 124 1648 0 true 10 [0,7,10,60,79,89,91,96,98] else row 1 1 14 124 1648 0 true 10 [0,7,10,60,79,91,96,99])) else (if i<422 then (if i=420 then row 1 1 14 124 1649 0 true 10 [0,7,60,79,89,96,98] else row 1 1 14 124 1649 0 true 10 [0,6,7,60,79,90,99]) else (if i=422 then row 1 1 14 124 1649 0 true 10 [0,7,60,79,96,99] else row 1 1 14 124 1649 0 true 10 [0,6,7,10,60,79,91,97,99]))) else (if i<428 then (if i<426 then (if i=424 then row 1 1 14 128 1701 0 false 10 [0,4,40] else row 1 1 14 129 1702 0 false 10 [0,4,40]) else (if i=426 then row 1 1 14 129 1703 0 false 10 [0,4,10,40,41] else row 1 1 14 129 1703 0 false 10 [0,4,6,10,41,60])) else (if i<430 then (if i=428 then row 1 1 14 129 1703 0 false 10 [0,4,5,10,41,56,60] else row 1 1 14 129 1707 0 false 10 [0,4,40,44]) else (if i=430 then row 1 1 14 129 1708 0 false 10 [0,4,40,44] else row 1 1 14 129 1708 0 false 10 [0,4,6,10,41,44,60])))) else (if i<440 then (if i<436 then (if i<434 then (if i=432 then row 1 1 14 129 1708 0 false 10 [0,4,5,10,41,44,56,60] else row 1 1 14 129 1711 0 false 10 [0,4,10,40,46,61]) else (if i=434 then row 1 1 14 129 1711 0 false 10 [0,4,40,46,64] else row 1 1 14 129 1712 0 false 10 [0,4,40,46,50,65])) else (if i<438 then (if i=436 then row 1 1 14 129 1712 0 false 10 [0,4,14,40,46,51,65] else row 1 1 14 129 1712 0 false 10 [0,4,40,46,54,65]) else (if i=438 then row 1 1 14 129 1713 0 false 10 [0,4,10,40,47,71] else row 1 1 14 130 1717 0 false 10 [0,4,49,60,96]))) else (if i<444 then (if i<442 then (if i=440 then row 1 1 14 130 1724 0 false 10 [0,4,5,40,54] else row 1 1 14 130 1724 0 false 10 [0,5,40,44,54]) else (if i=442 then row 1 1 14 130 1724 0 false 10 [0,5,6,10,41,54,60] else row 1 1 14 130 1724 0 false 10 [0,5,10,41,54,56,60])) else (if i<446 then (if i=444 then row 1 1 14 130 1725 0 false 10 [0,4,5,40,44,54] else row 1 1 14 130 1725 0 false 10 [0,5,10,40,41,44,54]) else (if i=446 then row 1 1 14 130 1725 0 false 10 [0,5,6,10,41,44,54,60] else row 1 1 14 130 1725 0 false 10 [0,5,10,41,44,54,56,60])))))

private def stateAt_448 (i : ℕ) : State :=
(if i<464 then (if i<456 then (if i<452 then (if i<450 then (if i=448 then row 1 1 14 130 1725 0 false 10 [0,5,6,40,44,54,65] else row 1 1 14 130 1725 0 false 10 [0,4,5,40,46,54,65]) else (if i=450 then row 1 1 14 130 1725 0 false 10 [0,5,40,44,46,54,65] else row 1 1 14 130 1727 0 false 10 [0,5,56,60])) else (if i<454 then (if i=452 then row 1 1 14 130 1727 0 false 10 [0,4,5,10,40,56,61] else row 1 1 14 130 1727 0 false 10 [0,5,10,40,44,54,56,61]) else (if i=454 then row 1 1 14 131 1734 0 false 10 [0,6,60] else row 1 1 14 131 1735 0 false 10 [0,4,5,6,40,54,60]))) else (if i<460 then (if i<458 then (if i=456 then row 1 1 14 131 1735 0 false 10 [0,5,6,40,44,54,60] else row 1 1 14 131 1735 0 false 10 [0,4,6,10,40,61]) else (if i=458 then row 1 1 14 131 1735 0 false 10 [0,5,6,10,40,44,54,61] else row 1 1 14 131 1740 0 false 10 [0,4,6,40,64])) else (if i<462 then (if i=460 then row 1 1 14 131 1740 0 false 10 [0,5,6,10,40,41,44,54,64] else row 1 1 14 132 1742 0 false 10 [0,4,6,40,50,65]) else (if i=462 then row 1 1 14 132 1742 0 false 10 [0,4,6,40,54,65] else row 1 1 14 132 1742 0 false 10 [0,5,6,40,44,54,65])))) else (if i<472 then (if i<468 then (if i<466 then (if i=464 then row 1 1 14 132 1743 0 false 10 [0,4,6,40,54,65] else row 1 1 14 132 1743 0 false 10 [0,6,40,44,54,65]) else (if i=466 then row 1 1 14 132 1750 0 false 10 [0,4,7,40,70] else row 1 1 14 132 1751 0 false 10 [0,4,7,40,70])) else (if i<470 then (if i=468 then row 1 1 14 132 1752 0 false 10 [0,4,7,10,40,71] else row 1 1 15 133 1760 0 false 10 [0,4,7,40,64,76]) else (if i=470 then row 1 1 15 133 1761 0 false 10 [0,4,7,10,40,41,64,76] else row 1 1 15 133 1761 0 false 10 [0,4,7,40,70,77]))) else (if i<476 then (if i<474 then (if i=472 then row 1 1 15 133 1762 0 false 10 [0,4,7,40,70,77] else row 1 1 15 133 1765 0 true 10 [0,6,7,10,60,79,91]) else (if i=474 then row 1 1 15 133 1765 0 true 10 [0,7,10,60,79,89,91,96,98] else row 1 1 15 133 1765 0 true 10 [0,7,10,60,79,91,96,99])) else (if i<478 then (if i=476 then row 1 1 15 133 1766 0 true 10 [0,7,60,79,89,96,98] else row 1 1 15 133 1766 0 true 10 [0,6,7,60,79,90,99]) else (if i=478 then row 1 1 15 133 1766 0 true 10 [0,7,60,79,96,99] else row 1 1 15 133 1766 0 true 10 [0,6,7,10,60,79,91,97,99])))))

private def stateAt_480 (i : ℕ) : State :=
(if i<496 then (if i<488 then (if i<484 then (if i<482 then (if i=480 then row 1 1 15 136 1799 1 false 10 [0,4,10,40] else row 1 1 15 136 1799 1 false 10 [0,5,10,40,44,54]) else (if i=482 then row 1 1 15 136 1799 1 false 10 [0,6,10,60] else row 1 1 15 136 1799 1 false 10 [0,5,10,56,60])) else (if i<486 then (if i=484 then row 1 1 15 136 1799 1 false 10 [0,6,10,40,44,54,65] else row 1 1 15 136 1799 1 false 10 [0,4,10,49,60,96]) else (if i=486 then row 1 1 15 136 1800 1 false 10 [0,4,5,10,40,54] else row 1 1 15 136 1800 1 false 10 [0,5,10,40,44,54]))) else (if i<492 then (if i<490 then (if i=488 then row 1 1 15 136 1800 1 false 10 [0,6,10,60] else row 1 1 15 136 1800 1 false 10 [0,5,10,56,60]) else (if i=490 then row 1 1 15 136 1800 1 false 10 [0,4,6,10,40,64] else row 1 1 15 136 1800 1 false 10 [0,4,6,10,40,50,65])) else (if i<494 then (if i=492 then row 1 1 15 136 1800 1 false 10 [0,4,6,10,40,54,65] else row 1 1 15 136 1800 1 false 10 [0,6,10,40,44,54,65]) else (if i=494 then row 1 1 15 136 1800 1 false 10 [0,4,7,10,40,70] else row 1 1 15 136 1800 1 false 10 [0,4,7,10,40,64,76])))) else (if i<504 then (if i<500 then (if i<498 then (if i=496 then row 1 1 15 136 1800 1 false 10 [0,4,10,49,60,96] else row 1 1 15 136 1800 1 true 10 [0,7,10,60,79,89,96,98]) else (if i=498 then row 1 1 15 136 1800 1 true 10 [0,6,7,10,60,79,90,99] else row 1 1 15 136 1800 1 true 10 [0,7,10,60,79,96,99])) else (if i<502 then (if i=500 then row 1 1 15 136 1806 1 false 10 [0,4,10,40] else row 1 1 15 136 1807 1 false 10 [0,4,10,40,46,64]) else (if i=502 then row 1 1 15 137 1807 1 false 10 [0,4,10,49,60,96] else row 1 1 15 137 1808 1 false 10 [0,4,5,10,40,54]))) else (if i<508 then (if i<506 then (if i=504 then row 1 1 15 137 1808 1 false 10 [0,5,10,40,44,54] else row 1 1 15 137 1808 1 false 10 [0,5,10,56,60]) else (if i=506 then row 1 1 15 137 1809 1 false 10 [0,6,10,60] else row 1 1 15 137 1810 1 false 10 [0,4,6,10,40,64])) else (if i<510 then (if i=508 then row 1 1 15 141 1865 1 false 10 [0,4,14,40] else row 1 1 16 141 1871 1 false 10 [0,14,40,44]) else (if i=510 then row 1 1 16 142 1874 1 false 10 [0,4,14,40,46,60] else row 1 1 16 142 1874 1 false 10 [0,5,14,40,44,46,54,60])))))

private def stateAt_512 (i : ℕ) : State :=
(if i<528 then (if i<520 then (if i<516 then (if i<514 then (if i=512 then row 1 1 16 142 1875 1 false 10 [0,4,14,40,46,64] else row 1 1 16 142 1875 1 false 10 [0,14,40,44,46,64]) else (if i=514 then row 1 1 16 142 1875 1 false 10 [0,4,14,40,46,50,65] else row 1 1 16 142 1875 1 false 10 [0,4,14,40,46,54,65])) else (if i<518 then (if i=516 then row 1 1 16 142 1875 1 false 10 [0,14,40,44,46,54,65] else row 1 1 16 147 1939 1 true 10 [0,18,56,60,85]) else (if i=518 then row 1 1 16 147 1940 1 true 10 [0,18,56,58,60,85] else row 1 1 16 147 1946 1 true 10 [0,18,60,89,96]))) else (if i<524 then (if i<522 then (if i=520 then row 1 1 16 148 1959 1 true 10 [0,19,60,79,89,96,97,98] else row 1 1 16 148 1961 1 true 10 [0,19,60,89,96,98]) else (if i=522 then row 1 1 16 148 1962 1 true 10 [0,19,60,96,99] else row 1 1 16 148 1963 1 true 10 [0,19,60,79,89,96,97,98,99])) else (if i<526 then (if i=524 then row 1 2 19 173 2290 4 false 7 [0,40] else row 1 2 19 173 2290 4 false 10 [0,4,40]) else (if i=526 then row 1 2 19 173 2290 4 false 10 [0,5,40,44,54] else row 1 2 19 173 2290 4 false 10 [0,6,40,60])))) else (if i<536 then (if i<532 then (if i<530 then (if i=528 then row 1 2 19 173 2290 4 false 10 [0,5,40,56,60] else row 1 2 19 173 2290 4 false 10 [0,6,40,44,54,65]) else (if i=530 then row 1 2 19 173 2291 4 false 10 [0,4,40] else row 1 2 19 173 2291 4 false 10 [0,5,6,10,40,41,44,54,64])) else (if i<534 then (if i=532 then row 1 2 19 173 2291 4 false 10 [0,6,40,44,54,65] else row 1 2 19 174 2296 4 false 10 [0,4,40]) else (if i=534 then row 1 2 19 174 2297 4 false 10 [0,4,40] else row 1 2 19 174 2298 4 false 10 [0,4,40,46,50,65]))) else (if i<540 then (if i<538 then (if i=536 then row 1 2 19 174 2298 4 false 10 [0,4,14,40,46,51,65] else row 1 2 19 174 2298 4 false 10 [0,4,40,46,54,65]) else (if i=538 then row 1 2 19 174 2298 4 false 10 [0,4,10,40,47,71] else row 1 2 19 174 2301 4 false 10 [0,4,6,40,50,65])) else (if i<542 then (if i=540 then row 1 2 19 174 2301 4 false 10 [0,4,6,40,54,65] else row 1 2 19 174 2301 4 false 10 [0,6,40,44,54,65]) else (if i=542 then row 1 2 19 174 2301 4 false 10 [0,4,7,40,70] else row 1 2 19 174 2302 4 false 10 [0,4,7,10,40,71])))))

private def stateAt_544 (i : ℕ) : State :=
(if i<560 then (if i<552 then (if i<548 then (if i<546 then (if i=544 then row 1 2 19 174 2302 4 false 10 [0,4,7,40,64,76] else row 1 2 19 174 2302 4 false 10 [0,4,7,40,70,77]) else (if i=546 then row 1 2 19 174 2303 4 false 10 [0,4,7,40,70,77] else row 1 2 19 174 2306 4 false 10 [0,4,10,40,41])) else (if i<550 then (if i=548 then row 1 2 19 174 2306 4 false 10 [0,5,10,40,41,44,54] else row 1 2 19 174 2306 4 false 10 [0,6,10,41,60]) else (if i=550 then row 1 2 19 174 2306 4 false 10 [0,5,10,41,56,60] else row 1 2 19 174 2306 4 false 10 [0,6,10,40,41,44,54,65]))) else (if i<556 then (if i<554 then (if i=552 then row 1 2 19 174 2307 4 false 10 [0,4,10,40,41] else row 1 2 19 174 2307 4 false 10 [0,5,10,40,41,44,54]) else (if i=554 then row 1 2 19 174 2307 4 false 10 [0,6,10,41,60] else row 1 2 19 174 2307 4 false 10 [0,5,10,41,56,60])) else (if i<558 then (if i=556 then row 1 2 20 178 2355 4 false 10 [0,40,44] else row 1 2 20 178 2356 4 false 10 [0,4,40,44]) else (if i=558 then row 1 2 20 178 2356 4 false 10 [0,6,40,44,54,65] else row 1 2 20 178 2357 4 false 10 [0,4,10,40,41,44])))) else (if i<568 then (if i<564 then (if i<562 then (if i=560 then row 1 2 20 178 2357 4 false 10 [0,5,10,40,41,44,54] else row 1 2 20 178 2357 4 false 10 [0,6,10,41,44,60]) else (if i=562 then row 1 2 20 178 2357 4 false 10 [0,5,10,41,44,56,60] else row 1 2 20 178 2357 4 false 10 [0,6,10,40,41,44,54,65])) else (if i<566 then (if i=564 then row 1 2 20 178 2357 4 false 10 [0,4,7,10,40,44,71] else row 1 2 20 181 2388 4 false 10 [0,4,40,46,60]) else (if i=566 then row 1 2 20 181 2388 4 false 10 [0,5,40,44,46,54,60] else row 1 2 20 181 2389 4 false 10 [0,4,5,40,46,54,60]))) else (if i<572 then (if i<570 then (if i=568 then row 1 2 20 181 2389 4 false 10 [0,5,40,44,46,54,60] else row 1 2 20 181 2390 4 false 10 [0,4,10,40,46,61]) else (if i=570 then row 1 2 20 181 2390 4 false 10 [0,5,10,40,44,46,54,61] else row 1 2 20 181 2395 4 false 10 [0,4,40,46,64])) else (if i<574 then (if i=572 then row 1 2 20 181 2395 4 false 10 [0,40,44,46,64] else row 1 2 20 181 2396 4 false 10 [0,4,40,46,50,65]) else (if i=574 then row 1 2 20 181 2396 4 false 10 [0,4,14,40,46,51,65] else row 1 2 20 181 2396 4 false 10 [0,5,40,44,46,50,54,65])))))

private def stateAt_576 (i : ℕ) : State :=
(if i<592 then (if i<584 then (if i<580 then (if i<578 then (if i=576 then row 1 2 20 181 2397 4 false 10 [0,4,40,46,54,65] else row 1 2 20 181 2397 4 false 10 [0,40,44,46,54,65]) else (if i=578 then row 1 2 22 198 2617 6 false 8 [0,60] else row 1 2 22 198 2617 6 false 10 [0,4,40,60])) else (if i<582 then (if i=580 then row 1 2 22 198 2617 6 false 10 [0,5,40,44,54,60] else row 1 2 22 198 2618 6 false 10 [0,4,5,40,54,60]) else (if i=582 then row 1 2 22 198 2618 6 false 10 [0,5,40,44,54,60] else row 1 2 22 198 2624 6 false 10 [0,4,40,60]))) else (if i<588 then (if i<586 then (if i=584 then row 1 2 22 199 2626 6 false 10 [0,4,5,40,54,60] else row 1 2 22 199 2626 6 false 10 [0,5,40,44,54,60]) else (if i=586 then row 1 2 22 199 2633 6 false 10 [0,4,10,40,61] else row 1 2 22 199 2633 6 false 10 [0,5,10,40,44,54,61])) else (if i<590 then (if i=588 then row 1 2 22 199 2634 6 false 10 [0,4,10,40,61] else row 1 2 22 199 2634 6 false 10 [0,5,10,40,44,54,61]) else (if i=590 then row 1 2 22 203 2683 6 false 10 [0,4,40,64] else row 1 2 22 203 2684 6 false 10 [0,4,10,40,41,64])))) else (if i<600 then (if i<596 then (if i<594 then (if i=592 then row 1 2 22 203 2684 6 false 10 [0,5,10,40,41,44,54,64] else row 1 2 23 203 2689 6 false 10 [0,40,44,64]) else (if i=594 then row 1 2 23 204 2699 6 false 10 [0,4,40,50,65] else row 1 2 23 204 2699 6 false 10 [0,5,40,44,50,54,65])) else (if i<598 then (if i=596 then row 1 2 23 204 2700 6 false 10 [0,4,40,50,65] else row 1 2 23 204 2701 6 false 10 [0,4,14,40,51,65]) else (if i=598 then row 1 2 23 205 2705 6 false 10 [0,4,40,54,65] else row 1 2 23 205 2705 6 false 10 [0,5,40,44,54,65]))) else (if i<604 then (if i<602 then (if i=600 then row 1 2 23 205 2706 6 false 10 [0,4,40,54,65] else row 1 2 23 205 2706 6 false 10 [0,40,44,54,65]) else (if i=602 then row 1 2 23 210 2781 7 false 10 [0,4,40,70] else row 1 2 23 210 2782 7 false 10 [0,4,7,40,70,77])) else (if i<606 then (if i=604 then row 1 2 23 211 2792 7 false 10 [0,4,7,40,70] else row 1 2 23 211 2793 7 false 10 [0,4,7,40,70,77]) else (if i=606 then row 1 2 23 212 2797 7 false 10 [0,4,10,40,71] else row 1 2 23 212 2804 7 false 10 [0,4,14,40,71])))))

private def stateAt_608 (i : ℕ) : State :=
(if i<624 then (if i<616 then (if i<612 then (if i<610 then (if i=608 then row 1 2 24 212 2804 7 false 10 [0,14,40,44,71] else row 1 2 24 218 2885 7 false 10 [0,4,40,64,76]) else (if i=610 then row 1 2 24 218 2886 7 false 10 [0,4,10,40,41,64,76] else row 1 2 24 219 2895 7 false 10 [0,4,40,70,77])) else (if i<614 then (if i=612 then row 1 2 24 219 2896 7 false 10 [0,4,7,40,70,77] else row 1 2 24 219 2898 7 false 10 [0,4,14,40,71,77]) else (if i=614 then row 1 2 25 221 2928 7 true 10 [0,6,60,79,90] else row 1 2 25 221 2928 7 true 10 [0,7,60,79,89,90,96,98]))) else (if i<620 then (if i<618 then (if i=616 then row 1 2 25 221 2928 7 true 10 [0,7,60,79,90,96,99] else row 1 2 25 222 2929 7 true 10 [0,7,60,79,89,90,96,98]) else (if i=618 then row 1 2 25 222 2929 7 true 10 [0,6,7,60,79,90,99] else row 1 2 25 222 2929 7 true 10 [0,7,60,79,90,96,99])) else (if i<622 then (if i=620 then row 1 2 25 222 2930 7 true 10 [0,6,10,60,79,91] else row 1 2 25 222 2930 7 true 10 [0,7,10,60,79,89,91,96,98]) else (if i=622 then row 1 2 25 222 2930 7 true 10 [0,7,10,60,79,91,96,99] else row 1 2 25 222 2931 7 true 10 [0,18,60,79,89,91,96])))) else (if i<632 then (if i<628 then (if i<626 then (if i=624 then row 1 2 25 222 2941 7 true 10 [0,60,79,89,96,97,98] else row 1 2 25 222 2941 7 true 10 [0,6,60,79,90,97,99]) else (if i=626 then row 1 2 25 222 2941 7 true 10 [0,7,60,79,90,96,97,99] else row 1 2 25 222 2941 7 true 10 [0,19,60,79,91,96,97,99])) else (if i<630 then (if i=628 then row 1 2 25 222 2941 7 true 10 [0,18,60,79,89,91,96,97,99] else row 1 2 25 222 2941 7 true 10 [0,6,10,60,79,89,91,97,98,99]) else (if i=630 then row 1 2 25 223 2943 7 true 10 [0,60,79,89,96,98] else row 1 2 25 223 2943 7 true 10 [0,6,60,79,90,99]))) else (if i<636 then (if i<634 then (if i=632 then row 1 2 25 223 2943 7 true 10 [0,7,60,79,90,96,99] else row 1 2 25 223 2943 7 true 10 [0,19,60,79,91,96,99]) else (if i=634 then row 1 2 25 223 2943 7 true 10 [0,18,60,79,89,91,96,99] else row 1 2 25 223 2943 7 true 10 [0,6,10,60,79,89,91,97,98,99])) else (if i<638 then (if i=636 then row 1 2 25 223 2944 7 true 10 [0,6,7,60,79,90,99] else row 1 2 25 223 2944 7 true 10 [0,60,79,96,99]) else (if i=638 then row 1 2 25 223 2944 7 true 10 [0,6,60,79,90,97,99] else row 1 2 25 223 2944 7 true 10 [0,6,10,60,79,91,97,99])))))

private def stateAt_640 (i : ℕ) : State :=
(if i<656 then (if i<648 then (if i<644 then (if i<642 then (if i=640 then row 1 2 25 230 3036 8 true 10 [0,56,60,85] else row 1 2 26 230 3040 8 true 10 [0,56,58,60,85]) else (if i=642 then row 1 2 26 230 3042 8 true 10 [0,60,86] else row 1 2 26 235 3101 8 true 10 [0,60,89,96])) else (if i<646 then (if i=644 then row 1 2 26 235 3106 8 true 10 [0,60,89,96,98] else row 1 2 26 235 3106 8 true 10 [0,6,60,89,90,99]) else (if i=646 then row 1 2 26 235 3106 8 true 10 [0,5,56,60,89,90,99] else row 1 2 26 235 3106 8 true 10 [0,7,60,79,89,90,96,99]))) else (if i<652 then (if i<650 then (if i=648 then row 1 2 26 235 3106 8 true 10 [0,18,56,60,85,89,91,98,99] else row 1 2 26 235 3106 8 true 10 [0,6,10,60,79,89,91,97,98,99]) else (if i=650 then row 1 2 26 235 3107 8 true 10 [0,18,56,60,85,89,91,99] else row 1 2 26 235 3107 8 true 10 [0,60,89,96,99])) else (if i<654 then (if i=652 then row 1 2 26 235 3108 8 true 10 [0,6,60,79,89,90,97,99] else row 1 2 26 235 3108 8 true 10 [0,6,10,60,79,89,91,97,99]) else (if i=654 then row 1 2 26 235 3108 8 true 10 [0,7,60,79,89,90,96,97,99] else row 1 2 26 235 3108 8 true 10 [0,7,10,60,79,89,91,96,97,99])))) else (if i<664 then (if i<660 then (if i<658 then (if i=656 then row 1 2 26 235 3108 8 true 10 [0,18,60,79,89,91,96,97,99] else row 1 2 26 235 3108 8 true 10 [0,19,60,79,89,91,96,97,99]) else (if i=658 then row 1 2 26 235 3108 8 true 10 [0,60,79,89,96,97,98,99] else row 1 2 26 235 3108 9 true 10 [0,6,60,90])) else (if i<662 then (if i=660 then row 1 2 26 235 3108 9 true 10 [0,5,56,60,90] else row 1 2 26 235 3108 9 true 10 [0,4,49,60,90,96]) else (if i=662 then row 1 2 26 235 3109 9 true 10 [0,6,7,10,60,79,90,91] else row 1 2 26 235 3109 9 true 10 [0,7,60,79,89,90,96,98]))) else (if i<668 then (if i<666 then (if i=664 then row 1 2 26 235 3109 9 true 10 [0,6,7,60,79,90,99] else row 1 2 26 235 3109 9 true 10 [0,7,60,79,90,96,99]) else (if i=666 then row 1 2 26 236 3121 9 true 10 [0,7,60,79,89,90,96,98] else row 1 2 26 236 3121 9 true 10 [0,6,7,60,79,90,99])) else (if i<670 then (if i=668 then row 1 2 26 236 3121 9 true 10 [0,7,60,79,90,96,99] else row 1 2 26 236 3124 9 true 10 [0,6,10,60,91]) else (if i=670 then row 1 2 26 236 3124 9 true 10 [0,5,10,56,60,91] else row 1 2 26 236 3124 9 true 10 [0,4,10,49,60,91,96])))))

private def stateAt_672 (i : ℕ) : State :=
(if i<688 then (if i<680 then (if i<676 then (if i<674 then (if i=672 then row 1 2 26 236 3124 9 true 10 [0,7,10,60,79,89,91,96,98] else row 1 2 26 236 3124 9 true 10 [0,7,10,60,79,91,96,99]) else (if i=674 then row 1 2 26 236 3125 9 true 10 [0,6,10,60,91] else row 1 2 26 236 3125 9 true 10 [0,5,10,56,60,91])) else (if i<678 then (if i=676 then row 1 2 26 236 3125 9 true 10 [0,4,10,49,60,91,96] else row 1 2 26 237 3138 9 true 10 [0,18,56,60,85,91]) else (if i=678 then row 1 2 26 237 3139 9 true 10 [0,18,60,89,91,96] else row 1 2 26 238 3140 9 true 10 [0,19,60,89,91,96,98]))) else (if i<684 then (if i<682 then (if i=680 then row 1 2 26 238 3141 9 true 10 [0,19,60,91,96,99] else row 1 2 27 243 3206 9 true 10 [0,60,96]) else (if i=682 then row 1 2 27 245 3237 9 true 10 [0,6,10,60,79,91,97] else row 1 2 27 245 3237 9 true 10 [0,18,60,79,89,91,96,97])) else (if i<686 then (if i=684 then row 1 2 27 245 3237 9 true 10 [0,7,60,79,89,90,96,97,98] else row 1 2 27 245 3237 9 true 10 [0,7,10,60,79,89,91,96,97,98]) else (if i=686 then row 1 2 27 245 3237 9 true 10 [0,6,7,60,79,90,97,99] else row 1 2 27 245 3237 9 true 10 [0,7,60,79,90,96,97,99])))) else (if i<696 then (if i<692 then (if i<690 then (if i=688 then row 1 2 27 245 3237 9 true 10 [0,7,10,60,79,91,96,97,99] else row 1 2 27 245 3238 9 true 10 [0,60,79,89,96,97,98]) else (if i=690 then row 1 2 27 245 3238 9 true 10 [0,6,60,79,90,97,99] else row 1 2 27 245 3238 9 true 10 [0,7,60,79,90,96,97,99])) else (if i<694 then (if i=692 then row 1 2 27 245 3238 9 true 10 [0,19,60,79,91,96,97,99] else row 1 2 27 245 3238 9 true 10 [0,18,60,79,89,91,96,97,99]) else (if i=694 then row 1 2 27 245 3238 9 true 10 [0,6,10,60,79,89,91,97,98,99] else row 1 2 27 245 3239 9 true 10 [0,60,79,89,96,97,98]))) else (if i<700 then (if i<698 then (if i=696 then row 1 2 27 245 3239 9 true 10 [0,6,60,79,90,97,99] else row 1 2 27 245 3239 9 true 10 [0,7,60,79,90,96,97,99]) else (if i=698 then row 1 2 27 245 3239 9 true 10 [0,19,60,79,91,96,97,99] else row 1 2 27 245 3239 9 true 10 [0,18,60,79,89,91,96,97,99])) else (if i<702 then (if i=700 then row 1 2 27 245 3239 9 true 10 [0,6,10,60,79,89,91,97,98,99] else row 1 2 27 246 3254 9 true 10 [0,60,89,96,98]) else (if i=702 then row 1 2 27 246 3255 9 true 10 [0,60,89,96,98] else row 1 2 27 246 3255 9 true 10 [0,6,60,90,99])))))

private def stateAt_704 (i : ℕ) : State :=
(if i<720 then (if i<712 then (if i<708 then (if i<706 then (if i=704 then row 1 2 27 246 3255 9 true 10 [0,5,56,60,90,99] else row 1 2 27 246 3255 9 true 10 [0,4,49,60,90,96,99]) else (if i=706 then row 1 2 27 246 3255 9 true 10 [0,7,60,79,90,96,99] else row 1 2 27 246 3255 9 true 10 [0,18,56,60,85,89,91,98,99])) else (if i<710 then (if i=708 then row 1 2 27 246 3255 9 true 10 [0,6,10,60,79,89,91,97,98,99] else row 1 2 27 246 3256 9 true 10 [0,6,7,60,79,90,99]) else (if i=710 then row 1 2 27 246 3256 9 true 10 [0,7,60,79,90,96,99] else row 1 2 27 246 3258 9 true 10 [0,18,56,60,85,91,99]))) else (if i<716 then (if i<714 then (if i=712 then row 1 2 27 246 3258 9 true 10 [0,18,60,89,91,96,99] else row 1 2 27 247 3258 9 true 10 [0,19,60,91,96,99]) else (if i=714 then row 1 2 27 247 3265 9 true 10 [0,60,96,99] else row 1 2 27 247 3268 9 true 10 [0,6,60,79,90,97,99])) else (if i<718 then (if i=716 then row 1 2 27 247 3268 9 true 10 [0,6,10,60,79,91,97,99] else row 1 2 27 247 3268 9 true 10 [0,7,60,79,90,96,97,99]) else (if i=718 then row 1 2 27 247 3268 9 true 10 [0,7,10,60,79,91,96,97,99] else row 1 2 27 247 3268 9 true 10 [0,19,60,79,91,96,97,99])))) else (if i<728 then (if i<724 then (if i<722 then (if i=720 then row 1 2 27 247 3268 9 true 10 [0,18,60,79,89,91,96,97,99] else row 1 2 27 247 3268 9 true 10 [0,60,79,89,96,97,98,99]) else (if i=722 then row 1 2 27 247 3270 9 true 10 [0,6,7,60,79,90,99] else row 1 2 27 247 3270 9 true 10 [0,18,56,60,85,91,99])) else (if i<726 then (if i=724 then row 1 2 27 247 3270 9 true 10 [0,7,60,79,90,96,99] else row 1 2 27 247 3270 9 true 10 [0,19,60,91,96,99]) else (if i=726 then row 1 2 27 247 3270 9 true 10 [0,18,60,89,91,96,99] else row 1 2 27 247 3271 9 true 10 [0,6,7,60,79,90,99]))) else (if i<732 then (if i<730 then (if i=728 then row 1 2 27 247 3271 9 true 10 [0,18,56,60,85,91,99] else row 1 2 27 247 3271 9 true 10 [0,7,60,79,90,96,99]) else (if i=730 then row 1 2 27 247 3271 9 true 10 [0,19,60,91,96,99] else row 1 2 27 247 3271 9 true 10 [0,18,60,89,91,96,99])) else (if i<734 then (if i=732 then row 1 2 27 247 3271 9 true 10 [0,6,60,79,90,97,99] else row 1 2 27 247 3271 9 true 10 [0,6,10,60,79,91,97,99]) else (if i=734 then row 1 2 27 247 3271 9 true 10 [0,7,10,60,79,91,96,97,99] else row 1 2 27 247 3271 9 true 10 [0,60,79,89,96,97,98,99])))))

def stateAt (i : ℕ) : State :=
(if i<352 then (if i<160 then (if i<64 then (if i<32 then stateAt_0 i else stateAt_32 i) else (if i<96 then stateAt_64 i else (if i<128 then stateAt_96 i else stateAt_128 i))) else (if i<256 then (if i<192 then stateAt_160 i else (if i<224 then stateAt_192 i else stateAt_224 i)) else (if i<288 then stateAt_256 i else (if i<320 then stateAt_288 i else stateAt_320 i)))) else (if i<544 then (if i<448 then (if i<384 then stateAt_352 i else (if i<416 then stateAt_384 i else stateAt_416 i)) else (if i<480 then stateAt_448 i else (if i<512 then stateAt_480 i else stateAt_512 i))) else (if i<640 then (if i<576 then stateAt_544 i else (if i<608 then stateAt_576 i else stateAt_608 i)) else (if i<672 then stateAt_640 i else (if i<704 then stateAt_672 i else stateAt_704 i)))))

private def edgeCode_0 (i : ℕ) : ℕ :=
(if i<16 then (if i<8 then (if i<4 then (if i<2 then (if i=0 then 700587860578833774342569984 else 701797966991195021910212609) else (if i=2 then 622172207456440874434562 else 623352800203058193629187)) else (if i<6 then (if i=4 then 624533392949675512823812 else 426716064693354501) else (if i=6 then 699377754166472526774927360 else 619811021963206236045312))) else (if i<12 then (if i<10 then (if i=8 then 620991614709823555239937 else 619811021963206236045312) else (if i=10 then 619811021963206236045312 else 624533392949675512823812)) else (if i<14 then (if i=12 then 619811021963206236045312 else 619811021963206236045312) else (if i=14 then 625713980066793297805312 else 625713982318593111490562)))) else (if i<24 then (if i<20 then (if i<18 then (if i=16 then 625713983444493018333187 else 625713980066793297805312) else (if i=18 then 625713980066793297805312 else 625713980066793297805312)) else (if i<22 then (if i=20 then 625713980066793297805312 else 625713980066793297805312) else (if i=22 then 625713980066793297805312 else 625713980066793297805312))) else (if i<28 then (if i<26 then (if i=24 then 702385901617186393762562048 else 703594827437926923917852673) else (if i=26 then 423338364972826626 else 424464264879669251)) else (if i<30 then (if i=28 then 426716064693354501 else 423338364972826626) else (if i=30 then 424464264879669251 else 421086565159141376)))))

private def edgeCode_32 (i : ℕ) : ℕ :=
(if i<48 then (if i<40 then (if i<36 then (if i<34 then (if i=32 then 422212465065984001 else 421086565159141376) else (if i=34 then 422212465065984001 else 625713986822192738861063)) else (if i<38 then (if i=36 then 626894579568810058055688 else 625713989073992552546313) else (if i=38 then 625713990199892459388938 else 628075174567227190935563))) else (if i<44 then (if i<42 then (if i=40 then 625713992451692273074188 else 625713993577592179916813) else (if i=42 then 625713558980228138663936 else 625713558980228138663936)) else (if i<46 then (if i=44 then 0 else 0) else (if i=46 then 0 else 0)))) else (if i<56 then (if i<52 then (if i<50 then (if i=48 then 0 else 0) else (if i=50 then 0 else 705433008604894733424132110)) else (if i<54 then (if i=52 then 630436361186361736167438 else 630436361186361736167438) else (if i=54 then 630436362312261643010063 else 630436363438161549852688))) else (if i<60 then (if i<58 then (if i=56 then 705434189199893150557011985 else 705434188760792186888388608) else (if i=58 then 630435925463097788071936 else 630435925463097788071936)) else (if i<62 then (if i=60 then 630436365689961363537938 else 630436366815861270380563) else (if i=62 then 631616959562478589575188 else 632797552309095908769813)))))

private def edgeCode_64 (i : ℕ) : ℕ :=
(if i<80 then (if i<72 then (if i<68 then (if i<66 then (if i=64 then 633978145055713227964438 else 635158737802330547159063) else (if i=66 then 451485862643892252 else 706012679101925982365286424)) else (if i<70 then (if i=68 then 707221604922666512520577049 else 449234062830207002) else (if i=70 then 450359962737049627 else 707221604922666512520577048))) else (if i<76 then (if i<74 then (if i=72 then 707221604922666512520577049 else 449234062830207002) else (if i=74 then 450359962737049627 else 448108162923364377)) else (if i<78 then (if i=76 then 446982263016521752 else 448108162923364377) else (if i=78 then 453737662457577502 else 457115362178105377)))) else (if i<88 then (if i<84 then (if i<82 then (if i=80 then 458241262084948002 else 452611762550734877) else (if i=82 then 452611762550734877 else 452611762550734877)) else (if i<86 then (if i=84 then 454863562364420127 else 455989462271262752) else (if i=86 then 459367161991790627 else 460493061898633252))) else (if i<92 then (if i<90 then (if i=88 then 636339345185646655307813 else 637519937932263974502438) else (if i=90 then 638700530678881293697063 else 637519937932263974502438)) else (if i<94 then (if i=92 then 638700530678881293697063 else 639881123425498612891688) else (if i=94 then 639881123425498612891688 else 641061716172115932086313)))))

private def edgeCode_96 (i : ℕ) : ℕ :=
(if i<112 then (if i<104 then (if i<100 then (if i<98 then (if i=96 then 642242308918733251280938 else 642242308918733251280938) else (if i=98 then 643422901665350570475563 else 644603493286067982827563)) else (if i<102 then (if i=100 then 469500261153374252 else 470626161060216877) else (if i=102 then 471752060967059502 else 472877960873902127))) else (if i<108 then (if i<106 then (if i=104 then 474003860780744752 else 475129760687587377) else (if i=106 then 476255660594430002 else 709076313910705403994308608)) else (if i<110 then (if i=108 then 710286420321940751655108608 else 648144799773858973351936) else (if i=110 then 649325391394576385703936 else 650505983015293798055936)))) else (if i<120 then (if i<116 then (if i<114 then (if i=112 then 0 else 711494165549934664491204608) else (if i=114 then 712704271961170012152004608 else 648144799773858973351936)) else (if i<118 then (if i=116 then 649325391394576385703936 else 645783616532424148647936) else (if i=118 then 645783616532424148647936 else 645783616532424148647936))) else (if i<124 then (if i<122 then (if i=120 then 650505983015293798055936 else 645783616532424148647936) else (if i=122 then 645783616532424148647936 else 0)) else (if i<126 then (if i=124 then 0 else 0) else (if i=126 then 0 else 711500068508038251552964608)))))

private def edgeCode_128 (i : ℕ) : ℕ :=
(if i<144 then (if i<136 then (if i<132 then (if i<130 then (if i=128 then 651686574636011210407936 else 0) else (if i=130 then 711500068508038251552964608 else 712710174919273599213764608)) else (if i<134 then (if i=132 then 655228349498163447463936 else 654047757877446035111936) else (if i=134 then 651686574636011210407936 else 656409418500441361088563))) else (if i<140 then (if i<138 then (if i=136 then 656409418500441361088563 else 656409418500441361088563) else (if i=138 then 656409418500441361088563 else 656409418500441361088563)) else (if i<142 then (if i=140 then 656409418500441361088563 else 656409418500441361088563) else (if i=142 then 656409418500441361088563 else 656409418500441361088563)))) else (if i<152 then (if i<148 then (if i<146 then (if i=144 then 713923823583878559519735860 else 713923823583878559519735860) else (if i=146 then 657589532739598272167936 else 657589532739598272167936)) else (if i<150 then (if i=148 then 657589532739598272167936 else 657589532739598272167936) else (if i=150 then 657590011247058680283188 else 657590011247058680283188))) else (if i<156 then (if i<154 then (if i=152 then 658770602867776092635188 else 657590011247058680283188) else (if i=154 then 665854152592080566747188 else 478507460408115252)) else (if i<158 then (if i=156 then 478507460408115252 else 478507460408115252) else (if i=158 then 715135110587860524499730485 else 716345216999095872160530485)))))

private def edgeCode_160 (i : ℕ) : ℕ :=
(if i<176 then (if i<168 then (if i<164 then (if i<162 then (if i=160 then 662312379981728143376438 else 663492972728345462571063) else (if i=162 then 664673562097263061237813 else 715135110587860524499730485)) else (if i<166 then (if i=164 then 716345216999095872160530485 else 662312379981728143376438) else (if i=166 then 663492972728345462571063 else 716893011514486451620282424))) else (if i<172 then (if i<170 then (if i=168 then 716893011515612351527125049 else 484136959942328377) else (if i=170 then 716893011515612351527125049 else 716893011515612351527125049)) else (if i<174 then (if i=172 then 485262859849171002 else 486388759756013627) else (if i=174 then 484136959942328377 else 484136959942328377)))) else (if i<184 then (if i<180 then (if i<178 then (if i=176 then 0 else 0) else (if i=178 then 0 else 0)) else (if i<182 then (if i=180 then 487514659662856252 else 487514659662856252) else (if i=182 then 488640559569698877 else 488640559569698877))) else (if i<188 then (if i<186 then (if i=184 then 489766459476541502 else 490892359383384127) else (if i=186 then 489766459476541502 else 492018259290226752)) else (if i<190 then (if i=188 then 492018259290226752 else 493144159197069377) else (if i=190 then 494270059103912002 else 0)))))

private def edgeCode_192 (i : ℕ) : ℕ :=
(if i<208 then (if i<200 then (if i<196 then (if i<194 then (if i=192 then 0 else 718101936851090021833244672) else (if i=194 then 719310862670704652081692672 else 0)) else (if i<198 then (if i=196 then 0 else 0) else (if i=198 then 0 else 0))) else (if i<204 then (if i<202 then (if i=200 then 0 else 0) else (if i=202 then 0 else 720519788490319282330140672)) else (if i<206 then (if i=204 then 0 else 0) else (if i=206 then 720519788490319282330140672 else 0)))) else (if i<216 then (if i<212 then (if i<210 then (if i=208 then 0 else 0) else (if i=210 then 0 else 0)) else (if i<214 then (if i=212 then 0 else 0) else (if i=214 then 0 else 0))) else (if i<220 then (if i<218 then (if i=216 then 0 else 0) else (if i=218 then 0 else 0)) else (if i<222 then (if i=220 then 0 else 0) else (if i=222 then 0 else 0)))))

private def edgeCode_224 (i : ℕ) : ℕ :=
(if i<240 then (if i<232 then (if i<228 then (if i<226 then (if i=224 then 0 else 721728714309933912578588672) else (if i=226 then 722937640129548542827036672 else 724146565949163173075484672)) else (if i<230 then (if i=228 then 0 else 0) else (if i=230 then 0 else 725355492264173762334687299))) else (if i<236 then (if i<234 then (if i=232 then 496521858917597252 else 725355492264173762334687299) else (if i=234 then 726564418084914292489977924 else 497647758824439877)) else (if i<238 then (if i=236 then 498773658731282502 else 496521858917597252) else (if i=238 then 726564418084914292489977924 else 725355492268677363035799623)))) else (if i<248 then (if i<244 then (if i<242 then (if i=240 then 726564418089417892117348424 else 502151358451810377) else (if i=242 then 503277258358653002 else 504403158265495627)) else (if i<246 then (if i=244 then 0 else 0) else (if i=246 then 0 else 0))) else (if i<252 then (if i<250 then (if i=248 then 505529058172338252 else 506654958079180877) else (if i=250 then 792281625143151156793425526862 else 507780857986023502)) else (if i<254 then (if i=252 then 507780857986023502 else 508906757892866127) else (if i=254 then 510032657799708752 else 793519565181928756210338627584)))))

private def edgeCode_256 (i : ℕ) : ℕ :=
(if i<272 then (if i<264 then (if i<260 then (if i<258 then (if i=256 then 794757505221725295042944303185 else 667034776863895277535313) else (if i=258 then 668215368484612689887313 else 667034265705337570983936)) else (if i<262 then (if i=260 then 668214857326054983335936 else 511158557706551377) else (if i=262 then 669395961231230009081938 else 670576553977847328276563))) else (if i<268 then (if i<266 then (if i=264 then 671757146724464647471188 else 672937739471081966665813) else (if i=266 then 514536257427079252 else 515662157333921877)) else (if i<270 then (if i=268 then 674118332217699285860438 else 516788057240764502) else (if i=270 then 517913957147607127 else 675298407050359457447936)))) else (if i<280 then (if i<276 then (if i<274 then (if i=272 then 676478998671076869799936 else 678840181912511694503936) else (if i=274 then 676479517710933924249688 else 677659590291794282151936)) else (if i<278 then (if i=276 then 520165756961292377 else 521291656868135002) else (if i=278 then 680021295950785881833563 else 681201888697403201028188))) else (if i<284 then (if i<282 then (if i=280 then 524669356588662877 else 524669356588662877) else (if i=282 then 525795256495505502 else 525795256495505502)) else (if i<286 then (if i=284 then 526921156600528991 else 0) else (if i=286 then 0 else 528047056309190752)))))

private def edgeCode_288 (i : ℕ) : ℕ :=
(if i<304 then (if i<296 then (if i<292 then (if i<290 then (if i=288 then 529172956216033377 else 530298856122876002) else (if i=290 then 531424756029718627 else 0)) else (if i<294 then (if i=292 then 0 else 0) else (if i=294 then 0 else 0))) else (if i<300 then (if i<298 then (if i=296 then 0 else 0) else (if i=298 then 532550655936561252 else 533676555843403877)) else (if i<302 then (if i=300 then 534802455750246502 else 0) else (if i=302 then 535928355657089127 else 537054255563931752)))) else (if i<312 then (if i<308 then (if i<306 then (if i=304 then 538180155470774377 else 0) else (if i=306 then 0 else 539306055377617002)) else (if i<310 then (if i=308 then 535928355657089127 else 537054255563931752) else (if i=310 then 538180155470774377 else 0))) else (if i<316 then (if i<314 then (if i=312 then 0 else 539306055377617002) else (if i=314 then 537054255563931752 else 538180155470774377)) else (if i<318 then (if i=316 then 537054255563931752 else 539306055377617002) else (if i=318 then 795995445260499516760336105472 else 0)))))

private def edgeCode_320 (i : ℕ) : ℕ :=
(if i<336 then (if i<328 then (if i<324 then (if i<322 then (if i=320 then 0 else 0) else (if i=322 then 0 else 0)) else (if i<326 then (if i=324 then 0 else 0) else (if i=326 then 0 else 0))) else (if i<332 then (if i<330 then (if i=328 then 0 else 0) else (if i=330 then 0 else 0)) else (if i<334 then (if i=332 then 0 else 0) else (if i=334 then 0 else 0)))) else (if i<344 then (if i<340 then (if i<338 then (if i=336 then 0 else 0) else (if i=338 then 797233385299784897035036000256 else 797233385299784897035036000256)) else (if i<342 then (if i=340 then 798471325339070277309935124480 else 799709265378355657584834248704) else (if i=342 then 0 else 800947205417641037859733372928))) else (if i<348 then (if i<346 then (if i=344 then 802185145456926418134632497152 else 803423085496211798409531621376) else (if i=346 then 798471325339070277309935124480 else 800947205417641037859733372928)) else (if i<350 then (if i=348 then 804661025535497178684430745600 else 805898965574782558959329869824) else (if i=350 then 805898965574782558959530147840 else 805898965574782558959329869824)))))

private def edgeCode_352 (i : ℕ) : ℕ :=
(if i<368 then (if i<360 then (if i<356 then (if i<354 then (if i=352 then 807136905614067939234228994048 else 808374845653353319509128118272) else (if i=354 then 809612785692638699784027242496 else 810850725731924080058926366720)) else (if i<358 then (if i=356 then 813326605810494840608724615168 else 812088665771209460333825490944) else (if i=358 then 814564545849780220883623739392 else 0))) else (if i<364 then (if i<362 then (if i=360 then 0 else 0) else (if i=362 then 201326592 else 0)) else (if i<366 then (if i=364 then 0 else 0) else (if i=366 then 0 else 201326592)))) else (if i<376 then (if i<372 then (if i<370 then (if i=368 then 0 else 0) else (if i=370 then 0 else 0)) else (if i<374 then (if i=372 then 0 else 0) else (if i=374 then 540431955486834795 else 541557855394725996))) else (if i<380 then (if i<378 then (if i=376 then 815802485889608284913825480813 else 817040425928894791088632496238) else (if i=378 then 544935555118399599 else 818278365968182423163347402864)) else (if i<382 then (if i=380 then 540431955486834795 else 203423744) else (if i=382 then 540431955486834795 else 540431955486834795)))))

private def edgeCode_384 (i : ℕ) : ℕ :=
(if i<400 then (if i<392 then (if i<388 then (if i<386 then (if i=384 then 544935555118399599 else 540431955284459627) else (if i=386 then 0 else 727773343408007064023203840)) else (if i<390 then (if i=388 then 204472320 else 205520896) else (if i=390 then 727773343408007064023203840 else 202375168))) else (if i<396 then (if i<394 then (if i=392 then 202375168 else 202375168) else (if i=394 then 202375168 else 202375168)) else (if i<398 then (if i=396 then 727773343408007063820828672 else 547187354927890545) else (if i=398 then 548313254835781746 else 204472320)))) else (if i<408 then (if i<404 then (if i<402 then (if i=400 then 205520896 else 558446354001559675) else (if i=402 then 549439154743672947 else 550565054651564148)) else (if i<406 then (if i=404 then 202375168 else 203423744) else (if i=406 then 202375168 else 203423744))) else (if i<412 then (if i<410 then (if i=408 then 551690954561552501 else 209715200) else (if i=410 then 552816854470492278 else 553942754377334903)) else (if i<414 then (if i=412 then 555068654285226104 else 556194553980256377) else (if i=414 then 0 else 557320453887099002)))))

private def edgeCode_416 (i : ℕ) : ℕ :=
(if i<432 then (if i<424 then (if i<420 then (if i<418 then (if i=416 then 728982269783816248049533049 else 819516306006921741983220236288) else (if i=418 then 820754246046207122258119360512 else 823230126124777882807917608960)) else (if i<422 then (if i=420 then 820754246046766694511820144764 else 821992186086053200686626111613) else (if i=422 then 823230126125339706861432078462 else 821992186085492502533018484736))) else (if i<428 then (if i<426 then (if i=424 then 562949953634173055 else 212860928) else (if i=426 then 212860928 else 213909504)) else (if i<430 then (if i=428 then 214958080 else 562949953637318783) else (if i=430 then 562949953421312127 else 0)))) else (if i<440 then (if i<436 then (if i<434 then (if i=432 then 0 else 217055232) else (if i=434 then 564075853546258560 else 219152384)) else (if i<438 then (if i=436 then 219152384 else 219152384) else (if i=438 then 0 else 565201753459392641))) else (if i<444 then (if i<442 then (if i=440 then 566327653362040962 else 567453553269932163) else (if i=442 then 222298112 else 223346688)) else (if i<446 then (if i=444 then 567453553269932163 else 221249536) else (if i=446 then 222298112 else 223346688)))))

private def edgeCode_448 (i : ℕ) : ℕ :=
(if i<464 then (if i<456 then (if i<452 then (if i<450 then (if i=448 then 567453553269932163 else 566327653362040962) else (if i=450 then 567453553269932163 else 568579453182017668)) else (if i<454 then (if i=452 then 229638144 else 230686720) else (if i=454 then 569705353087811717 else 569705353087811717))) else (if i<460 then (if i<458 then (if i=456 then 569705353087811717 else 227540992) else (if i=458 then 228589568 else 570831253000945798)) else (if i<462 then (if i=460 then 232783872 else 233832448) else (if i=462 then 233832448 else 234881024)))) else (if i<472 then (if i<468 then (if i<466 then (if i=464 then 233832448 else 234881024) else (if i=466 then 730191195047236324317724672 else 730191195047236324317724672)) else (if i<470 then (if i=468 then 730191195047236324317724672 else 0) else (if i=470 then 0 else 731400120866850954566172672))) else (if i<476 then (if i<474 then (if i=472 then 731400120866850954566172672 else 0) else (if i=474 then 0 else 0)) else (if i<478 then (if i=476 then 824468066164063263082816733184 else 825706006203348643357715857408) else (if i=478 then 826943946242634023632614981632 else 825706006203348643357715857408)))))

private def edgeCode_480 (i : ℕ) : ℕ :=
(if i<496 then (if i<488 then (if i<484 then (if i<482 then (if i=480 then 732609046686465584814620672 else 0) else (if i=482 then 828181886281919403907514105856 else 829419826321204784182413230080)) else (if i<486 then (if i=484 then 0 else 830657766360490164457312354304) else (if i=486 then 0 else 0))) else (if i<492 then (if i<490 then (if i=488 then 828181886281919403907514105856 else 829419826321204784182413230080) else (if i=490 then 0 else 0)) else (if i<494 then (if i=492 then 0 else 0) else (if i=494 then 732609046686465584814620672 else 0)))) else (if i<504 then (if i<500 then (if i<498 then (if i=496 then 830657766360490164457312354304 else 831895706399775544732211478528) else (if i=498 then 828181886281919403907514105856 else 833133646439060925007110602752)) else (if i<502 then (if i=500 then 0 else 0) else (if i=502 then 836847466556917065831807975424 else 0))) else (if i<508 then (if i<506 then (if i=504 then 0 else 835609526517631685556908851200) else (if i=506 then 834371586478346305282009726976 else 0)) else (if i<510 then (if i=508 then 733817972506080215298998272 else 735026898325694845311516672) else (if i=510 then 0 else 0)))))

private def edgeCode_512 (i : ℕ) : ℕ :=
(if i<528 then (if i<520 then (if i<516 then (if i<514 then (if i=512 then 0 else 0) else (if i=514 then 0 else 0)) else (if i<518 then (if i=516 then 0 else 838085406596202446106707099648) else (if i=518 then 838085406596202446106707099648 else 839323346635487826381606223872))) else (if i<524 then (if i<522 then (if i=520 then 840561286674773206656505348096 else 840561286674773206656505348096) else (if i=522 then 841799226714058586931404472320 else 841799226714058586931404472320)) else (if i<526 then (if i=524 then 0 else 236978176) else (if i=526 then 238026752 else 239075328)))) else (if i<536 then (if i<532 then (if i<530 then (if i=528 then 240123904 else 241172480) else (if i=530 then 236978176 else 238026752)) else (if i<534 then (if i=532 then 241172480 else 571957152918274048) else (if i=534 then 571957152918274048 else 571957152676052992))) else (if i<540 then (if i<538 then (if i=536 then 0 else 571957152676052992) else (if i=538 then 0 else 242221056)) else (if i<542 then (if i=540 then 242221056 else 243269632) else (if i=542 then 0 else 0)))))

private def edgeCode_544 (i : ℕ) : ℕ :=
(if i<560 then (if i<552 then (if i<548 then (if i<546 then (if i=544 then 0 else 0) else (if i=546 then 0 else 244318208)) else (if i<550 then (if i=548 then 245366784 else 246415360) else (if i=550 then 247463936 else 248512512))) else (if i<556 then (if i<554 then (if i=552 then 244318208 else 245366784) else (if i=554 then 246415360 else 247463936)) else (if i<558 then (if i=556 then 573083052832456704 else 573083052833505280) else (if i=558 then 254803968 else 250609664)))) else (if i<568 then (if i<564 then (if i<562 then (if i=560 then 251658240 else 252706816) else (if i=562 then 253755392 else 254803968)) else (if i<566 then (if i=564 then 0 else 574208952489738240) else (if i=566 then 575334852396580864 else 574208952489738240))) else (if i<572 then (if i<570 then (if i=568 then 575334852396580864 else 255852544) else (if i=570 then 256901120 else 576460752561373184)) else (if i<574 then (if i=572 then 577586652469264384 else 578712552377155584) else (if i=574 then 260046848 else 580964352191889408)))))

private def edgeCode_576 (i : ℕ) : ℕ :=
(if i<592 then (if i<584 then (if i<580 then (if i<578 then (if i=576 then 579838452283998208 else 580964352191889408) else (if i=578 then 843037166753344316851263373312 else 262144000)) else (if i<582 then (if i=580 then 262144000 else 0) else (if i=582 then 0 else 262144000))) else (if i<588 then (if i<586 then (if i=584 then 263192576 else 264241152) else (if i=586 then 265289728 else 266338304)) else (if i<590 then (if i=588 then 265289728 else 266338304) else (if i=590 then 736235824145309475559964672 else 737444749964924105808412672)))) else (if i<600 then (if i<596 then (if i<594 then (if i=592 then 0 else 0) else (if i=594 then 0 else 0)) else (if i<598 then (if i=596 then 0 else 0) else (if i=598 then 0 else 0))) else (if i<604 then (if i<602 then (if i=600 then 0 else 0) else (if i=602 then 738653675784538736056860672 else 738653675784538736056860672)) else (if i<606 then (if i=604 then 739862601604153366305308672 else 739862601604153366305308672) else (if i=606 then 0 else 741071527423767996553756672)))))

private def edgeCode_608 (i : ℕ) : ℕ :=
(if i<624 then (if i<616 then (if i<612 then (if i<610 then (if i=608 then 0 else 0) else (if i=610 then 0 else 0)) else (if i<614 then (if i=612 then 0 else 0) else (if i=614 then 0 else 0))) else (if i<620 then (if i<618 then (if i=616 then 0 else 846750986871200460974233485312) else (if i=618 then 849226866949771223723054989312 else 850464806989056605097465741312)) else (if i<622 then (if i=620 then 844275106792629698225411981312 else 847988926910485842348644237312) else (if i=622 then 851702747028341986471876493312 else 845513046831915079599822733312)))) else (if i<632 then (if i<628 then (if i<626 then (if i=624 then 852940687067627367846287245312 else 854178627106912749220697997312) else (if i=626 then 855416567146198130595108749312 else 856654507185483511969519501312)) else (if i<630 then (if i=628 then 857892447224768893343930253312 else 859130387264054274718341005312) else (if i=630 then 860368327303339656092751757312 else 861606267342625037467162509312))) else (if i<636 then (if i<634 then (if i=632 then 862844207381910418841573261312 else 864082147421195800215984013312) else (if i=634 then 865320087460481181590394765312 else 866558027499766562964805517312)) else (if i<638 then (if i=636 then 0 else 0) else (if i=638 then 0 else 0)))))

private def edgeCode_640 (i : ℕ) : ℕ :=
(if i<656 then (if i<648 then (if i<644 then (if i<642 then (if i=640 then 582090252105023488 else 583216151744479232) else (if i=642 then 0 else 867795967539636286390867591168)) else (if i<646 then (if i=644 then 869033907578921667765278343168 else 870271847617622707088037773312) else (if i=646 then 871509787656908088462448525312 else 869033907578337325713627021312))) else (if i<652 then (if i<650 then (if i=648 then 875223607774764232585680781312 else 876461547814049613960091533312) else (if i=650 then 875223607774764232585680781312 else 869033907578921667765278343168)) else (if i<654 then (if i=652 then 870271847617622707088037773312 else 876461547814049613960091533312) else (if i=654 then 869033907578337325713627021312 else 869033907578337325713627021312)))) else (if i<664 then (if i<660 then (if i<658 then (if i=656 then 869033907578337325713627021312 else 869033907578337325713627021312) else (if i=658 then 869033907578921667765278343168 else 871014128070866089714839977984)) else (if i<662 then (if i=660 then 871509787656908088462448525312 else 872747727696193469836859277312) else (if i=662 then 871014128070866089714839977984 else 869777396957400322970677673984))) else (if i<668 then (if i<666 then (if i=664 then 871014128070866089714839977984 else 874730366040361463098569129984) else (if i=666 then 879683335123322603226460585984 else 878446604009856836482298281984)) else (if i<670 then (if i=668 then 879685752974961832486957481984 else 749534008161070408292892672) else (if i=670 then 0 else 0)))))

private def edgeCode_672 (i : ℕ) : ℕ :=
(if i<688 then (if i<680 then (if i<676 then (if i<674 then (if i=672 then 750742933980685038541340672 else 751951859800299668789788672) else (if i=674 then 749534008161070408292892672 else 0)) else (if i<678 then (if i=676 then 0 else 880175367931905758083323789312) else (if i=678 then 882166468756811053756772777984 else 882651248010476520832145293312))) else (if i<684 then (if i<682 then (if i=680 then 882651248010476520832145293312 else 883889188049761902206556045312) else (if i=682 then 886365068128332664955377549312 else 891316828285474190453020557312)) else (if i<686 then (if i=684 then 892554768324759567429384798208 else 892554768324759571827431309312) else (if i=686 then 885127128089047283580966797312 else 887603008167618046329788301312)))) else (if i<696 then (if i<692 then (if i<690 then (if i=688 then 888840948206903427704199053312 else 893309138036784568708276158464) else (if i=690 then 885882706726306427140501929984 else 888359795730696804519571881984)) else (if i<694 then (if i=692 then 890836884735087181898641833984 else 892076033700192177903301033984) else (if i=694 then 887125482468870267035906473984 else 893309138036784568708276158464))) else (if i<700 then (if i<698 then (if i=696 then 885882706726306427140501929984 else 888359795730696804519571881984) else (if i=698 then 890836884735087181898641833984 else 892076033700192177903301033984)) else (if i<702 then (if i=700 then 887125482468870267035906473984 else 761623266943810562242379776) else (if i=702 then 761623266943810562242379776 else 762832192176831341025820672)))))

private def edgeCode_704 (i : ℕ) : ℕ :=
(if i<720 then (if i<712 then (if i<708 then (if i<706 then (if i=704 then 0 else 0) else (if i=706 then 764041117996445971274268672 else 0)) else (if i<710 then (if i=708 then 767667895455289862019612672 else 893792708364044953201842061312) else (if i=710 then 896268588442615715950663565312 else 895030648403330334576252813312))) else (if i<716 then (if i<714 then (if i=712 then 899510927490822153931256233984 else 898271778525717157926597033984) else (if i=714 then 770085747682238873888358400 else 906943403429812900698714537984)) else (if i<718 then (if i=716 then 908182552394917896703373737984 else 903228374386137141945233833984) else (if i=718 then 909418074582564048817287593984 else 904466314425422523319644585984)))) else (if i<728 then (if i<724 then (if i<722 then (if i=720 then 905704254464707904694055337984 else 910656014622437149943070195712) else (if i=722 then 900751285381746764566163881984 else 901220348599757241448306573312)) else (if i<726 then (if i=724 then 903228374386137141945233833984 else 904466314425422523319644585984) else (if i=726 then 905704254464707904694055337984 else 900751285381746764566163881984))) else (if i<732 then (if i<730 then (if i=728 then 901220348599757241448306573312 else 903228374386137141945233833984) else (if i=730 then 904466314425422523319644585984 else 905704254464707904694055337984)) else (if i<734 then (if i=732 then 906943403429812900698714537984 else 908182552394917896703373737984) else (if i=734 then 909418074582564048817287593984 else 910656014622438275842977038336)))))

def edgeCode (i : ℕ) : ℕ :=
(if i<352 then (if i<160 then (if i<64 then (if i<32 then edgeCode_0 i else edgeCode_32 i) else (if i<96 then edgeCode_64 i else (if i<128 then edgeCode_96 i else edgeCode_128 i))) else (if i<256 then (if i<192 then edgeCode_160 i else (if i<224 then edgeCode_192 i else edgeCode_224 i)) else (if i<288 then edgeCode_256 i else (if i<320 then edgeCode_288 i else edgeCode_320 i)))) else (if i<544 then (if i<448 then (if i<384 then edgeCode_352 i else (if i<416 then edgeCode_384 i else edgeCode_416 i)) else (if i<480 then edgeCode_448 i else (if i<512 then edgeCode_480 i else edgeCode_512 i))) else (if i<640 then (if i<576 then edgeCode_544 i else (if i<608 then edgeCode_576 i else edgeCode_608 i)) else (if i<672 then edgeCode_640 i else (if i<704 then edgeCode_672 i else edgeCode_704 i)))))

def nextID (i d : ℕ) := edgeCode i / 1024^d % 1024
def num : ℕ := 736
def initialID : ℕ := 6
private def verify (i : ℕ) := goodEnd (stateAt i) && (List.range 10).all fun d =>
  let j := nextID i d
  !(allowed (stateAt i) d) || (decide (j<num) && covers (stateAt i) (stateAt j) d)
theorem initial_correct : stateAt initialID = start := rfl
theorem initial_lt : initialID<num := by decide
private theorem verify_block : ∀ b : Fin 46, ((List.range 16).all (fun j => verify (b.val*16+j)))=true := by
  intro b
  fin_cases b <;> decide +kernel
theorem verify_all (i : ℕ) (hi : i<num) : goodEnd (stateAt i)=true ∧
    ∀ d<10, allowed (stateAt i) d=true → nextID i d<num ∧ covers (stateAt i) (stateAt (nextID i d)) d=true := by
  have hb := verify_block ⟨i/16,by change i<736 at hi; omega⟩
  have hv := List.all_eq_true.mp hb (i%16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [show i/16*16+i%16=i by omega] at hv
  obtain ⟨hc,hd⟩:=Bool.and_eq_true_iff.mp hv
  refine ⟨hc,?_⟩
  intro d dlt ha
  have r:=List.all_eq_true.mp hd d (List.mem_range.mpr dlt)
  simpa [ha] using r
end McCarty.Nine

namespace McCarty.Nine

def win (x i : ℕ) := 100*(2*x)/10^i%100
def prevDigit (x i : ℕ) := 10*(2*x)/10^i%10
def dig (x i : ℕ) := x/10^i%10
def phase (x i : ℕ) := if i=0 then 11 else if i=1 then x%10 else 10

structure At (x i : ℕ) (s : State) : Prop where
  carry : ∀ m, mult m*(x/10^i)+s.carry m=(mult m*x)/10^i
  prev : s.prev=prevDigit x i
  flag : s.nine=true ↔ ∃ j < i, dig x j=9
  tag : s.tag=phase x i
  hist : ∀ v∈s.hist, ∃ j ≤ i, win x j=v

theorem at_start (x : ℕ) : At x 0 start := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro m; fin_cases m <;> simp [start,row]
  · simp [start,row,prevDigit]
  · simp [start,row]
  · simp [start,row,phase]
  · simp [start,row,win]

theorem digit_column {x i : ℕ} {s : State} (h : At x i s) (m : Fin 5) :
    column s (dig x i) m%10=dig (mult m*x) i := by
  have e := h.carry m
  unfold column dig
  rw [←e]
  exact ((Nat.mod_modEq (x/10^i) 10).mul_left (mult m)).add_right (s.carry m)

theorem carry_next {x i : ℕ} {s : State} (h : At x i s) (m : Fin 5) :
    mult m*(x/10^(i+1))+(column s (dig x i) m)/10=(mult m*x)/10^(i+1) := by
  simp only [pow_succ,←Nat.div_div_eq_div_mul]
  rw [←h.carry m]
  let q:=x/10^i
  change mult m*(q/10)+(mult m*(q%10)+s.carry m)/10=(mult m*q+s.carry m)/10
  have he : mult m*q = mult m*(q%10) + 10*(mult m*(q/10)) := by
    conv_lhs => rw [←Nat.mod_add_div q 10]
    ring
  rw [he,show mult m*(q%10)+10*(mult m*(q/10))+s.carry m=10*(mult m*(q/10))+(mult m*(q%10)+s.carry m) by omega,
    Nat.mul_add_div (by decide : 0<10)]

private theorem ten_shift (a i : ℕ) : 10*a/10^(i+1) = a/10^i := by
  rw [pow_succ',Nat.mul_div_mul_left _ _ (by decide : 0<10)]

theorem prev_next (x i : ℕ) : prevDigit x (i+1)=dig (2*x) i := by
  simp only [prevDigit,dig,ten_shift]

theorem win_next (x i : ℕ) : win x (i+1) = 10*dig (2*x) i+prevDigit x i := by
  unfold win dig prevDigit
  rw [show 100*(2*x)=10*(10*(2*x)) by ring,ten_shift]
  have eq : (10*(2*x)/10^i)/10=(2*x)/10^i := by
    rw [Nat.div_div_eq_div_mul,←pow_succ,ten_shift]
  omega

theorem safe_iff (v : ℕ) : safe v=true ↔ v%10≠2 ∧ v%10≠3 := by simp [safe]

private theorem clean_safe {n : ℕ} (h : Clean n) (i : ℕ) : safe (n/10^i)=true :=
  (safe_iff _).2 (clean_digit h i)

theorem tag_allowed {x : ℕ} (hu : x%10≠0) (hs : Clean (x*x)) (i : ℕ) :
    tagOK (phase x i) (dig x i)=true := by
  cases i with
  | zero =>
    simp only [phase,dig,pow_zero,Nat.div_one,tagOK]
    have e : x%10*(x%10)%10=x*x%10 := (Nat.mul_mod x x 10).symm
    have hh:=clean_digit hs 0
    simp only [pow_zero,Nat.div_one] at hh
    simp [hu,safe,e,hh.1,hh.2]
  | succ i =>
    cases i with
    | zero =>
      have ll:=Nat.mod_lt x (by decide : 0<10)
      have hh:=clean_digit hs 1
      simp only [pow_one] at hh
      have eq : 10*(x/10%10)+x%10=x%100 := by omega
      have eq' : (x%100)^2%100=x*x%100 := by rw [pow_two]; exact (Nat.mul_mod x x 100).symm
      change tagOK (x%10) (x/10%10)=true
      rw [tagOK,if_neg (by omega),if_pos ll,eq,safe_iff]
      omega
    | succ i => simp [phase,tagOK]
      
theorem tag_next (x i : ℕ) : tagAfter (phase x i) (dig x i)=phase x (i+1) := by
  cases i with
  | zero => simp [phase,dig,tagAfter]
  | succ i =>
    cases i with
    | zero => have := Nat.mod_lt x (by decide : 0<10); simp [phase,tagAfter,show x%10≠11 by omega]
    | succ i => simp [phase,tagAfter]

end McCarty.Nine

namespace McCarty.Nine

def Windows (x : ℕ) := ∀ a b : ℕ, a<b → ∃ c : ℕ, c≤1 ∧
  (win x a+win x b+c)/10%10≠2 ∧ (win x a+win x b+c)/10%10≠3

theorem window_eq {x i : ℕ} {s : State} (h : At x i s) :
    window s (dig x i) = win x (i+1) := by
  rw [window,h.prev,digit_column h,win_next]; rfl

theorem allowed_at {x i : ℕ} {s : State} (h : At x i s) (hu : x%10≠0)
    (hm : ∀ m ∈ ([2,3,28,248,3272] : List ℕ), Clean (m*x)) (hs : Clean (x*x)) (hw : Windows x) :
    allowed s (dig x i)=true := by
  simp only [allowed,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨h.tag ▸ tag_allowed hu hs i,?_⟩,?_⟩
  · intro m
    have hm' : mult m ∈ ([2,3,28,248,3272] : List ℕ) := by fin_cases m <;> simp [mult]
    rw [safe_iff,digit_column h]
    exact clean_digit (hm _ hm') i
  · intro v hv
    obtain ⟨j,hj,rfl⟩:=h.hist v hv
    obtain ⟨c,hc,h2,h3⟩:=hw j (i+1) (by omega)
    rw [window_eq h]
    simp only [compatible,Bool.or_eq_true,safe_iff]
    interval_cases c
    · exact Or.inl ⟨by simpa using h2,by simpa using h3⟩
    · exact Or.inr ⟨h2,h3⟩

theorem covers_next {x i : ℕ} {s t : State} (h : At x i s) (cov : covers s t (dig x i)=true) :
    At x (i+1) t := by
  simp only [covers,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at cov
  obtain ⟨⟨⟨⟨hc,hp⟩,hn⟩,ht⟩,hv⟩:=cov
  refine ⟨fun m=>?_,?_,?_,?_,?_⟩
  · rw [hc]; exact carry_next h m
  · rw [hp,prev_next,digit_column h]; rfl
  · rw [hn,Bool.or_eq_true,beq_iff_eq,h.flag]
    constructor
    · rintro (⟨j,hj,he⟩|he)
      · exact ⟨j,by omega,he⟩
      · exact ⟨i,by omega,he⟩
    · rintro ⟨j,hj,he⟩
      by_cases eq : j=i
      · exact Or.inr (eq ▸ he)
      · exact Or.inl ⟨j,by omega,he⟩
  · rw [ht,h.tag,tag_next]
  · intro v hmem
    rcases List.mem_cons.mp (hv v hmem) with he|hold
    · exact ⟨i+1,le_rfl,(window_eq h).symm.trans he.symm⟩
    · obtain ⟨j,hj,he⟩:=h.hist _ hold
      exact ⟨j,by omega,he⟩

theorem path_exists {x : ℕ} (hu : x%10≠0) (hm : ∀ m ∈ ([2,3,28,248,3272] : List ℕ), Clean (m*x))
    (hs : Clean (x*x)) (hw : Windows x) (i : ℕ) : ∃ j < num, At x i (stateAt j) := by
  induction i with
  | zero => exact ⟨initialID,initial_lt,initial_correct ▸ at_start x⟩
  | succ i ih =>
    obtain ⟨j,hj,h⟩:=ih
    have hl := Nat.mod_lt (x/10^i) (by decide : 0<10)
    have ⟨ha,hc⟩ := (verify_all j hj).2 (dig x i) hl (allowed_at h hu hm hs hw)
    exact ⟨_,ha,covers_next h hc⟩

end McCarty.Nine

namespace McCarty
open Nine

theorem no_nine_normalized (x : ℕ) (_hx : 0<x) (hu : x%10 ≠ 0)
    (hm : ∀ m ∈ ([2,3,28,248,3272] : List ℕ), Clean (m*x)) (hs : Clean (x*x))
    (hw : ∀ a b : ℕ, a<b → ∃ c:ℕ, c≤1 ∧
      ((100*(2*x)/10^a%100+100*(2*x)/10^b%100+c)/10%10≠2) ∧
      ((100*(2*x)/10^a%100+100*(2*x)/10^b%100+c)/10%10≠3)) :
    9 ∉ Nat.digits 10 x := by
  intro hd
  obtain ⟨i,hi,hv⟩ := List.mem_iff_getElem.mp hd
  have nine : dig x i=9 := by
    rw [dig,←Nat.getD_digits _ _ (by decide : 2≤10)]
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] using hv
  let k := 3272*x+i+1
  have size : 3272*x < 10^k := by
    have h0 : 3272*x<k := by dsimp [k]; omega
    exact h0.trans_le (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1<10)))
  obtain ⟨j,hj,h⟩ := path_exists hu hm hs hw k
  have endok := (verify_all j hj).1
  have flag := h.flag.mpr ⟨i,by dsimp [k]; omega,nine⟩
  have zero (m : Fin 5) : (stateAt j).carry m=0 := by
    have lm : mult m ≤ 3272 := by fin_cases m <;> decide
    have v : mult m*x < 10^k := (Nat.mul_le_mul_right x lm).trans_lt size
    have eq:=h.carry m
    rw [Nat.div_eq_of_lt v] at eq
    omega
  have prev : (stateAt j).prev=0 := by
    rw [h.prev,prevDigit,Nat.div_eq_of_lt (by omega : 10*(2*x)<10^k)]
  simp [goodEnd,flag,prev,zero] at endok

end McCarty

namespace McCarty
open OMA.S_oeis_a381242

theorem transfer
    (initial : ∀ m∈([2,3,28,248,3272] : List ℕ), ∃ j, seq j=m)
    (machine : ∀ x : ℕ, 0<x → x%10 ≠ 0 →
      (∀ m∈([2,3,28,248,3272] : List ℕ), Clean (m*x)) → Clean (x*x) →
      (∀ a b : ℕ, a<b → ∃ c : ℕ, c≤1 ∧
        (100*(2*x)/10^a%100 + 100*(2*x)/10^b%100+c)/10%10 ≠ 2 ∧
        (100*(2*x)/10^a%100 + 100*(2*x)/10^b%100+c)/10%10 ≠ 3) →
      9 ∉ Nat.digits 10 x) : type_of% @OMA.S_oeis_a381242.main := by
  intro n _
  let i := n-1
  change 9 ∉ Nat.digits 10 (seq i)
  have hp := (eligible i).1
  obtain ⟨u,j,hpos,hunit,eq⟩ := normalize (seq i) (by omega)
  have term (m : ℕ) (hm : ∃ z, seq z=m) : Clean (m*u) := by
    obtain ⟨z,rfl⟩ := hm
    apply unshift_clean j
    convert seq_products z i using 1
    rw [eq]; ring
  have sq := seq_products i i
  rw [eq] at sq
  have square : Clean (u*u) := by
    apply unshift_clean (j+j)
    convert sq using 1; rw [pow_add]; ring
  have shifts (k : ℕ) (hk : 0<k) : Clean ((1+10^k)*(2*u)) := by
    have := term _ (forced_term hk)
    convert this using 1; ring
  have hu := machine u hpos hunit (fun m hm => term m (initial m hm)) square (window_ok u shifts)
  rw [eq,Nat.digits_base_pow_mul (by decide) hpos]
  simpa using hu

end McCarty

theorem OMA.solution : type_of% @OMA.S_oeis_a381242.main :=
  McCarty.transfer McCarty.early_multipliers McCarty.no_nine_normalized
