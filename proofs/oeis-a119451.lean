import OMAStatements.S_oeis_a119451
import Mathlib

/-! A digit-block proof of the reverse-and-add-16 conjecture, OEIS A119451. -/

namespace Radd
open OMA.S_oeis_a119451

private def rev (k x : ℕ) := Nat.ofDigits 10 (Nat.digitsAppend 10 k x).reverse

private lemma rev_lt {k x : ℕ} (hx : x < 10^k) : rev k x < 10^k := by
  have h := Nat.ofDigits_lt_base_pow_length (b:=10) (l:=(Nat.digitsAppend 10 k x).reverse)
    (by decide) (fun i hi => Nat.lt_of_mem_digitsAppend (by decide) k i (by simpa using hi))
  simpa [rev,Nat.length_digitsAppend (by decide : 1<10) k hx] using h

private lemma pad_rev {k x : ℕ} (hx : x < 10^k) :
    Nat.digitsAppend 10 k (rev k x) = (Nat.digitsAppend 10 k x).reverse := by
  apply (Nat.setInvOn_digitsAppend_ofDigits (b:=10) (by decide) k).1
  exact ⟨by simp [Nat.length_digitsAppend (by decide : 1<10) k hx],
    fun i hi => Nat.lt_of_mem_digitsAppend (by decide) k i (by simpa using hi)⟩

private lemma rev_rev {k x : ℕ} (hx : x < 10^k) : rev k (rev k x) = x := by
  change Nat.ofDigits 10 (Nat.digitsAppend 10 k (rev k x)).reverse = x
  rw [pad_rev hx,List.reverse_reverse]
  simp [Nat.digitsAppend,Nat.ofDigits_digits]

private def enc (k a m b : ℕ) := b + 10^k*(m+10*rev k a)

private lemma enc_lt {k a m b : ℕ} (ha : a < 10^k) (hm : m < 10) (hb : b < 10^k) :
    enc k a m b < 10*(10^k)^2 := by
  have hr := rev_lt ha
  have h := Nat.mul_le_mul_left (10^k) (show m+10*rev k a+1 ≤ 10*10^k by omega)
  unfold enc
  nlinarith

private lemma rev_enc {k a m b : ℕ} (ha : a < 10^k) (hm : m < 10) (hb : b < 10^k)
    (hfull : (10^k)^2 ≤ enc k a m b) : reverseDigits (enc k a m b) = enc k b m a := by
  let A := Nat.digitsAppend 10 k a
  let B := Nat.digitsAppend 10 k b
  let L := B ++ [m] ++ A.reverse
  have hA : A.length = k := Nat.length_digitsAppend (by decide) _ ha
  have hB : B.length = k := Nat.length_digitsAppend (by decide) _ hb
  have hL : L.length = 2*k+1 := by simp [L,hA,hB]; omega
  have hv : ∀ x ∈ L, x < 10 := by
    intro x hx
    simp [L] at hx
    rcases hx with (h|h|h)
    · exact Nat.lt_of_mem_digitsAppend (by decide) k x h
    · simpa [h] using hm
    · exact Nat.lt_of_mem_digitsAppend (by decide) k x h
  have vA : Nat.ofDigits 10 A = a := by simp [A,Nat.digitsAppend,Nat.ofDigits_digits]
  have vB : Nat.ofDigits 10 B = b := by simp [B,Nat.digitsAppend,Nat.ofDigits_digits]
  have hval : Nat.ofDigits 10 L = enc k a m b := by
    change Nat.ofDigits 10 ((B ++ [m]) ++ A.reverse) = b+10^k*(m+10*Nat.ofDigits 10 A.reverse)
    simp only [Nat.ofDigits_append,List.length_append,List.length_singleton,hB,vB,Nat.ofDigits_singleton,pow_succ]
    ring
  have hp : 10^(2*k) = (10^k)^2 := by rw [Nat.mul_comm,pow_mul]
  have hlen : (Nat.digits 10 (enc k a m b)).length = 2*k+1 := by
    have hhi := (Nat.digits_length_le_iff (k:=2*k+1) (by decide : 1<10) _).2
      (show enc k a m b < 10^(2*k+1) by rw [pow_succ,hp]; simpa [mul_comm] using enc_lt ha hm hb)
    have hlo := (Nat.lt_digits_length_iff (k:=2*k) (by decide : 1<10) _).2 (hp.symm ▸ hfull)
    omega
  have hcan : Nat.digits 10 (enc k a m b) = L := by
    apply Nat.ofDigits_inj_of_len_eq (by decide : 1<10) (by omega : (Nat.digits 10 (enc k a m b)).length = L.length)
      (fun x hx => Nat.digits_lt_base (by decide) hx) hv
    rw [Nat.ofDigits_digits,hval]
  unfold reverseDigits
  rw [hcan]
  change Nat.ofDigits 10 ((B ++ [m]) ++ A.reverse).reverse = a+10^k*(m+10*Nat.ofDigits 10 B.reverse)
  simp only [List.reverse_append,List.reverse_reverse,List.reverse_singleton,Nat.ofDigits_append,hA,
    List.length_singleton,pow_one,Nat.ofDigits_singleton,vA]

private lemma rev_formula (k x : ℕ) :
    rev k x = 10^(k - (Nat.digits 10 x).length) * reverseDigits x := by
  simp [rev,reverseDigits,Nat.digitsAppend,Nat.ofDigits_append]


/-- A finite excursion that stays below the upper barrier until it falls below the lower one. -/
private inductive Drains (k : ℕ) : ℕ → Prop
  | small {x} (h : x < (10^k)^2) : Drains k x
  | next {x} (h : x < 10*(10^k)^2) (tail : Drains k (step x)) : Drains k x

private lemma transport {k a m b : ℕ} (ha : a < 10^k) (hm : m < 10) (hb : b < 10^k)
    (h : Drains k (enc k b m a + 16)) : Drains k (enc k a m b) := by
  by_cases hx : (10^k)^2 ≤ enc k a m b
  · apply Drains.next (enc_lt ha hm hb)
    rwa [step,rev_enc ha hm hb hx]
  · exact Drains.small (by omega)

private lemma carry (k x u v : ℕ) :
    enc k x (u / 10^k + v / 10^k) (u % 10^k) + 16 =
    enc k x ((u+16) / 10^k + v / 10^k) ((u+16) % 10^k) := by
  have h := Nat.mod_add_div u (10^k)
  have h' := Nat.mod_add_div (u+16) (10^k)
  unfold enc
  linarith only [h,h']

private def phase (k A c t : ℕ) :=
  let M := 10^k
  let u := A+16*t
  let v := c+16*t
  enc k (u%M) (u/M+v/M) (v%M)

/-- Before the last carry the two outer blocks each advance by sixteen every two steps. -/
private lemma phase_back {k A c t T : ℕ} (hM : 16*T = 5*10^k) (hA : A < 10^k)
    (hc : c < 16) (ht : t < T) (h : Drains k (phase k A c (t+1))) :
    Drains k (phase k A c t) := by
  let M := 10^k
  let u := A+16*t
  let v := c+16*t
  have hpos : 0<M := by dsimp [M]; positivity
  have hx : 16*(t+1) ≤ 5*M := by change _ ≤ 5*10^k; omega
  have hu : u/M < 6 := (Nat.div_lt_iff_lt_mul hpos).2 (by dsimp [u,M] at *; omega)
  have hu' : (u+16)/M < 6 := (Nat.div_lt_iff_lt_mul hpos).2 (by dsimp [u,M] at *; omega)
  have hv : v/M < 5 := (Nat.div_lt_iff_lt_mul hpos).2 (by dsimp [v,M] at *; omega)
  change Drains k (enc k (u%M) (u/M+v/M) (v%M))
  apply transport (Nat.mod_lt _ hpos) (by omega) (Nat.mod_lt _ hpos)
  rw [carry]
  change Drains k (enc k (v%M) ((u+16)/M+v/M) ((u+16)%M))
  apply transport (Nat.mod_lt _ hpos) (by omega) (Nat.mod_lt _ hpos)
  rw [Nat.add_comm ((u+16)/M) (v/M),carry]
  simpa only [phase,u,v,M,Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.add_comm,
    Nat.add_left_comm] using h

private lemma phase_interval {k A c T : ℕ} (hM : 16*T = 5*10^k) (hA : A < 10^k)
    (hc : c < 16) {s : ℕ} (hs : s ≤ T) (h : Drains k (phase k A c s)) :
    Drains k (phase k A c 0) := by
  induction s with
  | zero => exact h
  | succ s ih => exact ih (by omega) (phase_back hM hA hc (by omega) h)

private lemma phase_zero {k A c : ℕ} (hA : A < 10^k) (hc : c < 10^k) :
    phase k A c 0 = enc k A 0 c := by
  simp [phase,Nat.mod_eq_of_lt hA,Nat.mod_eq_of_lt hc,Nat.div_eq_of_lt hA,Nat.div_eq_of_lt hc]

/-- Both outer blocks wrap five times. The tenth carry increments the high block. -/
private lemma phase_end {k A c T : ℕ} (hM : 16*T = 5*10^k) (hA : A < 10^k)
    (hc : c < 10^k) : phase k A c T = c+10^k*(10*(rev k A+1)) := by
  have hp : 0 < 10^k := by positivity
  have hd (x : ℕ) (hx : x < 10^k) : (x+5*10^k)/10^k = 5 := by
    rw [Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt hx]
  have hm (x : ℕ) (hx : x < 10^k) : (x+5*10^k)%10^k = x := by simp [Nat.mod_eq_of_lt hx]
  simp only [phase,hM,hd A hA,hd c hc,hm A hA,hm c hc,enc]
  ring


private lemma digit_constants (r : ℕ) :
    rev (r+5) 1 = 10^(r+4) ∧ rev (r+5) 2 = 2*10^(r+4) ∧
    rev (r+5) 50 = 5*10^(r+3) := by
  have h1 : (Nat.digits 10 1).length = 1 ∧ reverseDigits 1 = 1 := by decide
  have h2 : (Nat.digits 10 2).length = 1 ∧ reverseDigits 2 = 2 := by decide
  have h50 : (Nat.digits 10 50).length = 2 ∧ reverseDigits 50 = 5 := by decide
  simp [rev_formula,h1.1,h1.2,h2.1,h2.2,h50.1,h50.2,Nat.mul_comm]

/-- A crossing begins with a low block smaller than sixteen. Successive batches
increase the high block by one until its leading digit forces a return. -/
private lemma entries (r c : ℕ) (hc : c < 16) : Drains (r+5) ((10^(r+5))^2+c) := by
  let k := r+5
  let M := 10^k
  let B := 10^(r+4)
  let T := 31250 * 10^r
  have hM : 16*T = 5*10^k := by dsimp [T,k]; rw [pow_add]; ring
  have hBM : 10*B=M := by dsimp [B,M,k]; rw [pow_succ]; ring
  have hB : 0 < B := by dsimp [B]; positivity
  have hbig : 100 ≤ M := by
    dsimp [M,k]; rw [pow_add]; have : 0 < 10^r := by positivity
    norm_num; omega
  have hck : c < 10^k := by change c<M; omega
  obtain ⟨h1,h2,h50⟩ := digit_constants r
  have h2' : rev k (2*B) = 2 := by
    rw [show 2*B = rev k 2 from h2.symm]
    exact rev_rev (by change 2<M; omega)
  let start := fun H => c+M*(10*H)
  have zero_phase {H : ℕ} (hH : H < M) : phase k (rev k H) c 0 = start H := by
    rw [phase_zero (rev_lt hH) hck]
    simp [enc,rev_rev hH,start,M]
  have base : Drains k (start (2*B)) := by
    have hh : 2*B < M := by omega
    rw [← zero_phase hh,h2']
    apply phase_interval hM (show 2<10^k by change 2<M; omega) hc (s:=3) (by
      dsimp [T]
      have hp : 0 < 10^r := by positivity
      omega)
    apply Drains.small
    have ha : 50 < M := by omega
    have hb : c+48 < M := by omega
    change enc k (50%M) (50/M+(c+48)/M) ((c+48)%M) < M^2
    rw [Nat.mod_eq_of_lt ha,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,Nat.mod_eq_of_lt hb]
    have hz : 100*(10^(r+3)) = M := by
      dsimp [M,k]; rw [show r+5=r+3+2 by omega,pow_add]; ring
    have hmul := Nat.mul_le_mul_left M (show 10*(5*10^(r+3))+1 ≤ M by omega)
    have hf : rev k 50 = 5*10^(r+3) := h50
    simp only [enc,zero_add,hf]
    change c+48+M*(10*(5*10^(r+3))) < M^2
    nlinarith
  have all (d : ℕ) : ∀ H, H+d=2*B → Drains k (start H) := by
    induction d with
    | zero =>
      intro H e
      have he : H=2*B := by omega
      rwa [he]
    | succ d ih =>
      intro H e
      have hh : H < M := by omega
      rw [← zero_phase hh]
      apply phase_interval hM (rev_lt hh) hc (s:=T) le_rfl
      rw [phase_end hM (rev_lt hh) hck,rev_rev hh]
      exact ih (H+1) (by omega)
  have hs := all B B (by omega)
  convert hs using 1 <;> change M^2+c=c+M*(10*B)
  rw [hBM]; ring

private lemma rev_below {x e : ℕ} (h : x < 10^e) : reverseDigits x < 10^e := by
  have hl := (Nat.digits_length_le_iff (by decide : 1<10) x).2 h
  have ht := Nat.ofDigits_lt_base_pow_length (b:=10) (l:=(Nat.digits 10 x).reverse) (by decide)
    (fun i hi => Nat.digits_lt_base (by decide) (by simpa using hi))
  simp only [List.length_reverse] at ht
  exact ht.trans_le (Nat.pow_le_pow_right (by decide) hl)

/-- Choose a digit barrier above the initial value and propagate it for all iterates. -/
private lemma bounded (n : ℕ) : ∀ i, step^[i] n < 10*(10^(n+5))^2 := by
  let k := n+5
  let q := (10^k)^2
  have hq : q = 10^(2*k) := by rw [Nat.mul_comm 2 k,pow_mul]
  have hqpos : 0 < q := by dsimp [q]; positivity
  have enter {x : ℕ} (hx : x < q) : Drains k (step x) := by
    have hrev : reverseDigits x < q := by rw [hq] at hx ⊢; exact rev_below hx
    by_cases h : step x < q
    · exact Drains.small h
    · have he : step x = q + (step x-q) := by omega
      have hd : step x-q < 16 := by unfold step; omega
      exact he ▸ entries n (step x-q) hd
  have trans {x : ℕ} (h : Drains k x) : Drains k (step x) := by
    cases h with
    | small hx => exact enter hx
    | next hx tail => exact tail
  have hn : n < q := by
    have h : k < 10^k := Nat.lt_pow_self (by decide : 1<10)
    change n < (10^k)^2
    have hp : 0 < 10^k := by positivity
    have hk : n < k := by dsimp [k]; omega
    nlinarith
  have hi (i : ℕ) : Drains k (step^[i] n) := by
    induction i with
    | zero => exact Drains.small hn
    | succ i ih => simpa only [Function.iterate_succ_apply'] using trans ih
  intro i
  cases hi i with
  | small h => change _ < 10*q; change _ < q at h; omega
  | next h _ => exact h

end Radd

open Radd OMA.S_oeis_a119451

theorem OMA.solution : type_of% @OMA.S_oeis_a119451.main := by
  intro n _
  let g : ℕ → Fin (10*(10^(n+5))^2) := fun i => ⟨step^[i] n,bounded n i⟩
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite g
  have hv := congrArg Fin.val he
  rcases lt_or_gt_of_ne hij with h|h
  · exact ⟨i,j,h,hv⟩
  · exact ⟨j,i,h,hv.symm⟩
