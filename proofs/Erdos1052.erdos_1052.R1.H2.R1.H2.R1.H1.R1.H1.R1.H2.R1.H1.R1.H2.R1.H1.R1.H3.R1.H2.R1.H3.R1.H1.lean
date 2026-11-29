import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.Chain
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Jared Whalen (@CodeWhale44) directed this research. Codex developed and verified the profile
of 14 forced and seven optional simple primes, including the exclusive choice within the
seven. The count and table derive from AlfredMelson's finite search (notes 224539, 224549,
224556), the sanchan/mattdorman prime-chain work and DPS0340's branch assumptions.
The exact-three and reciprocal estimates are from #55291 and #56822. The present certificate
tests every compatible subset against an outward-rounded interval, then checks the pair.
-/

namespace CodeWhale44.LowClosure

inductive Table where
  | leaf
  | node (key mark : Nat) (left right : Table)

def lookup : Table → Nat → Nat
  | .leaf, _ => 0
  | .node k m l r, n => if n < k then lookup l n else if n = k then m else lookup r n

def marks : Table → List Nat
  | .leaf => []
  | .node k m l r => marks l ++ (if m = 1 then [k] else []) ++ marks r
set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in

theorem lookup_one {t : Table} {q : Nat} (h : lookup t q = 1) : q ∈ marks t := by
  induction t with
  | leaf => simp [lookup] at h
  | node k m l r il ir =>
    simp only [lookup] at h
    simp only [marks, List.mem_append]
    split at h
    · exact Or.inl (Or.inl (il h))
    · split at h
      · rename_i he
        subst q
        exact Or.inl (Or.inr (by simp [h]))
      · exact Or.inr (ir h)

def small : List Nat := [3,5,7,11,13,17,19,23,29,31,37]
def proper (q f : Nat) : Bool := decide (2 ≤ f ∧ f < q ∧ f ∣ q)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem prime_proper {q f} (hq : Nat.Prime q) : proper q f = false := by
  simp only [proper,decide_eq_false_iff_not]
  rintro ⟨h,h',d⟩
  exact Nat.not_prime_of_dvd_of_lt d h h' hq

def allowed (t : Table) (q : Nat) : Bool :=
  decide (q < 41348 ∨ q % 3 = 2 ∨ q = 65537 ∨ q = 2478250459649 ∨ q = 9113387193240421672340993) ||
    small.any (proper q) || (let f := lookup t q; decide (f=1) || proper q f)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in

theorem prime_allowed {t q} (hq : Nat.Prime q) (floor : 41348 ≤ q)
    (class3 : q % 3 ≠ 2) (hZ : q ≠ 65537) (hP : q ≠ 2478250459649)
    (hR : q ≠ 9113387193240421672340993) (h : allowed t q = true) : q ∈ marks t := by
  have noSmall : small.any (proper q) = false := by simp [small,prime_proper hq]
  have no : ¬ (q < 41348 ∨ q % 3 = 2 ∨ q = 65537 ∨ q = 2478250459649 ∨ q = 9113387193240421672340993) := by omega
  apply lookup_one
  simpa [allowed,no,noSmall,prime_proper hq] using h

/-- Products of distinct selected entries from a sorted list, up to a fixed cap. -/
def products : List Nat → Nat → List Nat
  | [], _ => [1]
  | q::qs, cap => if cap < q then [1] else
      products qs cap ++ (products qs (cap/q)).map (q * ·)

def collect : List Nat → Nat → Nat → List Nat → List Nat
  | [], _, z, acc => z::acc
  | q::qs, cap, z, acc => if cap < q then z::acc else
      collect qs cap z (collect qs (cap/q) (z*q) acc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in

theorem collect_eq (qs : List Nat) (cap z : Nat) (acc : List Nat) :
    collect qs cap z acc = (products qs cap).map (z * ·) ++ acc := by
  induction qs generalizing cap z acc with
  | nil => simp [collect,products]
  | cons q qs ih =>
    by_cases h : cap < q
    · simp [collect,products,h]
    · simp [collect,products,h,ih,List.map_append,List.map_map,Function.comp_def,
        Nat.mul_assoc,List.append_assoc]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in

theorem collect_one (qs : List Nat) (cap : Nat) : collect qs cap 1 [] = products qs cap := by
  simpa using collect_eq qs cap 1 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in

theorem prod_pos {ds : List Nat} (h : ∀ p ∈ ds, 0 < p) : 0 < ds.prod := by
  induction ds with
  | nil => simp
  | cons p ps ih => exact Nat.mul_pos (h p (by simp)) (ih (fun x hx => h x (by simp [hx])))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in

theorem small_product {ds qs : List Nat} (hs : ds.Sublist qs)
    (pos : ∀ q ∈ qs, 0 < q) (sorted : qs.Pairwise (· ≤ ·)) {cap : Nat}
    (bound : ds.prod ≤ cap) : ds.prod ∈ products qs cap := by
  induction hs generalizing cap with
  | slnil => simp [products]
  | @cons ds qs q hs ih =>
    rw [products]
    split
    · rename_i small
      cases ds with
      | nil => simp
      | cons d ds =>
        have dmem := hs.subset (List.mem_cons_self (a := d) (l := ds))
        have dq := (List.pairwise_cons.mp sorted).1 d dmem
        have dp := prod_pos (ds := d::ds) fun x hx => pos x (List.mem_cons_of_mem q (hs.subset hx))
        have leD : d ≤ (d::ds).prod := Nat.le_of_dvd dp (dvd_mul_right d ds.prod)
        omega
    · exact List.mem_append_left _ (ih (fun d hd => pos d (List.mem_cons_of_mem q hd)) (List.pairwise_cons.mp sorted).2 bound)
  | @cons_cons ds qs q hs ih =>
    have pq := pos q (by simp)
    have pd := prod_pos (ds := ds) fun d hd => pos d (List.mem_cons_of_mem q (hs.subset hd))
    simp only [List.prod_cons] at bound ⊢
    have qle : q ≤ cap := le_trans (Nat.le_mul_of_pos_right _ pd) bound
    rw [products,if_neg (Nat.not_lt.mpr qle)]
    refine List.mem_append_right _ (List.mem_map.mpr ⟨ds.prod, ?_, rfl⟩)
    apply ih (fun d hd => pos d (List.mem_cons_of_mem q hd)) (List.pairwise_cons.mp sorted).2
    exact (Nat.le_div_iff_mul_le pq).mpr (by simpa [Nat.mul_comm] using bound)

def lookupPart1 : Table := (.node 262147 1 (.node 3967 1 (.node 19 1 (.node 5 1 (.node 3 1 .leaf .leaf) (.node 7 1 .leaf .leaf)) (.node 223 1 (.node 31 1 .leaf .leaf) (.node 607 1 .leaf .leaf))) (.node 131071 1 (.node 19423 1 (.node 8191 1 .leaf .leaf) (.node 126943 1 .leaf .leaf)) (.node 262111 1 (.node 155383 1 .leaf .leaf) .leaf))) (.node 1769281 1 (.node 1048447 1 (.node 524287 1 (.node 524221 1 .leaf .leaf) (.node 1015543 211 .leaf .leaf)) (.node 1243063 89 (.node 1048573 1 .leaf .leaf) .leaf)) (.node 4194271 1 (.node 2096893 1 (.node 2031103 1 .leaf .leaf) (.node 4193767 41 .leaf .leaf)) (.node 7077127 1 (.node 4194367 53 .leaf .leaf) .leaf))))

def lookupPart2 : Table := (.node 28308493 1 (.node 16248823 1 (.node 14154247 1 (.node 8388703 2017 (.node 8388607 47 .leaf .leaf) (.node 8662657 1 .leaf .leaf)) (.node 16248703 1 (.node 14154253 197 .leaf .leaf) .leaf)) (.node 16777183 1 (.node 16775167 1531 (.node 16775071 1447 .leaf .leaf) (.node 16777087 71 .leaf .leaf)) (.node 17325313 1 (.node 16777471 3079 .leaf .leaf) .leaf))) (.node 58459003 839 (.node 39778303 2693 (.node 33554167 1 (.node 33550207 761 .leaf .leaf) (.node 34650631 97 .leaf .leaf)) (.node 56616991 1 (.node 56616577 59 .leaf .leaf) .leaf)) (.node 116916223 1 (.node 67108351 1 (.node 64987393 149 .leaf .leaf) (.node 113234047 461 .leaf .leaf)) (.node 129989623 2239 (.node 116917561 1 .leaf .leaf) .leaf))))

def lookupPart3 : Table := (.node 616408327 1 (.node 452936191 1 (.node 226468063 5783 (.node 134219263 47 (.node 134216671 229 .leaf .leaf) (.node 226466311 3041 .leaf .leaf)) (.node 259979263 1 (.node 233803903 1 .leaf .leaf) (.node 277205023 1 .leaf .leaf))) (.node 536866807 1 (.node 519962623 1 (.node 467606023 3347 .leaf .leaf) (.node 536803327 5197 .leaf .leaf)) (.node 554410111 1 (.node 536870911 233 .leaf .leaf) .leaf))) (.node 935340487 79 (.node 905872381 79 (.node 905871871 2089 (.node 636452863 1 .leaf .leaf) (.node 905871937 47 .leaf .leaf)) (.node 935328007 113 (.node 935214277 269 .leaf .leaf) .leaf)) (.node 1073733343 1 (.node 1039917313 1 (.node 1039798303 89 .leaf .leaf) (.node 1073604607 43 .leaf .leaf)) (.node 1073758207 1 (.node 1073733631 8941 .leaf .leaf) .leaf))))

def lookupPart4 : Table := (.node 2147254267 47 (.node 1870680991 73 (.node 1870429447 23593 (.node 1272750343 1 (.node 1232808721 277 .leaf .leaf) (.node 1811743711 41 .leaf .leaf)) (.node 1870654231 6917 (.node 1870431223 47 .leaf .leaf) .leaf)) (.node 2079874297 1 (.node 2079833983 1 (.node 2079588673 25463 .leaf .leaf) (.node 2079834103 4021 .leaf .leaf)) (.node 2147213311 71 (.node 2147205121 1 .leaf .leaf) .leaf))) (.node 3623487487 379 (.node 3156397303 1 (.node 2147483647 1 (.node 2147477503 1 .leaf .leaf) (.node 2465633311 101 .leaf .leaf)) (.node 3623487103 11083 (.node 3623460991 197 .leaf .leaf) .leaf)) (.node 4028663047 83 (.node 3741312031 107 (.node 3740857111 43 .leaf .leaf) (.node 3741361951 1 .leaf .leaf)) (.node 4159698943 79 (.node 4159668223 1 .leaf .leaf) .leaf))))

def lookupPart5 : Table := (.node 7481717791 43 (.node 4435252351 19379 (.node 4294443007 33601 (.node 4293902401 199 (.node 4159764463 1 .leaf .leaf) (.node 4294436863 21407 .leaf .leaf)) (.node 4294967293 9241 (.node 4294959103 59 .leaf .leaf) (.node 4295032831 1 .leaf .leaf))) (.node 5091622903 3623 (.node 4931234887 421 (.node 4435280383 20479 .leaf .leaf) (.node 5091590143 1 .leaf .leaf)) (.node 7246979071 43 (.node 7246974463 1 .leaf .leaf) .leaf))) (.node 8319378181 101 (.node 7482723967 1 (.node 7482616927 1 (.node 7482579463 383 .leaf .leaf) (.node 7482723901 41 .leaf .leaf)) (.node 8318320903 53 (.node 7727089597 255517 .leaf .leaf) .leaf)) (.node 8588869633 1447 (.node 8319497191 7027 (.node 8319401983 353 .leaf .leaf) (.node 8587788421 151 .leaf .leaf)) (.node 8589017071 1 (.node 8588877823 1 .leaf .leaf) .leaf))))

def lookupPart6 : Table := (.node 15454180087 1 (.node 14037475453 67 (.node 10183245823 27823 (.node 8590196737 401 (.node 8589868927 761 .leaf .leaf) (.node 10181937223 227 .leaf .leaf)) (.node 12625594567 373 (.node 10183362361 67 .leaf .leaf) .leaf)) (.node 14965248127 73 (.node 14493951007 701 (.node 14492188861 41 .leaf .leaf) (.node 14963364223 41 .leaf .leaf)) (.node 14965447933 103 (.node 14965447807 4789 .leaf .leaf) .leaf))) (.node 17177673727 73 (.node 16638677023 233 (.node 16636749061 1 (.node 16114771201 163 .leaf .leaf) (.node 16636772863 1 .leaf .leaf)) (.node 17177640967 67 (.node 16638772231 1009 .leaf .leaf) .leaf)) (.node 19724911111 1433 (.node 17179738111 61 (.node 17179737823 59 .leaf .leaf) (.node 17180131327 1 .leaf .leaf)) (.node 19725066463 199 (.node 19724939551 431 .leaf .leaf) .leaf))))

def lookupPart7 : Table := (.node 33277607863 26597 (.node 29930553343 439 (.node 25251178423 1 (.node 24144032071 41 (.node 20366452801 47 .leaf .leaf) (.node 25251176647 1 .leaf .leaf)) (.node 29926871167 41 (.node 28987686151 51361 .leaf .leaf) (.node 29930467711 73 .leaf .leaf))) (.node 33277345663 1 (.node 30908358391 181 (.node 29930895607 21647 .leaf .leaf) (.node 30908360173 24733 .leaf .leaf)) (.node 33277589503 68699 (.node 33277512727 150889 .leaf .leaf) .leaf))) (.node 34360262653 293 (.node 34356068287 97 (.node 34355281951 53 (.node 34351153687 61 .leaf .leaf) (.node 34355412991 131 .leaf .leaf)) (.node 34360131583 1 (.node 34359670783 33773 .leaf .leaf) .leaf)) (.node 39449568337 1 (.node 35482018783 28201 (.node 34360786951 1 .leaf .leaf) (.node 35482241023 109 .leaf .leaf)) (.node 40732721143 281 (.node 40727972161 175211 .leaf .leaf) .leaf))))

def lookupPart8 : Table := (.node 68710563871 373 (.node 59860992511 1 (.node 57975804031 191 (.node 52144635457 41 (.node 50502351511 41 .leaf .leaf) (.node 57975799807 1 .leaf .leaf)) (.node 59860649983 115831 (.node 57975824383 1 .leaf .leaf) .leaf)) (.node 66555183103 317 (.node 66546710623 41 (.node 61816720351 1 .leaf .leaf) (.node 66554691583 80909 .leaf .leaf)) (.node 68710301761 151 (.node 66555215743 67 .leaf .leaf) .leaf))) (.node 68721573901 59 (.node 68719345663 20897 (.node 68712136567 787 (.node 68711874463 2357 .leaf .leaf) (.node 68718952447 1 .leaf .leaf)) (.node 68720525311 4159 (.node 68719738873 1 .leaf .leaf) .leaf)) (.node 78900227137 127 (.node 70955831677 1 (.node 68729520637 139 .leaf .leaf) (.node 70964494207 73 .leaf .leaf)) (.node 101004711943 73 (.node 81455905477 89 .leaf .leaf) .leaf))))

def lookupPart9 : Table := (.node 133094055967 41 (.node 119721985021 883 (.node 115951599613 1 (.node 115950751297 211 (.node 115950744607 563 .leaf .leaf) (.node 115951591423 26833 .leaf .leaf)) (.node 119707142143 4903 (.node 115951600927 23057 .leaf .leaf) (.node 119721977887 1 .leaf .leaf))) (.node 128917209601 907 (.node 119723583487 1 (.node 119723582431 971 .leaf .leaf) (.node 123633440257 251 .leaf .leaf)) (.node 133093134463 1879 (.node 128918161681 331 .leaf .leaf) .leaf))) (.node 137421914143 7817 (.node 133111955071 1117 (.node 133110050911 1 (.node 133094117383 2719 .leaf .leaf) (.node 133110169921 43 .leaf .leaf)) (.node 137421651967 28627 (.node 137421127807 619 .leaf .leaf) .leaf)) (.node 137437872127 1 (.node 137423224633 1 (.node 137422045183 1 .leaf .leaf) (.node 137437642753 89 .leaf .leaf)) (.node 137440002031 43 (.node 137438953471 223 .leaf .leaf) .leaf))))

def lookupPart10 : Table := (.node 231874874353 1 (.node 162931933183 6373 (.node 157798273351 11903 (.node 141911663353 281 (.node 141911646973 1 .leaf .leaf) (.node 141928988671 1 .leaf .leaf)) (.node 162929641543 83903 (.node 162911888647 109 .leaf .leaf) .leaf)) (.node 208580928823 3391 (.node 202009427383 89 (.node 202009406047 233 .leaf .leaf) (.node 202009513087 1091 .leaf .leaf)) (.node 224599702471 673 (.node 224599607263 163 .leaf .leaf) .leaf))) (.node 257836339231 73 (.node 239442595921 1511 (.node 231906868867 641 (.node 231903329857 41 .leaf .leaf) (.node 239442535711 1601 .leaf .leaf)) (.node 239447166943 535361 (.node 239447164927 1 .leaf .leaf) .leaf)) (.node 266218004677 1 (.node 266187984991 1 (.node 266186015041 1 .leaf .leaf) (.node 266188365823 71 .leaf .leaf)) (.node 266220101821 229153 (.node 266218765303 47 .leaf .leaf) .leaf))))

def lookupPart11 : Table := (.node 315599032831 26591 (.node 274847497711 197 (.node 274842255487 1 (.node 274841993473 4507 (.node 274810540063 1 .leaf .leaf) (.node 274842190087 347 .leaf .leaf)) (.node 274842779713 1 (.node 274842779647 1 .leaf .leaf) (.node 274845924973 991 .leaf .leaf))) (.node 274918075441 1 (.node 274877120383 1511 (.node 274875736063 79 .leaf .leaf) (.node 274881314803 1 .leaf .leaf)) (.node 283857977341 41 (.node 283823326711 353 .leaf .leaf) .leaf))) (.node 325865498407 1 (.node 325824088063 22441 (.node 315601063423 331 (.node 315600908551 827 .leaf .leaf) (.node 325823621911 61 .leaf .leaf)) (.node 325863244831 1 (.node 325861380223 109 .leaf .leaf) .leaf)) (.node 449199182791 113 (.node 404018854783 51001 (.node 386304513151 449 .leaf .leaf) (.node 417106162951 13997 .leaf .leaf)) (.node 463802859901 5813 (.node 449199206593 1 .leaf .leaf) .leaf))))

def lookupPart12 : Table := (.node 515668616257 1 (.node 478885070977 107 (.node 478829938687 16553 (.node 463806660607 197 (.node 463803121597 2297 .leaf .leaf) (.node 463811968453 193 .leaf .leaf)) (.node 478837701763 1 (.node 478830393343 1 .leaf .leaf) .leaf)) (.node 494530636801 89 (.node 478894329853 6133 (.node 478887940087 1086611 .leaf .leaf) (.node 478896160321 283369 .leaf .leaf)) (.node 494533762783 43 (.node 494533761031 331 .leaf .leaf) .leaf))) (.node 532437530623 55381 (.node 532375969981 1453 (.node 532371776197 79 (.node 532369491223 15101 .leaf .leaf) (.node 532372030081 1 .leaf .leaf)) (.node 532437499903 3697 (.node 532436517127 461 .leaf .leaf) .leaf)) (.node 549618459007 7649 (.node 532437656833 41 (.node 532437537823 9439 .leaf .leaf) (.node 532447820287 64231 .leaf .leaf)) (.node 549684510853 1451 (.node 549684363793 5669 .leaf .leaf) .leaf))))

def lookupPart13 : Table := (.node 651723538303 137 (.node 549836133367 2927 (.node 549764201983 257 (.node 549751611391 18583 (.node 549696306163 1327 .leaf .leaf) (.node 549757910983 598193 .leaf .leaf)) (.node 549772591231 41 (.node 549764202367 204331 .leaf .leaf) (.node 549835878961 127481 .leaf .leaf))) (.node 631201778257 101 (.node 567646652977 1 (.node 567643000237 11467 .leaf .leaf) (.node 567712300543 1 .leaf .leaf)) (.node 651722605063 2251 (.node 651645689983 2411 .leaf .leaf) .leaf))) (.node 834314167327 1 (.node 808037652703 1 (.node 651733482943 195887 (.node 651725868127 2797 .leaf .leaf) (.node 651735191167 3907 .leaf .leaf)) (.node 808038164743 107 (.node 808038052351 173 .leaf .leaf) .leaf)) (.node 927606013951 1 (.node 927496024381 839 (.node 898398809887 67 .leaf .leaf) (.node 927500087167 43 .leaf .leaf)) (.node 927612731263 239 (.node 927606244087 133447 .leaf .leaf) .leaf))))

def lookupPart14 : Table := (.node 1064751939967 397 (.node 927623936461 1307 (.node 927613319167 271 (.node 927613190143 239 (.node 927612864511 390119 .leaf .leaf) (.node 927613313281 1 .leaf .leaf)) (.node 927623412613 1 (.node 927613319431 274223 .leaf .leaf) .leaf)) (.node 1031337740287 3163 (.node 957660790783 41 (.node 957659420671 1 .leaf .leaf) (.node 989067638023 71 .leaf .leaf)) (.node 1064745010183 1 (.node 1031345356927 1 .leaf .leaf) .leaf))) (.node 1099235869573 4673 (.node 1064883451903 1 (.node 1064875065343 163 (.node 1064752873543 229 .leaf .leaf) (.node 1064880407287 1188667 .leaf .leaf)) (.node 1064895640063 563 (.node 1064887251871 1 .leaf .leaf) .leaf)) (.node 1099371118591 2372141 (.node 1099368760351 43 (.node 1099239014911 1 .leaf .leaf) (.node 1099369006081 1171 .leaf .leaf)) (.node 1099375247623 61 (.node 1099374264577 1 .leaf .leaf) .leaf))))

def lookupPart15 : Table := (.node 1135431778303 29833 (.node 1099515821983 1 (.node 1099494588481 1 (.node 1099389991423 7331 (.node 1099389990847 47 .leaf .leaf) (.node 1099393136623 149 .leaf .leaf)) (.node 1099503239167 1 (.node 1099500093463 1 .leaf .leaf) (.node 1099506384901 59 .leaf .leaf))) (.node 1135293305953 41 (.node 1099671719077 5297 (.node 1099528404991 2957 .leaf .leaf) (.node 1099672455367 3469 .leaf .leaf)) (.node 1135424602111 89 (.node 1135423246717 313 .leaf .leaf) .leaf))) (.node 1303294487647 1 (.node 1262386186783 227 (.node 1135431907591 137 (.node 1135431907327 179 .leaf .leaf) (.node 1135449234691 463 .leaf .leaf)) (.node 1262403634207 781511 (.node 1262396131327 76441 .leaf .leaf) .leaf)) (.node 1346029788013 79 (.node 1303447076863 47 (.node 1303443347671 19001 .leaf .leaf) (.node 1303452979327 1 .leaf .leaf)) (.node 1616075391103 9173 (.node 1545218052607 43 .leaf .leaf) .leaf))))

def lookupPart16 : Table := (.node 1855226638417 157 (.node 1854999912223 1 (.node 1854993097207 1 (.node 1854985561591 1 (.node 1796796731167 15643 .leaf .leaf) (.node 1854988510201 88379 .leaf .leaf)) (.node 1854999125887 149 (.node 1854998405053 67 .leaf .leaf) .leaf)) (.node 1855212027901 1 (.node 1855211439607 6353 (.node 1855000166401 388259 .leaf .leaf) (.node 1855211913727 1 .leaf .leaf)) (.node 1855225561087 199 (.node 1855212226033 107 .leaf .leaf) .leaf))) (.node 1915551646207 257 (.node 1915540283911 2857 (.node 1915306968823 1 (.node 1855226642431 173617 .leaf .leaf) (.node 1915318841341 33181 .leaf .leaf)) (.node 1915549933567 41 (.node 1915540342783 1 .leaf .leaf) .leaf)) (.node 1978122547207 13789 (.node 1915577318911 311 (.node 1915551760351 43 .leaf .leaf) (.node 1915577335807 683 .leaf .leaf)) (.node 1978135051231 192767 (.node 1978134937087 1 .leaf .leaf) .leaf))))

def lookupPart17 : Table := (.node 115937445367 643 (.node 4159700983 1 (.node 134200831 41 (.node 8387551 137 lookupPart1 lookupPart2) (.node 1108813087 1 lookupPart3 lookupPart4)) (.node 20364005503 240997 (.node 8589867007 43 lookupPart5 lookupPart6) (.node 40733449447 41 lookupPart7 lookupPart8))) (.node 549686607871 1 (.node 274808181061 251 (.node 137459057143 172199 lookupPart9 lookupPart10) (.node 463803005191 283 lookupPart11 lookupPart12)) (.node 1099376361463 1 (.node 927612796927 131 lookupPart13 lookupPart14) (.node 1668424651807 83 lookupPart15 lookupPart16))))

def lookupPart18 : Table := (.node 2198740140823 24169 (.node 2129766907903 523 (.node 2129503879927 113 (.node 2129488120327 67 (.node 2129487104791 1 .leaf .leaf) (.node 2129490151423 79 .leaf .leaf)) (.node 2129749610503 149 (.node 2129733881983 1 .leaf .leaf) (.node 2129762718751 1 .leaf .leaf))) (.node 2198725462111 6337 (.node 2198478029821 1 (.node 2129791281151 211 .leaf .leaf) (.node 2198484320503 3089 .leaf .leaf)) (.node 2198738044927 3833 (.node 2198729132161 137 .leaf .leaf) .leaf))) (.node 2199006445567 1 (.node 2198777885671 1 (.node 2198746432261 1 (.node 2198746431487 61 .leaf .leaf) (.node 2198771594143 1 .leaf .leaf)) (.node 2198989176961 61 (.node 2198788370431 53 .leaf .leaf) .leaf)) (.node 2199042129847 127 (.node 2199023255551 13367 (.node 2199006478303 26627 .leaf .leaf) (.node 2199031119673 1 .leaf .leaf)) (.node 2199090364927 4721 (.node 2199056809471 13807 .leaf .leaf) .leaf))))

def lookupPart19 : Table := (.node 2606874264703 1 (.node 2524788466951 41 (.node 2270572000951 1129 (.node 2199344652481 5659 (.node 2199344533471 67 .leaf .leaf) (.node 2199344914303 3617 .leaf .leaf)) (.node 2270846231293 1 (.node 2270586611911 6791 .leaf .leaf) .leaf)) (.node 2606575929343 71 (.node 2524808511487 61 (.node 2524791019591 9391 .leaf .leaf) (.node 2606572200151 41 .leaf .leaf)) (.node 2606592702463 43 (.node 2606588975293 1487 .leaf .leaf) .leaf))) (.node 3232150610497 1 (.node 2606940764671 1 (.node 2606905958647 953 (.node 2606889181471 1392851 .leaf .leaf) (.node 2606905958653 67 .leaf .leaf)) (.node 3232150496767 101 (.node 2692059265261 26183 .leaf .leaf) .leaf)) (.node 3593593335391 1487 (.node 3337247149441 84503 (.node 3232150838143 47 .leaf .leaf) (.node 3337294889281 1 .leaf .leaf)) (.node 3593595239551 739 (.node 3593593652743 857 .leaf .leaf) .leaf))))

def lookupPart20 : Table := (.node 3830632203577 911 (.node 3710424055801 307 (.node 3709994713213 47857 (.node 3709984097527 9811 (.node 3709979117287 131 .leaf .leaf) (.node 3709986194413 617 .leaf .leaf)) (.node 3710000348671 1594867 (.node 3709998186247 163 .leaf .leaf) (.node 3710422617073 3251 .leaf .leaf))) (.node 3710453253127 157 (.node 3710451187711 61 (.node 3710424976351 128113 .leaf .leaf) (.node 3710451458047 259823 .leaf .leaf)) (.node 3710509901887 239 (.node 3710453276671 12251 .leaf .leaf) .leaf))) (.node 3831110826247 3541 (.node 3831080571391 61 (.node 3830639509057 9467 (.node 3830637682687 257 .leaf .leaf) (.node 3830687001367 1959949 .leaf .leaf)) (.node 3831103520767 41 (.node 3831099866623 84463 .leaf .leaf) .leaf)) (.node 3956269874173 1 (.node 3831154671103 2087 (.node 3831154638847 101 .leaf .leaf) (.node 3831169286143 12497 .leaf .leaf)) (.node 4125348676177 59 (.node 3956270102527 1 .leaf .leaf) .leaf))))

def lookupPart21 : Table := (.node 4396930896991 1086641 (.node 4259466748423 1 (.node 4258995507463 61 (.node 4258976240647 5209 (.node 4258964054143 97 .leaf .leaf) (.node 4258976240671 1 .leaf .leaf)) (.node 4259013853183 41 (.node 4259007759871 1 .leaf .leaf) .leaf)) (.node 4259501318143 1151 (.node 4259500175647 1759 (.node 4259499997183 1 .leaf .leaf) (.node 4259500244863 383 .leaf .leaf)) (.node 4259564994043 41 (.node 4259549007487 41 .leaf .leaf) .leaf))) (.node 4397484474367 41 (.node 4397449875781 101 (.node 4396956059641 227 (.node 4396949768983 808739 .leaf .leaf) (.node 4396956059647 57179 .leaf .leaf)) (.node 4397476024327 151 (.node 4397459312767 211 .leaf .leaf) .leaf)) (.node 4397534799583 1 (.node 4397492864521 168943 (.node 4397492862967 41 .leaf .leaf) (.node 4397509640191 503 .leaf .leaf)) (.node 4397555771341 1706701 (.node 4397553674167 41 .leaf .leaf) .leaf))))

def lookupPart22 : Table := (.node 4541173227391 1 (.node 4398113619967 1 (.node 4398012956671 311 (.node 4398012882943 3299 (.node 4397978353927 53 .leaf .leaf) (.node 4398012891133 4421 .leaf .leaf)) (.node 4398088454047 137 (.node 4398079016431 233 .leaf .leaf) (.node 4398101036863 1 .leaf .leaf))) (.node 4398687342463 131 (.node 4398180729727 1 (.node 4398163952383 306253 .leaf .leaf) (.node 4398658723201 45641 .leaf .leaf)) (.node 4541155377853 1579 (.node 4398689820673 1 .leaf .leaf) .leaf))) (.node 4541796152323 4021 (.node 4541727598657 191 (.node 4541698404343 1 (.node 4541692986871 53 .leaf .leaf) (.node 4541698408447 2341 .leaf .leaf)) (.node 4541779089157 167 (.node 4541727630367 59 .leaf .leaf) .leaf)) (.node 5049584525311 1 (.node 5049577244671 1 (.node 4890583666417 1 .leaf .leaf) (.node 5049581728417 43 .leaf .leaf)) (.node 5213131969663 829 (.node 5049617015041 44711 .leaf .leaf) .leaf))))

def lookupPart23 : Table := (.node 6674589778561 1 (.node 5384118219757 191 (.node 5213782083583 71 (.node 5213773390687 76423 (.node 5213747286343 1 .leaf .leaf) (.node 5213778052177 1 .leaf .leaf)) (.node 5213881529341 1049 (.node 5213847974527 59 .leaf .leaf) .leaf)) (.node 6464301221887 1 (.node 5631012788551 73 (.node 5384153181151 89 .leaf .leaf) (.node 6180872210431 181 .leaf .leaf)) (.node 6673698607231 1 (.node 6464301676543 1 .leaf .leaf) .leaf))) (.node 7420000665607 877939 (.node 7419967670833 1571 (.node 7187133862087 301463 (.node 7187130053797 83 .leaf .leaf) (.node 7187187305503 53 .leaf .leaf)) (.node 7419997044157 1 (.node 7419972388831 89 .leaf .leaf) .leaf)) (.node 7420848183421 1115987 (.node 7420847654911 5227 (.node 7420000696897 53 .leaf .leaf) (.node 7420848083071 43 .leaf .leaf)) (.node 7420885338343 1 (.node 7420849945567 1 .leaf .leaf) .leaf))))

def lookupPart24 : Table := (.node 7662309277663 1 (.node 7661286293503 1 (.node 7421015609407 3943 (.node 7420986776617 263 (.node 7420905521023 227 .leaf .leaf) (.node 7420991495263 61 .leaf .leaf)) (.node 7661271713527 2003 (.node 7421019801991 53 .leaf .leaf) (.node 7661279019007 211 .leaf .leaf))) (.node 7662199734271 53 (.node 7661403228223 53 (.node 7661373937207 1 .leaf .leaf) (.node 7662161135647 1 .leaf .leaf)) (.node 7662207041407 7759 (.node 7662206584831 5531 .leaf .leaf) .leaf))) (.node 8250762347647 1 (.node 7662338571841 97 (.node 7662338565151 71 (.node 7662309343231 239 .leaf .leaf) (.node 7662338570503 1327 .leaf .leaf)) (.node 8250703961341 311 (.node 8250701890567 137 .leaf .leaf) .leaf)) (.node 8517995208703 367 (.node 8517952481341 311 (.node 8250762855421 53 .leaf .leaf) (.node 8517962718973 88607 .leaf .leaf)) (.node 8518933242961 73 (.node 8518015519231 1 .leaf .leaf) .leaf))))

def lookupPart25 : Table := (.node 8793882762823 43 (.node 8519067613183 42293 (.node 8519002509343 139 (.node 8519000520703 193 (.node 8519000489983 797 .leaf .leaf) (.node 8519000605183 1 .leaf .leaf)) (.node 8519050875007 443 (.node 8519043258367 41 .leaf .leaf) .leaf)) (.node 8519160405961 331 (.node 8519098014967 131 (.node 8519097490681 663599 .leaf .leaf) (.node 8519130512383 241 .leaf .leaf)) (.node 8519197614337 53 (.node 8519193427903 421 .leaf .leaf) .leaf))) (.node 8795153481727 229 (.node 8794952179711 13553 (.node 8793912119287 599 (.node 8793895344127 1837289 .leaf .leaf) (.node 8794949820703 1 .leaf .leaf)) (.node 8795140898623 53 (.node 8795010891703 1 .leaf .leaf) .leaf)) (.node 8796075720703 47 (.node 8796023816191 20333 (.node 8795956707847 283 .leaf .leaf) (.node 8796067856383 1 .leaf .leaf)) (.node 8796160130047 1 (.node 8796093022207 431 .leaf .leaf) .leaf))))

def lookupPart26 : Table := (.node 9083429287033 479 (.node 9082288003807 1 (.node 8797323032257 1 (.node 8796361459453 180797 (.node 8796227237887 241 .leaf .leaf) (.node 8797317135637 580981 .leaf .leaf)) (.node 8797374529543 1 (.node 8797374063391 20983 .leaf .leaf) (.node 8797378609927 53 .leaf .leaf))) (.node 9082346454781 29989 (.node 9082346415937 2053 (.node 9082311804151 3989 .leaf .leaf) (.node 9082346438401 47 .leaf .leaf)) (.node 9083396815111 449 (.node 9083327516077 167 .leaf .leaf) .leaf))) (.node 10099153867807 163 (.node 9083592828943 109 (.node 9083455275007 48353 (.node 9083454193663 67 .leaf .leaf) (.node 9083557654021 1 .leaf .leaf)) (.node 10098001221361 2203 (.node 10098001212913 1 .leaf .leaf) .leaf)) (.node 10426331039743 277 (.node 10099234045951 1 (.node 10099228452127 409 .leaf .leaf) (.node 10426288800607 313 .leaf .leaf)) (.node 10427564011783 107 (.node 10427556104353 1 .leaf .leaf) .leaf))))

def lookupPart27 : Table := (.node 12928608837631 659 (.node 11262024784561 439 (.node 10427735727103 251 (.node 10427623834591 1 (.node 10427613890047 107 .leaf .leaf) (.node 10427695949023 1 .leaf .leaf)) (.node 10768306323457 241 (.node 10768237061047 4801 .leaf .leaf) .leaf)) (.node 12928602441991 59 (.node 12521428104967 41 (.node 11262025576657 3527 .leaf .leaf) (.node 12928601987071 1 .leaf .leaf)) (.node 12928603357183 457 (.node 12928602443773 43 .leaf .leaf) .leaf))) (.node 14374373341567 139 (.node 13349026677247 419 (.node 13347397214461 61 (.node 12928610635903 1 .leaf .leaf) (.node 13348988597767 37097 .leaf .leaf)) (.node 14374260615367 1 (.node 13349179557127 290209 .leaf .leaf) .leaf)) (.node 14839994088313 372979 (.node 14839916469151 1669 (.node 14839907033173 11113 .leaf .leaf) (.node 14839992744991 998831 .leaf .leaf)) (.node 14841691254721 1094081 (.node 14841687978301 47 .leaf .leaf) .leaf))))

def lookupPart28 : Table := (.node 15320702155783 73 (.node 14841813012511 263 (.node 14841775393777 1 (.node 14841699905407 113 (.node 14841699891133 1 .leaf .leaf) (.node 14841762288103 8699 .leaf .leaf)) (.node 14841803700223 1 (.node 14841803177983 41 .leaf .leaf) (.node 14841804750463 313 .leaf .leaf))) (.node 14841982983391 109 (.node 14841980893351 43 (.node 14841973028941 547 .leaf .leaf) (.node 14841982863583 569 .leaf .leaf)) (.node 14842030956667 1 (.node 14842030170223 1 .leaf .leaf) .leaf))) (.node 15324322285567 1 (.node 15322747997443 59 (.node 15322528814311 1 (.node 15322455750583 2423 .leaf .leaf) (.node 15322558036231 2851 .leaf .leaf)) (.node 15322806454663 1237 (.node 15322748005471 419 .leaf .leaf) .leaf)) (.node 15326676208897 691 (.node 15324443304991 2803 (.node 15324326139007 1050331 .leaf .leaf) (.node 15324618555391 59 .leaf .leaf)) (.node 16501272839431 13121 (.node 15326683102273 3881 .leaf .leaf) .leaf))))

def lookupPart29 : Table := (.node 17589832533073 958289 (.node 17037967499521 1 (.node 17035921145863 67 (.node 16501722672397 1051 (.node 16501402821121 409 .leaf .leaf) (.node 17033910828733 1801 .leaf .leaf)) (.node 17037952299391 5801 (.node 17036031038461 2447 .leaf .leaf) .leaf)) (.node 17038086508801 203821 (.node 17038001045503 251 (.node 17037995835463 3413 .leaf .leaf) (.node 17038078128151 1231 .leaf .leaf)) (.node 17587773913183 43 (.node 17038093328401 113 .leaf .leaf) .leaf))) (.node 17590172753143 73 (.node 17590003961983 43 (.node 17589904351231 929 (.node 17589837251071 281 .leaf .leaf) (.node 17589988235263 151 .leaf .leaf)) (.node 17590038560767 587 (.node 17590021781503 102061 .leaf .leaf) .leaf)) (.node 17590306961407 709 (.node 17590239853567 1 (.node 17590223085367 641 .leaf .leaf) (.node 17590290185983 1 .leaf .leaf)) (.node 17591917347841 1973 (.node 17591913415711 191 .leaf .leaf) .leaf))))

def lookupPart30 : Table := (.node 18164690747143 1 (.node 17594617665271 1 (.node 17592248957383 41 (.node 17592117887041 227 (.node 17592017223943 211 .leaf .leaf) (.node 17592152489983 67 .leaf .leaf)) (.node 17592320260093 137 (.node 17592319997947 53 .leaf .leaf) (.node 17592454479871 241 .leaf .leaf))) (.node 17594756828287 5279 (.node 17594636135863 1 (.node 17594620711903 367 .leaf .leaf) (.node 17594750651773 157 .leaf .leaf)) (.node 18164689764223 109 (.node 18164666921593 3739 .leaf .leaf) .leaf))) (.node 18166910394631 4591 (.node 18166872753661 80317 (.node 18164692909567 883 (.node 18164692895263 1 .leaf .leaf) (.node 18166856476921 43 .leaf .leaf)) (.node 18166908452863 311 (.node 18166875899383 59 .leaf .leaf) .leaf)) (.node 18167187755071 29153 (.node 18166910521471 43 (.node 18166910517247 1 .leaf .leaf) (.node 18167118298423 41 .leaf .leaf)) (.node 20198326913671 1 (.node 20198178988543 1 .leaf .leaf) .leaf))))

def lookupPart31 : Table := (.node 21536476608223 76387 (.node 20855127984721 601 (.node 20852622301183 1 (.node 20198468060167 3125957 (.node 20198458147327 1479217 .leaf .leaf) (.node 20198776296067 1 .leaf .leaf)) (.node 20855122740511 1762793 (.node 20854994117623 3407 .leaf .leaf) .leaf)) (.node 20855391898111 47 (.node 20855247669247 193 (.node 20855247669181 83 .leaf .leaf) (.node 20855287414783 97 .leaf .leaf)) (.node 20855605673983 27259 (.node 20855526117367 1459 .leaf .leaf) .leaf))) (.node 26698359114247 2579 (.node 25857203974141 53 (.node 23944997870641 251 (.node 21536612724607 5011 .leaf .leaf) (.node 25854061276621 107 .leaf .leaf)) (.node 26698053354463 109 (.node 25857204887551 5477 .leaf .leaf) .leaf)) (.node 28748535448351 73 (.node 28748521230733 153877 (.node 27570257275207 1 .leaf .leaf) (.node 28748523261823 28393 .leaf .leaf)) (.node 29679599135737 1217 (.node 28748747698687 929 .leaf .leaf) .leaf))))

def lookupPart32 : Table := (.node 29683626214687 5507 (.node 29683392332287 101 (.node 29683165980151 32359 (.node 29679983917183 227 (.node 29679982868863 43 .leaf .leaf) (.node 29679986014207 179 .leaf .leaf)) (.node 29683383033727 1 (.node 29683379888023 13751 .leaf .leaf) .leaf)) (.node 29683549738981 1 (.node 29683395616543 109 (.node 29683392446431 265781 .leaf .leaf) (.node 29683399782271 659 .leaf .leaf)) (.node 29683626024991 1 (.node 29683607404543 173 .leaf .leaf) .leaf))) (.node 30645495748831 1 (.node 30645086854111 139 (.node 30641360604391 1511 (.node 29684061913333 67 .leaf .leaf) (.node 30645057628621 4831 .leaf .leaf)) (.node 30645437535883 439 (.node 30645116076031 113 .leaf .leaf) .leaf)) (.node 30649003275661 1 (.node 30648644571133 883 (.node 30648644542591 701 .leaf .leaf) (.node 30648645484543 1451 .leaf .leaf)) (.node 30649237372927 1 (.node 30649237102591 137 .leaf .leaf) .leaf))))

def lookupPart33 : Table := (.node 34071710336263 73 (.node 33002791440511 1 (.node 31649960755327 32261 (.node 30649704781027 41 (.node 30649354287367 1 .leaf .leaf) (.node 30653348879233 61 .leaf .leaf)) (.node 32998779026167 137 (.node 31650158993407 43 .leaf .leaf) .leaf)) (.node 33003051421663 101 (.node 33002807562271 53 (.node 33002805658111 1571 .leaf .leaf) (.node 33002807681281 1 .leaf .leaf)) (.node 33003067599121 1 (.node 33003051421687 541 .leaf .leaf) .leaf))) (.node 34072059455761 109 (.node 34071809925367 1202779 (.node 34071807828481 1 (.node 34071793676671 349 .leaf .leaf) (.node 34071809925247 162973 .leaf .leaf)) (.node 34072045303831 58481 (.node 34071961962823 1289 .leaf .leaf) .leaf)) (.node 34072630724623 63809 (.node 34072110759943 167 (.node 34072094050303 461 .leaf .leaf) (.node 34072110823423 5647 .leaf .leaf)) (.node 34075902501637 199 (.node 34075742111743 107 .leaf .leaf) .leaf))))

def lookupPart34 : Table := (.node 8796210462463 22039 (.node 4397576740351 59 (.node 3709971123181 71 (.node 2199329516983 1 lookupPart18 lookupPart19) (.node 4125381427711 1 lookupPart20 lookupPart21)) (.node 7420891366897 103 (.node 5213185409023 181399 lookupPart22 lookupPart23) (.node 8519000343361 49547 lookupPart24 lookupPart25))) (.node 17592001495423 97 (.node 14841696223231 1433 (.node 10427576612863 89 lookupPart26 lookupPart27) (.node 16501395720223 157 lookupPart28 lookupPart29)) (.node 29679955608817 1958897 (.node 20198338101247 31249 lookupPart30 lookupPart31) (.node 30649295830147 53527 lookupPart32 lookupPart33))))

def lookupPart35 : Table := (.node 35179942916191 2178263 (.node 35175749128063 2335693 (.node 34076660498431 131041 (.node 34076173033471 79 (.node 34075999977463 67 .leaf .leaf) (.node 34076641623847 97 .leaf .leaf)) (.node 35175581376511 191 (.node 35175514292221 41 .leaf .leaf) (.node 35175732353023 1709 .leaf .leaf))) (.node 35179842253183 349 (.node 35179666114591 47 (.node 35179597957813 162413 .leaf .leaf) (.node 35179758387583 107 .leaf .leaf)) (.node 35179875803263 53 (.node 35179873706503 99793 .leaf .leaf) .leaf))) (.node 35180613926911 61 (.node 35180077105153 13691 (.node 35179976466463 3643 (.node 35179959689311 937 .leaf .leaf) (.node 35180043567103 149 .leaf .leaf)) (.node 35180479707133 8935921 (.node 35180278396663 4957 .leaf .leaf) .leaf)) (.node 35184095264767 31013 (.node 35184036545023 1 (.node 35184027107857 61 .leaf .leaf) (.node 35184094183423 1 .leaf .leaf)) (.node 35184631082863 277 (.node 35184505779193 3358099 .leaf .leaf) .leaf))))

def lookupPart36 : Table := (.node 36328944112777 131 (.node 35189287188511 103 (.node 35185445838847 433 (.node 35184808294903 53 (.node 35184705535207 79 .leaf .leaf) (.node 35184908951551 61 .leaf .leaf)) (.node 35189237361631 41 (.node 35189235330541 61987 .leaf .leaf) .leaf)) (.node 35189513656447 2791501 (.node 35189496253567 1 (.node 35189292129031 139 .leaf .leaf) (.node 35189497241341 4632781 .leaf .leaf)) (.node 35189518628863 71633 (.node 35189514439711 5482079 .leaf .leaf) .leaf))) (.node 36329385753607 747977 (.node 36329344877821 8161 (.node 36329247216607 32251 (.node 36329152015231 73 .leaf .leaf) (.node 36329329649401 41 .leaf .leaf)) (.node 36329381625343 73 (.node 36329351168503 3868019 .leaf .leaf) .leaf)) (.node 36333535232317 1 (.node 36329385818623 5501 (.node 36329385790591 1 .leaf .leaf) (.node 36329385819127 2273 .leaf .leaf)) (.node 36333587234743 4409 (.node 36333586956817 1 .leaf .leaf) .leaf))))

def lookupPart37 : Table := (.node 41709988235263 1 (.node 40396627940797 173 (.node 40391850815101 101 (.node 36333747604471 1 (.node 36333710856697 67 .leaf .leaf) (.node 36333821034493 197 .leaf .leaf)) (.node 40396357978111 1 (.node 40392004885447 28081 .leaf .leaf) (.node 40396615471231 983 .leaf .leaf))) (.node 41705443493887 15137 (.node 40396676194561 4339 (.node 40396656313471 1 .leaf .leaf) (.node 41705214869503 263 .leaf .leaf)) (.node 41706119647363 43 (.node 41705483239423 78203 .leaf .leaf) .leaf))) (.node 43073225293831 1 (.node 41710574895103 5023 (.node 41710492852351 727 (.node 41710226903551 67 .leaf .leaf) (.node 41710495338367 257 .leaf .leaf)) (.node 43072953177601 1189933 (.node 41711052234751 257 .leaf .leaf) .leaf)) (.node 50085712419871 101 (.node 45048102306631 4049 (.node 45048099138247 101 .leaf .leaf) (.node 50085680572813 1 .leaf .leaf)) (.node 51714435350527 27817 (.node 51714409767967 79 .leaf .leaf) .leaf))))

def lookupPart38 : Table := (.node 59359745560447 57601 (.node 57497499459583 1 (.node 57497045508103 174613 (.node 55140514550413 86531 (.node 53396106708991 241 .leaf .leaf) (.node 57497042461471 4102493 .leaf .leaf)) (.node 57497495389441 1 (.node 57497467088881 281 .leaf .leaf) .leaf)) (.node 59359534317757 1 (.node 57497531830303 1699 (.node 57497523832831 1291 .leaf .leaf) (.node 59359311504631 179 .leaf .leaf)) (.node 59359665876607 191 (.node 59359537970911 61 .leaf .leaf) .leaf))) (.node 59366761873183 141917 (.node 59359967834623 179 (.node 59359779110623 41 (.node 59359770723103 125791 .leaf .leaf) (.node 59359909120741 47 .leaf .leaf)) (.node 59366751913207 251 (.node 59360005578751 10429 .leaf .leaf) .leaf)) (.node 59366784662791 613 (.node 59366781239263 1913 (.node 59366765018887 89 .leaf .leaf) (.node 59366783698093 67 .leaf .leaf)) (.node 59367042860977 233 (.node 59366799621631 131 .leaf .leaf) .leaf))))

def lookupPart39 : Table := (.node 61291167366787 293 (.node 61289939861503 47 (.node 59367252426751 1 (.node 59367252049981 292549 (.node 59367223328767 43 .leaf .leaf) (.node 59367252050047 108013 .leaf .leaf)) (.node 59367931933567 389 (.node 59367252443647 257 .leaf .leaf) (.node 61282750434271 197 .leaf .leaf))) (.node 61290991481281 1553 (.node 61290290347903 103 (.node 61290115257247 1 .leaf .leaf) (.node 61290641269201 151 .leaf .leaf)) (.node 61290992021887 1 (.node 61290991497661 691 .leaf .leaf) .leaf))) (.node 61298007075607 1 (.node 61297656332287 517549 (.node 61297304556031 631 (.node 61291225563643 1 .leaf .leaf) (.node 61297597865983 16381 .leaf .leaf)) (.node 61298006551321 5666209 (.node 61297773219967 59 .leaf .leaf) .leaf)) (.node 61298474744071 2480563 (.node 61298474221561 81371 (.node 61298357828293 1 .leaf .leaf) (.node 61298474737663 4014497 .leaf .leaf)) (.node 61299175726933 1 (.node 61298533201291 131 .leaf .leaf) .leaf))))

def lookupPart40 : Table := (.node 68143587353311 107 (.node 66006066283537 67 (.node 63300317986783 307 (.node 61306704835591 97 (.node 61299643920583 1 .leaf .leaf) (.node 63292594549957 53 .leaf .leaf)) (.node 66005615378431 1 (.node 66005091357727 127 .leaf .leaf) .leaf)) (.node 68143290682903 571 (.node 66006135214111 11131 (.node 66006102843391 1 .leaf .leaf) (.node 66006890689591 27583 .leaf .leaf)) (.node 68143583159557 92317 (.node 68143424866303 73 .leaf .leaf) .leaf))) (.node 68144221650943 5167 (.node 68144086413877 1 (.node 68143619850751 1 (.node 68143619850367 2699 .leaf .leaf) (.node 68144026688761 1 .leaf .leaf)) (.node 68144156647681 3322727 (.node 68144124157951 28109 .leaf .leaf) .leaf)) (.node 68151869998087 1 (.node 68151467974783 1 (.node 68145001499671 1 .leaf .leaf) (.node 68151483207943 25849 .leaf .leaf)) (.node 68151999954943 193 (.node 68151971287303 43 .leaf .leaf) .leaf))))

def lookupPart41 : Table := (.node 70359885807487 7129 (.node 70351498256383 1 (.node 68153043836923 1 (.node 68152411062271 113 (.node 68152407000031 61 .leaf .leaf) (.node 68152784119807 439 .leaf .leaf)) (.node 70351296954271 683 (.node 68153287442047 55127 .leaf .leaf) (.node 70351397605471 82009 .leaf .leaf))) (.node 70359617404927 137 (.node 70359550289023 131 (.node 70359531457297 1326551 .leaf .leaf) (.node 70359616389247 1 .leaf .leaf)) (.node 70359751606783 43 (.node 70359751589887 1 .leaf .leaf) .leaf))) (.node 70361227837441 191977 (.node 70360556793343 25097 (.node 70359915184837 1 (.node 70359885832351 1 .leaf .leaf) (.node 70359952932991 24767 .leaf .leaf)) (.node 70360959414271 157219 (.node 70360892341471 1 .leaf .leaf) .leaf)) (.node 70367987107381 1 (.node 70362301480957 55667 (.node 70361227845631 43 .leaf .leaf) (.node 70367653662847 1 .leaf .leaf)) (.node 70368072041473 47 (.node 70368056312863 59 .leaf .leaf) .leaf))))

def lookupPart42 : Table := (.node 70378474469377 71 (.node 70369549481983 1 (.node 70368993732391 1 (.node 70368408633727 43 (.node 70368206127103 1 .leaf .leaf) (.node 70368542818303 1 .leaf .leaf)) (.node 70369415264767 857581 (.node 70369264262911 3061 .leaf .leaf) .leaf)) (.node 70370891675647 577 (.node 70369817919487 1 (.node 70369616589823 359 .leaf .leaf) (.node 70370623238143 2503 .leaf .leaf)) (.node 70378470661087 1183271 (.node 70378029913207 9085471 .leaf .leaf) .leaf))) (.node 70379037143551 313331 (.node 70378997479423 1847 (.node 70378990420477 990281 (.node 70378990020991 181 .leaf .leaf) (.node 70378992507133 113 .leaf .leaf)) (.node 70379037102343 1 (.node 70379027313151 193 .leaf .leaf) .leaf)) (.node 72658693949431 48163 (.node 72658343249383 157 (.node 72658303719697 389 .leaf .leaf) (.node 72658655105017 1301 .leaf .leaf)) (.node 72666966632713 8443 (.node 72658771581181 1 .leaf .leaf) .leaf))))

def lookupPart43 : Table := (.node 78249338662687 401 (.node 72667642068991 1171 (.node 72667174535167 1075409 (.node 72667087789951 337 (.node 72667070464633 113 .leaf .leaf) (.node 72667174469503 541 .leaf .leaf)) (.node 72667495208941 1 (.node 72667491014647 613 .leaf .leaf) (.node 72667641578527 43 .leaf .leaf))) (.node 72668742369403 137 (.node 72668006144983 883 (.node 72667642085887 8150033 .leaf .leaf) (.node 72668461232167 103 .leaf .leaf)) (.node 78248722381303 83 (.node 72668751020287 71 .leaf .leaf) .leaf))) (.node 80793255959287 3259 (.node 80792715645457 1 (.node 80784009703303 61 (.node 80783547528121 37117 .leaf .leaf) (.node 80792710983967 109 .leaf .leaf)) (.node 80793230903617 309493 (.node 80792715956221 1 .leaf .leaf) .leaf)) (.node 80793832589311 163 (.node 80793312626941 269 (.node 80793307654687 97 .leaf .leaf) (.node 80793352404991 1 .leaf .leaf)) (.node 80793872236543 35381 (.node 80793872212231 1 .leaf .leaf) .leaf))))

def lookupPart44 : Table := (.node 95779375229623 251 (.node 83420448834823 103 (.node 83410847209471 101 (.node 83400784476103 487 (.node 80795105184271 233 .leaf .leaf) (.node 83410350182911 149 .leaf .leaf)) (.node 83420374251007 193 (.node 83419956581503 683 .leaf .leaf) .leaf)) (.node 86145891516127 1721 (.node 83420490962047 1 (.node 83420448834847 1 .leaf .leaf) (.node 83422104469471 1 .leaf .leaf)) (.node 86146450587661 1 (.node 86145896177617 1 .leaf .leaf) .leaf))) (.node 103428885087223 283 (.node 103428819550207 577 (.node 100171423070461 107 (.node 98894591664391 1 .leaf .leaf) (.node 103416245106487 79 .leaf .leaf)) (.node 103428826855687 743 (.node 103428826824703 113 .leaf .leaf) .leaf)) (.node 106793435529343 461 (.node 106779177715711 397 (.node 103430405056123 641 .leaf .leaf) (.node 106792010639623 191 .leaf .leaf)) (.node 110281029100831 461059 (.node 106793436456991 2399297 .leaf .leaf) .leaf))))

def lookupPart45 : Table := (.node 118719489024007 1 (.node 114994996888063 257 (.node 114994930115557 1153 (.node 114994141793407 311 (.node 114994080860767 1 .leaf .leaf) (.node 114994150964983 43 .leaf .leaf)) (.node 114994990794751 59 (.node 114994990778881 3373 .leaf .leaf) (.node 114994991048647 11197 .leaf .leaf))) (.node 118719068635513 2011 (.node 118718396542951 389 (.node 114995000220343 239 .leaf .leaf) (.node 118718906092153 45641 .leaf .leaf)) (.node 118719264652927 89 (.node 118719075941887 2677 .leaf .leaf) .leaf))) (.node 118733495437873 1 (.node 118720010895391 397 (.node 118719952706527 239 (.node 118719822435271 761 .leaf .leaf) (.node 118720010649727 41 .leaf .leaf)) (.node 118733343319543 1 (.node 118733230085941 73 .leaf .leaf) .leaf)) (.node 118733598981121 32507 (.node 118733540785597 97 (.node 118733532134911 3858523 .leaf .leaf) (.node 118733570934751 7589 .leaf .leaf)) (.node 118733599129087 191 (.node 118733599129063 491 .leaf .leaf) .leaf))))

def lookupPart46 : Table := (.node 118736300082943 269851 (.node 118734927568183 1 (.node 118734504853501 167 (.node 118734439350271 137 (.node 118734198955927 167 .leaf .leaf) (.node 118734488336383 353557 .leaf .leaf)) (.node 118734505115647 43 (.node 118734504858751 5021 .leaf .leaf) .leaf)) (.node 118736237167423 151 (.node 118735788425887 239 (.node 118735381516351 1 .leaf .leaf) (.node 118735796814463 89 .leaf .leaf)) (.node 118736249750527 1 (.node 118736241361783 73 .leaf .leaf) .leaf))) (.node 122580230498113 4349 (.node 122579645947201 5471 (.node 122564916358783 149 (.node 118736316831871 179 .leaf .leaf) (.node 122579645920441 1 .leaf .leaf)) (.node 122579879751997 53 (.node 122579879722561 71 .leaf .leaf) .leaf)) (.node 122580464304127 43 (.node 122580230514493 89 (.node 122580230514487 1 .leaf .leaf) (.node 122580347416447 1 .leaf .leaf)) (.node 122581982995327 43 (.node 122581516373527 1 .leaf .leaf) .leaf))))

def lookupPart47 : Table := (.node 126585189100807 79 (.node 122596714608013 1 (.node 122595195748351 167 (.node 122582276274571 59 (.node 122581984043773 1 .leaf .leaf) (.node 122594611165447 16339 .leaf .leaf)) (.node 122595312662527 271 (.node 122595305357311 659 .leaf .leaf) (.node 122596014149431 461 .leaf .leaf))) (.node 122597417042431 43 (.node 122596949491711 439 (.node 122596948410367 673 .leaf .leaf) (.node 122597066402137 197 .leaf .leaf)) (.node 122613464810257 1 (.node 122613457741063 673 .leaf .leaf) .leaf))) (.node 132010223591101 1 (.node 126600643280863 52567 (.node 126600643272703 459421 (.node 126585203711767 1 .leaf .leaf) (.node 126600643278847 1973 .leaf .leaf)) (.node 131996090915581 7529 (.node 131995116104671 3391 .leaf .leaf) .leaf)) (.node 136271611566841 181 (.node 132012197562367 67 (.node 132011222632447 1 .leaf .leaf) (.node 132014284997767 1699 .leaf .leaf)) (.node 136287174706687 6701 (.node 136286589753343 919 .leaf .leaf) .leaf))))

def lookupPart48 : Table := (.node 136303739996167 137 (.node 136288183352311 67 (.node 136287403503583 14947 (.node 136287239701471 1 (.node 136287239700991 347 .leaf .leaf) (.node 136287361238023 9241 .leaf .leaf)) (.node 136288053377521 47 (.node 136287923339263 139 .leaf .leaf) .leaf)) (.node 136288248315871 1 (.node 136288248307711 823 (.node 136288237823047 1 .leaf .leaf) (.node 136288248315391 7781101 .leaf .leaf)) (.node 136303618394623 499 (.node 136290002999341 211 .leaf .leaf) .leaf))) (.node 136304692133887 31723 (.node 136304009682943 43 (.node 136304007839743 1 (.node 136303748384767 1 .leaf .leaf) (.node 136304008331263 233 .leaf .leaf)) (.node 136304616636631 89 (.node 136304040149503 1 .leaf .leaf) .leaf)) (.node 136306641993727 1 (.node 136305567715321 367 (.node 136304814000127 1061 .leaf .leaf) (.node 136306566495391 53 .leaf .leaf)) (.node 136307161694203 239 (.node 136307094846463 257 .leaf .leaf) .leaf))))

def lookupPart49 : Table := (.node 140719234875391 59 (.node 140718995806261 41 (.node 140702459707903 8807 (.node 140702124205183 2401409 (.node 140702057168887 353 .leaf .leaf) (.node 140702325506047 827 .leaf .leaf)) (.node 140705277657121 2528497 (.node 140702593908607 1 .leaf .leaf) (.node 140718695911687 619 .leaf .leaf))) (.node 140719232778493 1 (.node 140719197131263 1483 (.node 140719098561793 37783 .leaf .leaf) (.node 140719232516383 61 .leaf .leaf)) (.node 140719234809343 51169 (.node 140719234778623 1 .leaf .leaf) .leaf))) (.node 140735307325567 1 (.node 140719905816583 47 (.node 140719771615231 41 (.node 140719503179263 3623821 .leaf .leaf) (.node 140719771664701 27827 .leaf .leaf)) (.node 140722321487863 239 (.node 140722254377983 107 .leaf .leaf) .leaf)) (.node 140737488355327 2351 (.node 140735338520593 251 (.node 140735307325693 9717443 .leaf .leaf) (.node 140736108431431 137 .leaf .leaf)) (.node 140738822140831 47 (.node 140738696310271 1 .leaf .leaf) .leaf))))

def lookupPart50 : Table := (.node 145316988866431 12799 (.node 140757168516127 1 (.node 140741783355391 31489 (.node 140739635838943 2167447 (.node 140739635806207 109 .leaf .leaf) (.node 140739635838973 41 .leaf .leaf)) (.node 140756949446527 43 (.node 140756941322167 61 .leaf .leaf) .leaf)) (.node 140758050142207 709 (.node 140757988965367 6653 (.node 140757985014271 827 .leaf .leaf) (.node 140757996551533 33863 .leaf .leaf)) (.node 145316608060927 457 (.node 145316400158473 1 .leaf .leaf) .leaf))) (.node 145334990417887 67 (.node 145317543276511 71 (.node 145317543014431 239 (.node 145317542655007 47 .leaf .leaf) (.node 145317543162361 4723 .leaf .leaf)) (.node 145334843426791 302273 (.node 145334175317761 1 .leaf .leaf) .leaf)) (.node 145336011046903 51043 (.node 145335259234303 1 (.node 145334998532413 397 .leaf .leaf) (.node 145335284400127 11131 .leaf .leaf)) (.node 145336566696511 41 (.node 145336012289521 43 .leaf .leaf) .leaf))))

def lookupPart51 : Table := (.node 72667062076093 1 (.node 59367082698817 6719 (.node 36333587260447 439 (.node 35184640520191 521 lookupPart35 lookupPart36) (.node 53395954391071 79 lookupPart37 lookupPart38)) (.node 68152373445697 103 (.node 61299410086351 67 lookupPart39 lookupPart40) (.node 70368188432383 73523 lookupPart41 lookupPart42))) (.node 122581983519481 1 (.node 114980961443713 7057 (.node 80793872240671 131 lookupPart43 lookupPart44) (.node 118734165413503 181 lookupPart45 lookupPart46)) (.node 136307161948417 1 (.node 136287231313927 6673 lookupPart47 lookupPart48) (.node 140739635707903 83 lookupPart49 lookupPart50))))

def lookupPart52 : Table := (.node 161589170427427 71 (.node 161585431912447 1 (.node 161566979870431 4129 (.node 145336947630463 41 (.node 145336930328761 239 .leaf .leaf) (.node 161566746918391 1 .leaf .leaf)) (.node 161585431908343 131 (.node 161568019406623 1777 .leaf .leaf) (.node 161585431912441 53 .leaf .leaf))) (.node 161586704499217 409 (.node 161586511763191 4027 (.node 161586511656433 79 .leaf .leaf) (.node 161586625253887 1 .leaf .leaf)) (.node 161587744735231 1 (.node 161586704809951 11801 .leaf .leaf) .leaf))) (.node 166840981768711 617 (.node 166821773975551 73 (.node 166819904804863 26309 (.node 161590210329697 1 .leaf .leaf) (.node 166820620809727 2851 .leaf .leaf)) (.node 166840907614207 1 (.node 166839908190751 257 .leaf .leaf) .leaf)) (.node 166841225805823 3793 (.node 166840986896383 103 (.node 166840981924093 1607 .leaf .leaf) (.node 166841024188543 1 .leaf .leaf)) (.node 166844208938941 1907 (.node 166841822240767 457 .leaf .leaf) .leaf))))

def lookupPart53 : Table := (.node 200342849679487 67 (.node 197763766701751 43 (.node 172292901175327 3185867 (.node 172291792355233 227 (.node 166847391242173 239 .leaf .leaf) (.node 172292901175321 6088009 .leaf .leaf)) (.node 180192409226527 53 (.node 180192396552991 241 .leaf .leaf) .leaf)) (.node 200342732906941 1 (.node 197787910423057 1 (.node 197765039296711 53 .leaf .leaf) (.node 197787910694977 1133837 .leaf .leaf)) (.node 200342849608081 769 (.node 200342807216737 97 .leaf .leaf) .leaf))) (.node 206857741402111 3643 (.node 206857639071871 89 (.node 206832402470983 67 (.node 206832387923767 47 .leaf .leaf) (.node 206857631793151 2741 .leaf .leaf)) (.node 206857653709591 1 (.node 206857639100383 1 .leaf .leaf) .leaf)) (.node 213558355430977 233 (.node 206860021012921 1987 (.node 206857770174463 67 .leaf .leaf) (.node 206860136161201 60607 .leaf .leaf)) (.node 213561614986297 83 (.node 213558355431391 139 .leaf .leaf) .leaf))))

def lookupPart54 : Table := (.node 237438663506431 41 (.node 229989967943041 1 (.node 229988171940343 2029 (.node 213586872940807 151 (.node 213586872913951 1 .leaf .leaf) (.node 229988169845887 2063 .leaf .leaf)) (.node 229988316084223 2273 (.node 229988202850621 103 .leaf .leaf) (.node 229989870450103 256219 .leaf .leaf))) (.node 237437246018527 2297 (.node 229990014594943 42990419 (.node 229989981557767 1 .leaf .leaf) (.node 229990095331327 2531 .leaf .leaf)) (.node 237438512530783 10949 (.node 237438137271031 33767 .leaf .leaf) .leaf))) (.node 237467060075551 673 (.node 237439905413023 67 (.node 237439636482967 1 (.node 237439115918401 582013 .leaf .leaf) (.node 237439883919871 706921 .leaf .leaf)) (.node 237465271224637 14767 (.node 237440022315007 5987 .leaf .leaf) .leaf)) (.node 237467139571327 89 (.node 237467124843007 1217 (.node 237467060731261 30013 .leaf .leaf) (.node 237467138651167 743 .leaf .leaf)) (.node 237468196609663 443 (.node 237467198486527 11031239 .leaf .leaf) .leaf))))

def lookupPart55 : Table := (.node 245159058178807 1 (.node 237471568463071 163 (.node 237468876007423 107 (.node 237468509586481 1 (.node 237468330825223 8783 .leaf .leaf) (.node 237468557295103 566431 .leaf .leaf)) (.node 237469008200191 1 (.node 237468976676863 61 .leaf .leaf) .leaf)) (.node 237472499501053 97 (.node 237472482723583 197 (.node 237471727816711 1 .leaf .leaf) (.node 237472495306687 47 .leaf .leaf)) (.node 245159058038317 1 (.node 245129598915001 4895197 .leaf .leaf) .leaf))) (.node 245161162440703 139 (.node 245160680220151 20233 (.node 245160461000893 449 (.node 245159759504887 1 .leaf .leaf) (.node 245160461028991 239 .leaf .leaf)) (.node 245160928579711 117959 (.node 245160811692031 71 .leaf .leaf) .leaf)) (.node 245163967038961 1 (.node 245163965925127 131 (.node 245163032747053 47 .leaf .leaf) (.node 245163965990623 6469 .leaf .leaf)) (.node 245164903274623 127 (.node 245163967959103 1 .leaf .leaf) .leaf))))

def lookupPart56 : Table := (.node 253170363588871 2718263 (.node 245197640345407 41 (.node 245191092879871 1 (.node 245190391382527 1 (.node 245189218224127 113 .leaf .leaf) (.node 245190625329151 331 .leaf .leaf)) (.node 245193896886271 1 (.node 245193896886247 79159 .leaf .leaf) (.node 245193898976287 6043 .leaf .leaf))) (.node 245226880831501 233 (.node 245226793354393 73 (.node 245226773708557 1 .leaf .leaf) (.node 245226819342367 71 .leaf .leaf)) (.node 245226929636383 113 (.node 245226923294263 853049 .leaf .leaf) .leaf))) (.node 264020365430911 41 (.node 253201286561791 1493 (.node 253170378199831 107 (.node 253170378185233 13768373 .leaf .leaf) (.node 253170407227741 2503 .leaf .leaf)) (.node 263989225043581 5813 (.node 253201315789063 79 .leaf .leaf) .leaf)) (.node 264022331523583 109 (.node 264020446928317 113 (.node 264020380664071 2017 .leaf .leaf) (.node 264022315275391 241 .leaf .leaf)) (.node 264022445137951 79 (.node 264022331524087 307 .leaf .leaf) .leaf))))

def lookupPart57 : Table := (.node 272576106755047 3624059 (.node 272573767089853 1 (.node 264027562758367 1843993 (.node 264024540792967 12253 (.node 264022461450247 43 .leaf .leaf) (.node 264025483011013 71 .leaf .leaf)) (.node 272543223117301 1 (.node 272542573259743 4817 .leaf .leaf) .leaf)) (.node 272574739316743 59 (.node 272574479403007 457 (.node 272574462627847 433 .leaf .leaf) (.node 272574738333823 1 .leaf .leaf)) (.node 272574806880223 9377 (.node 272574742019773 241 .leaf .leaf) .leaf))) (.node 272576886014023 89 (.node 272576496631807 1 (.node 272576475646093 53 (.node 272576345655511 197 .leaf .leaf) (.node 272576496615391 1 .leaf .leaf)) (.node 272576735627263 1 (.node 272576626590727 137 .leaf .leaf) .leaf)) (.node 272607236790271 67 (.node 272580005998687 1802651 (.node 272578898542723 113 .leaf .leaf) (.node 272605920116863 1 .leaf .leaf)) (.node 272607495720961 3919 (.node 272607480520831 1 .leaf .leaf) .leaf))))

def lookupPart58 : Table := (.node 281405590421887 4167127 (.node 272612176142401 1 (.node 272609493254431 83 (.node 272608079791231 3121 (.node 272608016728063 409897 .leaf .leaf) (.node 272609384140831 1 .leaf .leaf)) (.node 272610163687423 61 (.node 272609644249087 53 .leaf .leaf) (.node 272610164084767 103399 .leaf .leaf))) (.node 272617443736051 1 (.node 272613283979521 97 (.node 272612243768323 47 .leaf .leaf) (.node 272614323912703 3049 .leaf .leaf)) (.node 281404382610943 997 (.node 281403577407487 113 .leaf .leaf) .leaf))) (.node 281440063391743 122869 (.node 281439006359551 5779 (.node 281437391299153 20743 (.node 281436854956567 27138301 .leaf .leaf) (.node 281438125829191 401 .leaf .leaf)) (.node 281439660739351 93703 (.node 281439543229951 1279661 .leaf .leaf) .leaf)) (.node 281443837804543 1 (.node 281442764050303 2003 (.node 281440348534783 62903 .leaf .leaf) (.node 281443569365887 41 .leaf .leaf)) (.node 281444911382527 3623 (.node 281444911153183 8389 .leaf .leaf) .leaf))))

def lookupPart59 : Table := (.node 281514158284927 334093 (.node 281476050427903 1 (.node 281472292360183 12899 (.node 281470677565471 1 (.node 281470614651133 47 .leaf .leaf) (.node 281472023926783 142733 .leaf .leaf)) (.node 281474439839743 1 (.node 281473886192671 1 .leaf .leaf) .leaf)) (.node 281512119406081 3739 (.node 281477123899393 2794261 (.node 281477119967167 431 .leaf .leaf) (.node 281479271677951 9014141 .leaf .leaf)) (.node 281513931390463 751 (.node 281513881567741 5058491 .leaf .leaf) .leaf))) (.node 281516148574207 317 (.node 281516010428383 1 (.node 281515960605421 1 (.node 281514337032223 43 .leaf .leaf) (.node 281515969989697 239 .leaf .leaf)) (.node 281516116533247 1667 (.node 281516109252607 239 .leaf .leaf) .leaf)) (.node 290633216121823 2137 (.node 290633214878791 47 (.node 290632938918583 73 .leaf .leaf) (.node 290633215859743 1433 .leaf .leaf)) (.node 290634775797727 73 (.node 290633423322751 2963 .leaf .leaf) .leaf))))

def lookupPart60 : Table := (.node 290673894736633 43 (.node 290668351159807 180097 (.node 290635086553087 101 (.node 290635086324223 4219 (.node 290635053000703 1531 .leaf .leaf) (.node 290635086324727 61043 .leaf .leaf)) (.node 290668316557063 1 (.node 290666480252353 5200651 .leaf .leaf) (.node 290668350635521 43 .leaf .leaf))) (.node 290670535245823 359 (.node 290669963510461 269 (.node 290669737146241 389 .leaf .leaf) (.node 290670014390143 27779 .leaf .leaf)) (.node 290673844928671 151 (.node 290670566314111 61 .leaf .leaf) .leaf))) (.node 323134805996593 4785611 (.node 323131414256557 1709 (.node 300166487873281 139 (.node 290675004081151 53 .leaf .leaf) (.node 300166539849223 1 .leaf .leaf)) (.node 323133493836781 79 (.node 323133493582897 193 .leaf .leaf) .leaf)) (.node 323173230618751 1721 (.node 323170843935871 1 (.node 323136039337471 59 .leaf .leaf) (.node 323173023837151 45571249 .leaf .leaf)) (.node 323173409619967 1 (.node 323173250507773 4651 .leaf .leaf) .leaf))))

def lookupPart61 : Table := (.node 333683962707967 163 (.node 333643388837887 1201 (.node 333641320521463 59 (.node 323179187765047 3517 (.node 323179187396137 269 .leaf .leaf) (.node 323180420737087 307 .leaf .leaf)) (.node 333641718890503 1297 (.node 333641400731647 8741 .leaf .leaf) .leaf)) (.node 333679905881983 457 (.node 333648956916763 5569 (.node 333646809924643 47 .leaf .leaf) (.node 333679816070737 809 .leaf .leaf)) (.node 333683962706911 109 (.node 333681795339391 67 .leaf .leaf) .leaf))) (.node 360384793105537 479 (.node 333688417353721 1 (.node 333686270369791 572687 (.node 333684599005447 1601 .leaf .leaf) (.node 333687542956561 971 .leaf .leaf)) (.node 344585803593727 43 (.node 344583584710471 1 .leaf .leaf) .leaf)) (.node 395527533092737 101 (.node 372104118627841 127 (.node 360384818467327 199 .leaf .leaf) (.node 383119965930271 1 .leaf .leaf)) (.node 395575821467647 1597 (.node 395575820846113 10859 .leaf .leaf) .leaf))))

def lookupPart62 : Table := (.node 427168853671423 1 (.node 413715300122623 101 (.node 400685642741983 16381 (.node 400685444582503 1120291 (.node 400685430428263 1 .leaf .leaf) (.node 400685465813881 857 .leaf .leaf)) (.node 400685699232031 659 (.node 400685671050463 103 .leaf .leaf) (.node 413664775845751 83 .leaf .leaf))) (.node 413721795601507 97 (.node 413715482797087 1 (.node 413715307422751 3571 .leaf .leaf) (.node 413720042025397 1 .leaf .leaf)) (.node 427116710862847 569 (.node 427116709036477 1 .leaf .leaf) .leaf))) (.node 459976631152903 89 (.node 459976323443071 271 (.node 427173745827967 89 (.node 427173745827901 41 .leaf .leaf) (.node 459924040737037 313 .leaf .leaf)) (.node 459976567173631 1361 (.node 459976372189183 169079 .leaf .leaf) .leaf)) (.node 459979963179007 563 (.node 459979769208703 2090923 (.node 459979720462231 1871 .leaf .leaf) (.node 459979963115527 34469 .leaf .leaf)) (.node 459980029189441 5861 (.node 459979995668737 467 .leaf .leaf) .leaf))))

def lookupPart63 : Table := (.node 474880044601471 41 (.node 474879365197183 590929 (.node 474877956096031 1 (.node 474877093210297 1 (.node 474875850833143 1 .leaf .leaf) (.node 474877325964421 1 .leaf .leaf)) (.node 474879046497991 11299 (.node 474878232885247 663659 .leaf .leaf) .leaf)) (.node 474879776227327 1 (.node 474879591693823 41 (.node 474879365223943 499 .leaf .leaf) (.node 474879742674943 1 .leaf .leaf)) (.node 474880042598911 1 (.node 474879977529343 12591643 .leaf .leaf) .leaf))) (.node 474934283739007 127 (.node 474934275081247 1427 (.node 474934006917121 14629 (.node 474932920343767 1 .leaf .leaf) (.node 474934078208383 7433 .leaf .leaf)) (.node 474934279029247 1 (.node 474934277316607 1 .leaf .leaf) .leaf)) (.node 474936812600863 41017 (.node 474934395924487 1093243 (.node 474934329864703 853 .leaf .leaf) (.node 474934396516351 197 .leaf .leaf)) (.node 474937019172961 5189 (.node 474936846155263 307 .leaf .leaf) .leaf))))

def lookupPart64 : Table := (.node 490318116357613 1 (.node 474943455633421 409 (.node 474938019414007 1 (.node 474937752018943 1 (.node 474937718472703 1 .leaf .leaf) (.node 474937757401087 3607 .leaf .leaf)) (.node 474941526065407 83 (.node 474938019548737 617 .leaf .leaf) (.node 474943451507743 71 .leaf .leaf))) (.node 490260598553863 89 (.node 474945266393071 25360009 (.node 474944990613343 1 .leaf .leaf) (.node 490260133044727 1 .leaf .leaf)) (.node 490317882526951 73 (.node 490262003472391 18587 .leaf .leaf) .leaf))) (.node 490319519007991 499 (.node 490318584018943 10184233 (.node 490318583681767 53077 (.node 490318452504247 36473 .leaf .leaf) (.node 490318583788807 2081 .leaf .leaf)) (.node 490319518890247 199 (.node 490319051403751 47 .leaf .leaf) .leaf)) (.node 490320922057951 14107 (.node 490320454221823 1 (.node 490319519009773 389 .leaf .leaf) (.node 490320922001341 592289 .leaf .leaf)) (.node 490321857216511 3623 (.node 490321857212497 849127 .leaf .leaf) .leaf))))

def lookupPart65 : Table := (.node 490384052410591 1 (.node 490378313138143 677 (.node 490329804509143 347 (.node 490327931981311 1 (.node 490327000574143 1 .leaf .leaf) (.node 490327934077921 89 .leaf .leaf)) (.node 490378312681471 5570413 (.node 490377509346271 127 .leaf .leaf) .leaf)) (.node 490381221429247 5197 (.node 490378444668481 367 (.node 490378313138173 71 .leaf .leaf) (.node 490380782765053 541 .leaf .leaf)) (.node 490381250650111 1191247 (.node 490381246464007 89 .leaf .leaf) .leaf))) (.node 490389668169727 42088913 (.node 490386862626343 3413 (.node 490384056604417 9551 (.node 490384056597727 4624903 .leaf .leaf) (.node 490386394956103 43 .leaf .leaf)) (.node 490388733282367 331 (.node 490388265608551 53 .leaf .leaf) .leaf)) (.node 490397151378943 14593 (.node 490393405815463 7691 (.node 490389668597887 14747 .leaf .leaf) (.node 490397151364663 47 .leaf .leaf)) (.node 490453530091801 431 (.node 490453519108621 4871 .leaf .leaf) .leaf))))

def lookupPart66 : Table := (.node 528048790249471 1193 (.node 506410300213627 1 (.node 506398709578561 1 (.node 490453859264833 67 (.node 490453630022077 47 .leaf .leaf) (.node 506340814847071 15773 .leaf .leaf)) (.node 506402573115391 281 (.node 506399372085247 227 .leaf .leaf) .leaf)) (.node 528044890529791 113 (.node 528040894364407 144967 (.node 528040730607937 47 .leaf .leaf) (.node 528044663048191 619 .leaf .leaf)) (.node 528045053525887 2969 (.node 528044922011911 1 .leaf .leaf) .leaf))) (.node 545086446267367 4260551 (.node 528052980353551 1 (.node 528048822747007 1049 (.node 528048822746623 1 .leaf .leaf) (.node 528049081585951 1163 .leaf .leaf)) (.node 545086446234601 1 (.node 528057139991071 67 .leaf .leaf) .leaf)) (.node 545152733409247 1 (.node 545148698826751 73 (.node 545146494262393 79 .leaf .leaf) (.node 545148958806007 2833 .leaf .leaf)) (.node 545152993261567 83 (.node 545152993230847 1 .leaf .leaf) .leaf))))

def lookupPart67 : Table := (.node 545218768281661 347 (.node 545214959984671 7159 (.node 545211864648007 1074683 (.node 545211743798143 15739 (.node 545153504804863 47 .leaf .leaf) (.node 545211743798263 3907 .leaf .leaf)) (.node 545214927487297 239 (.node 545214471483397 757 .leaf .leaf) .leaf)) (.node 545215754049607 17029 (.node 545214993539071 43 (.node 545214961041661 59 .leaf .leaf) (.node 545215128805117 43 .leaf .leaf)) (.node 545218466546527 1 (.node 545216033202241 89 .leaf .leaf) .leaf))) (.node 545224350695383 277 (.node 545222272957951 61 (.node 545220328423423 167 (.node 545219256000511 1 .leaf .leaf) (.node 545222270861287 1 .leaf .leaf)) (.node 545222408218381 839 (.node 545222407964173 1 .leaf .leaf) .leaf)) (.node 545227607884291 373 (.node 545226265981567 197 (.node 545224488060943 3593 .leaf .leaf) (.node 545226567974911 19181 .leaf .leaf)) (.node 545228647793671 251 (.node 545228647698463 109 .leaf .leaf) .leaf))))

def lookupPart68 : Table := (.node 290635036227583 71 (.node 245189156569087 1 (.node 213583817564287 41 (.node 166844845129723 47 lookupPart52 lookupPart53) (.node 237468297272671 107 lookupPart54 lookupPart55)) (.node 272607496769533 179 (.node 264022460490241 173 lookupPart56 lookupPart57) (.node 281470539154513 1 lookupPart58 lookupPart59))) (.node 474937113541633 43 (.node 395578366657567 937 (.node 323175330357247 1 lookupPart60 lookupPart61) (.node 474873586171807 71 lookupPart62 lookupPart63)) (.node 490453604034103 1 (.node 490325125959847 32603089 lookupPart64 lookupPart65) (.node 545153253244927 97 lookupPart66 lookupPart67))))

def lookupPart69 : Table := (.node 562879086460927 1 (.node 562874657833471 118273 (.node 562821110628487 269 (.node 562808228675551 67 (.node 562806081732541 1451 .leaf .leaf) (.node 562811986049023 421 .leaf .leaf)) (.node 562873567325023 7841 (.node 562872644829181 25574831 .leaf .leaf) (.node 562873718300671 1 .leaf .leaf))) (.node 562876939501567 16894441 (.node 562875983225047 83 (.node 562874783646751 4127 .leaf .leaf) (.node 562876134201343 983 .leaf .leaf)) (.node 562878012852223 107 (.node 562877476050943 79 .leaf .leaf) .leaf))) (.node 562887138731767 97 (.node 562881233682463 47 (.node 562879589913631 118799 (.node 562879086658807 271 .leaf .leaf) (.node 562880697073663 308813 .leaf .leaf)) (.node 562884454346623 1 (.node 562883381116933 61 .leaf .leaf) .leaf)) (.node 562941229302271 1 (.node 562887674789953 607 (.node 562887138732031 59 .leaf .leaf) (.node 562889822830591 1 .leaf .leaf)) (.node 562944433725727 193 (.node 562944416948743 389 .leaf .leaf) .leaf))))

def lookupPart70 : Table := (.node 562956932718463 431 (.node 562949953421311 127 (.node 562945658445823 53 (.node 562945524236287 3229 (.node 562944584720383 43 .leaf .leaf) (.node 562945649016823 43 .leaf .leaf)) (.node 562948342546423 316321 (.node 562947235515487 2647 .leaf .leaf) .leaf)) (.node 562954785241087 83 (.node 562952092467103 5399 (.node 562951949859127 14713 .leaf .leaf) (.node 562954238885743 36587 .leaf .leaf)) (.node 562956932716543 7331 (.node 562956395855863 1 .leaf .leaf) .leaf))) (.node 563028673329223 12941 (.node 563028296680831 42457 (.node 562964985380857 67 (.node 562963503545857 1 .leaf .leaf) (.node 563027765288671 59 .leaf .leaf)) (.node 563028595016191 2508823 (.node 563028356347903 347 .leaf .leaf) .leaf)) (.node 563031955861471 1 (.node 563031888713197 61519 (.node 563028674064511 709 .leaf .leaf) (.node 563031921210841 491 .leaf .leaf)) (.node 563032297046143 218381 (.node 563032296818743 113 .leaf .leaf) .leaf))))

def lookupPart71 : Table := (.node 581336635211263 71 (.node 581270172057727 25933 (.node 581267886268423 1526639 (.node 581266432243711 277 (.node 581264214093313 26513 .leaf .leaf) (.node 581267854815103 151 .leaf .leaf)) (.node 581270106005503 1 (.node 581267955465727 911 .leaf .leaf) (.node 581270170620031 9171367 .leaf .leaf))) (.node 581332961028991 131 (.node 581270172649471 13229 (.node 581270172649447 1 .leaf .leaf) (.node 581270173106047 1730741 .leaf .leaf)) (.node 581336563717087 20759 (.node 581336496608743 3607 .leaf .leaf) .leaf))) (.node 581339961671551 61 (.node 581339373707167 127 (.node 581337395755903 179 (.node 581336701271047 863 .leaf .leaf) (.node 581337396167167 43 .leaf .leaf)) (.node 581339961671527 577 (.node 581339893466557 43 .leaf .leaf) .leaf)) (.node 581344048635577 1 (.node 581340028779841 431 (.node 581340028778503 2365471 .leaf .leaf) (.node 581341137600511 4373 .leaf .leaf)) (.node 581347721315047 1493 (.node 581344049158087 61 .leaf .leaf) .leaf))))

def lookupPart72 : Table := (.node 646345893572221 1 (.node 646341687560977 109 (.node 646272078167167 14969 (.node 646267919481727 5719253 (.node 625985750387383 1 .leaf .leaf) (.node 646268379176533 401 .leaf .leaf)) (.node 646340956090237 1 (.node 646272078636097 1 .leaf .leaf) .leaf)) (.node 646345886302471 149 (.node 646341727649791 157 (.node 646341727649767 1973 .leaf .leaf) (.node 646345586431213 489011 .leaf .leaf)) (.node 646345887317887 79 (.node 646345887162631 461 .leaf .leaf) .leaf))) (.node 646350977542471 1 (.node 646346819112991 81101 (.node 646346461237471 157 (.node 646346047052767 73 .leaf .leaf) (.node 646346817996871 1 .leaf .leaf)) (.node 646350620936191 857 (.node 646349129715943 94777 .leaf .leaf) .leaf)) (.node 646360841474143 109 (.node 646355749773571 2437 (.node 646354215781501 2131 .leaf .leaf) (.node 646360840425583 1 .leaf .leaf)) (.node 667282483238911 2833667 (.node 667202458082023 1 .leaf .leaf) .leaf))))

def lookupPart73 : Table := (.node 667376835756031 1 (.node 667367885637631 279329 (.node 667362993697297 1 (.node 667359800576647 98013427 (.node 667295368332841 97 .leaf .leaf) (.node 667359811764223 1 .leaf .leaf)) (.node 667364105650183 461 (.node 667363927074847 1 .leaf .leaf) (.node 667367288963071 233 .leaf .leaf))) (.node 667374289866883 454229 (.node 667367925415423 487 (.node 667367925413887 1 .leaf .leaf) (.node 667369198321663 1279 .leaf .leaf)) (.node 667376835755767 18205349 (.node 667376834707441 53 .leaf .leaf) .leaf))) (.node 689171604701311 1805593 (.node 689167250841631 113 (.node 689167169420941 257 (.node 667379381528641 2017 .leaf .leaf) (.node 689167250220103 4516691 .leaf .leaf)) (.node 689171604701287 6067 (.node 689171567409151 61 .leaf .leaf) .leaf)) (.node 766239931860541 40537229 (.node 766228965828973 113 (.node 720769586211967 1 .leaf .leaf) (.node 766235000593927 35437 .leaf .leaf)) (.node 791151641692231 67 (.node 791055066807007 15896677 .leaf .leaf) .leaf))))

def lookupPart74 : Table := (.node 827430614838367 1 (.node 801371398717951 25703 (.node 801371228866951 76943 (.node 801365085669457 41 (.node 791163714951331 5011 .leaf .leaf) (.node 801370804239541 44491 .leaf .leaf)) (.node 801371384561911 2381 (.node 801371342069191 263 .leaf .leaf) .leaf)) (.node 827329595533303 1 (.node 827326921354321 439 (.node 801371849884861 1439 .leaf .leaf) (.node 827329551695071 83 .leaf .leaf)) (.node 827430614564863 43 (.node 827430556287487 5077217 .leaf .leaf) .leaf))) (.node 854233421723911 163 (.node 827440544644807 151 (.node 827440084050793 79 (.node 827430965608447 139 .leaf .leaf) (.node 827440084051687 53 .leaf .leaf)) (.node 854129145184957 73 (.node 827443181989987 97 .leaf .leaf) .leaf)) (.node 854337707343871 47 (.node 854330992881217 2903363 (.node 854246459945191 3467 .leaf .leaf) (.node 854336034201631 953 .leaf .leaf)) (.node 854347491655807 79 (.node 854347484463103 675391 .leaf .leaf) .leaf))))

def lookupPart75 : Table := (.node 949752549084127 1741 (.node 919959893860351 131 (.node 919952728129663 3823 (.node 919847626562317 401 (.node 882248232806623 1440553 .leaf .leaf) (.node 919952590269157 59 .leaf .leaf)) (.node 919959473422111 269 (.node 919952811402487 2689 .leaf .leaf) (.node 919959871772167 1 .leaf .leaf))) (.node 919960381325311 1 (.node 919959991329541 1 (.node 919959975102463 1 .leaf .leaf) (.node 919959991353343 173 .leaf .leaf)) (.node 949751701664503 15287 (.node 919960509284863 1 .leaf .leaf) .leaf))) (.node 949758176871703 78229 (.node 949755998164471 181 (.node 949754186420593 1 (.node 949752603472927 1 .leaf .leaf) (.node 949755828316543 409 .leaf .leaf)) (.node 949756463673607 47 (.node 949756331569663 1 .leaf .leaf) .leaf)) (.node 949861252907197 1439 (.node 949759552438273 7283 (.node 949759485353983 320219 .leaf .leaf) (.node 949759563201247 179 .leaf .leaf)) (.node 949866689939773 101 (.node 949861311364417 1 .leaf .leaf) .leaf))))

def lookupPart76 : Table := (.node 949872855644473 139 (.node 949868539169503 2341 (.node 949868257079263 1039 (.node 949868189970943 43 (.node 949868030611327 5791549 .leaf .leaf) (.node 949868240302207 1091 .leaf .leaf)) (.node 949868499372031 349 (.node 949868433261343 43591 .leaf .leaf) .leaf)) (.node 949868645575153 199 (.node 949868558058493 151 (.node 949868554633213 1471 .leaf .leaf) (.node 949868558286847 7937 .leaf .leaf)) (.node 949872685775647 1 (.node 949868778022573 439 .leaf .leaf) .leaf))) (.node 949874038345927 71 (.node 949873535030437 281 (.node 949873323181087 41 (.node 949873189090687 421 .leaf .leaf) (.node 949873323307903 931943 .leaf .leaf)) (.node 949873625201791 47 (.node 949873591647391 883 .leaf .leaf) .leaf)) (.node 949876032800767 7723 (.node 949875504054271 79 (.node 949874172555457 59747 .leaf .leaf) (.node 949875573260287 1 .leaf .leaf)) (.node 949882993671811 1 (.node 949876039098367 67 .leaf .leaf) .leaf))))

def lookupPart77 : Table := (.node 980637167363527 61 (.node 980518395660007 47 (.node 949886911385857 1723 (.node 949886777174527 843361 (.node 949886443723543 83 .leaf .leaf) (.node 949886910937087 16183 .leaf .leaf)) (.node 949890008752291 467 (.node 949889981226751 5861 .leaf .leaf) (.node 949890534883327 1151 .leaf .leaf))) (.node 980636232153271 5978633 (.node 980521201301503 61 (.node 980519798483431 71263 .leaf .leaf) (.node 980524006948351 1 .leaf .leaf)) (.node 980637153425143 749237 (.node 980636232715231 2531 .leaf .leaf) .leaf))) (.node 980643714425887 101 (.node 980642779315201 1493 (.node 980642720880607 59 (.node 980639038019551 1 .leaf .leaf) (.node 980642775137287 1054049 .leaf .leaf)) (.node 980643706045447 98573 (.node 980643246768127 1 .leaf .leaf) .leaf)) (.node 980652130981087 5869 (.node 980650260307231 47 (.node 980644645568383 269 .leaf .leaf) (.node 980652122600671 9151 .leaf .leaf)) (.node 980654469339463 1009 (.node 980652130987777 73 .leaf .leaf) .leaf))))

def lookupPart78 : Table := (.node 980762501316607 139 (.node 980754960234877 1 (.node 980659613210623 7283 (.node 980658677868607 1 (.node 980655872350207 1 .leaf .leaf) (.node 980659609018303 113 .leaf .leaf)) (.node 980754083369887 38501 (.node 980749172925943 355549 .leaf .leaf) .leaf)) (.node 980756874722881 59 (.node 980756655498271 5443 (.node 980756626276351 6869 .leaf .leaf) (.node 980756872896511 1 .leaf .leaf)) (.node 980761565530111 113 (.node 980759695332583 67 .leaf .leaf) .leaf))) (.node 980775587540863 103 (.node 980768104821181 1 (.node 980764371519487 397 (.node 980764363587583 12041 .leaf .leaf) (.node 980767870986061 1 .leaf .leaf)) (.node 980773725252703 73 (.node 980768113209727 1 .leaf .leaf) .leaf)) (.node 980776531220671 1 (.node 980775595802623 9196871 (.node 980775587545087 1 .leaf .leaf) (.node 980775595905151 73 .leaf .leaf)) (.node 980786811630943 1847 (.node 980779337252863 179 .leaf .leaf) .leaf))))

def lookupPart79 : Table := (.node 1012816845137137 71 (.node 1012681509153277 101 (.node 980907094834231 1 (.node 980900964264097 859 (.node 980899934838913 3217 .leaf .leaf) (.node 980900964574417 21647 .leaf .leaf)) (.node 980907277369471 317 (.node 980907208029361 5779069 .leaf .leaf) (.node 980907523326007 197 .leaf .leaf))) (.node 1012798744168711 1 (.node 1012681628910967 43 (.node 1012681512790081 41 .leaf .leaf) (.node 1012797360699457 63493 .leaf .leaf)) (.node 1012816736882233 1 (.node 1012805254500733 1 .leaf .leaf) .leaf))) (.node 1056081526464577 191 (.node 1055968662337261 864211 (.node 1012820600427253 49003 (.node 1012820541968251 617 .leaf .leaf) (.node 1055960863849981 577 .leaf .leaf)) (.node 1056081522656287 79 (.node 1056081461723647 239 .leaf .leaf) .leaf)) (.node 1056089326096351 433 (.node 1056089261101087 389 (.node 1056081788728807 271 .leaf .leaf) (.node 1056089322034177 55967 .leaf .leaf)) (.node 1056089843769937 1 (.node 1056089780551807 1 .leaf .leaf) .leaf))))

def lookupPart80 : Table := (.node 1090297393459717 58231 (.node 1056105960707101 743 (.node 1056098163171871 137 (.node 1056097060536607 457 (.node 1056089846054911 1 .leaf .leaf) (.node 1056097645494271 5919673 .leaf .leaf)) (.node 1056105960453217 47 (.node 1056098163425791 1 .leaf .leaf) .leaf)) (.node 1090174452166663 47 (.node 1090172892469201 349 (.node 1056110251033471 3084437 .leaf .leaf) (.node 1090173412433887 137 .leaf .leaf)) (.node 1090292713832983 101 (.node 1090292650926463 1 .leaf .leaf) .leaf))) (.node 1090304427020191 167 (.node 1090298188111357 1 (.node 1090297917605887 101 (.node 1090297850511391 109 .leaf .leaf) (.node 1090297917611767 127 .leaf .leaf)) (.node 1090302849910783 3011 (.node 1090300702961023 233 .leaf .leaf) .leaf)) (.node 1090305986461567 41 (.node 1090305466818493 1 (.node 1090305401831101 67 .leaf .leaf) (.node 1090305969684991 181397 .leaf .leaf)) (.node 1090306504392961 1 (.node 1090305986527231 137 .leaf .leaf) .leaf))))

def lookupPart81 : Table := (.node 1090437000201727 157 (.node 1090423487596543 6521 (.node 1090320023423503 53 (.node 1090313784371857 1187 (.node 1090307546415103 47 .leaf .leaf) (.node 1090315864238221 53 .leaf .leaf)) (.node 1090324183061023 227 (.node 1090323143246851 47 .leaf .leaf) (.node 1090423454083591 571 .leaf .leaf))) (.node 1090429982883847 1619 (.node 1090424017057783 1 (.node 1090423731327103 1 .leaf .leaf) (.node 1090429217692921 83 .leaf .leaf)) (.node 1090432077463423 1321357 (.node 1090431540596863 47 .leaf .leaf) .leaf))) (.node 1090444541722573 140629 (.node 1090437973017727 211 (.node 1090437536563327 1 (.node 1090437534973957 1 .leaf .leaf) (.node 1090437537062911 47 .leaf .leaf)) (.node 1090444478283001 16921 (.node 1090440656339071 101 .leaf .leaf) .leaf)) (.node 1090453135918087 43 (.node 1090448638475263 163 (.node 1090444816452631 2957 .leaf .leaf) (.node 1090453133852647 1 .leaf .leaf)) (.node 1125610016259961 4243 (.node 1090456691661823 1 .leaf .leaf) .leaf))))

def lookupPart82 : Table := (.node 1125758172921853 79 (.node 1125752503316767 5254757 (.node 1125749584068607 1367 (.node 1125747168200191 89 (.node 1125623972102143 1 .leaf .leaf) (.node 1125747436601341 83 .leaf .leaf)) (.node 1125752251627543 317 (.node 1125751731798013 197 .leaf .leaf) .leaf)) (.node 1125753878478847 47 (.node 1125752805269503 59 (.node 1125752786397457 4824383 .leaf .leaf) (.node 1125753610600447 229 .leaf .leaf)) (.node 1125758172397633 137 (.node 1125756025438207 2617067 .leaf .leaf) .leaf))) (.node 1125771056644111 1 (.node 1125762467889151 1 (.node 1125759246927871 733 (.node 1125758642957407 43 .leaf .leaf) (.node 1125761394137983 1 .leaf .leaf)) (.node 1125768908693503 73 (.node 1125766761709573 179 .leaf .leaf) .leaf)) (.node 1125775350628351 151 (.node 1125773740587007 89 (.node 1125773202063493 89 .leaf .leaf) (.node 1125774277463551 211 .leaf .leaf)) (.node 1125888076832821 947 (.node 1125882710261887 409 .leaf .leaf) .leaf))))

def lookupPart83 : Table := (.node 1125927137066503 61 (.node 1125903899718271 9419 (.node 1125894538139647 228469 (.node 1125891048464383 1 (.node 1125888901005823 1 .leaf .leaf) (.node 1125891316908031 367 .leaf .leaf)) (.node 1125896685092863 1381 (.node 1125895544770687 1 .leaf .leaf) (.node 1125896685617023 2339 .leaf .leaf))) (.node 1125913865437183 683 (.node 1125909569957881 45179 (.node 1125908228206591 109 .leaf .leaf) (.node 1125909570482167 88667 .leaf .leaf)) (.node 1125927007091713 83 (.node 1125914872085503 694549 .leaf .leaf) .leaf))) (.node 1126056725437213 4567 (.node 1126055526270967 445967 (.node 1125951447236611 157 (.node 1125934266580987 53 .leaf .leaf) (.node 1126048477624327 179 .leaf .leaf)) (.node 1126056692806783 67 (.node 1126055530577407 842293 .leaf .leaf) .leaf)) (.node 1126063880114143 439 (.node 1126063846727647 1 (.node 1126063840335871 53 .leaf .leaf) (.node 1126063879958791 1 .leaf .leaf)) (.node 1126063911722941 47 (.node 1126063907660737 1607 .leaf .leaf) .leaf))))

def lookupPart84 : Table := (.node 1162672993217503 1 (.node 1162535776730623 1 (.node 1162528429235071 139 (.node 1162398434532613 152533 (.node 1126064596115713 80075027 .leaf .leaf) (.node 1162526210560453 71 .leaf .leaf)) (.node 1162533554896663 173 (.node 1162531201267783 1 .leaf .leaf) .leaf)) (.node 1162665644854711 269 (.node 1162538481680287 125803 (.node 1162535908834567 787 .leaf .leaf) (.node 1162539103190911 439 .leaf .leaf)) (.node 1162671466123423 1 (.node 1162665922057537 9767419 .leaf .leaf) .leaf))) (.node 1162679919148807 8121877 (.node 1162678814523007 83 (.node 1162674782618143 3554851 (.node 1162673404639231 103 .leaf .leaf) (.node 1162674792562687 641 .leaf .leaf)) (.node 1162679856234367 73 (.node 1162679854041847 67 .leaf .leaf) .leaf)) (.node 1162688098319743 1823 (.node 1162682273374207 53 (.node 1162682073874423 4027 .leaf .leaf) (.node 1162688097271153 109 .leaf .leaf)) (.node 1162695580888327 2234929 (.node 1162692532523503 773 .leaf .leaf) .leaf))))

def lookupPart85 : Table := (.node 949883052130807 1 (.node 667286777675263 101 (.node 563032298061823 281 (.node 562944575283217 251677 lookupPart69 lookupPart70) (.node 600333079659601 97 lookupPart71 lookupPart72)) (.node 854347491763231 139 (.node 791156733315127 1 lookupPart73 lookupPart74) (.node 949867929948823 27431 lookupPart75 lookupPart76))) (.node 1090306506481921 3529783 (.node 980794302729343 1 (.node 980655863700511 1 lookupPart77 lookupPart78) (.node 1056089844023821 60037 lookupPart79 lookupPart80)) (.node 1125888800343121 251 (.node 1125620751269887 1223 lookupPart81 lookupPart82) (.node 1126063939781503 583861 lookupPart83 lookupPart84))))

def lookupPart86 : Table := (.node 1292701321428991 127 (.node 1292683774767031 1933 (.node 1292534606154733 1 (.node 1251971500743031 9623 (.node 1200658363006033 113 .leaf .leaf) (.node 1292533975347127 19240469 .leaf .leaf)) (.node 1292544155252863 1321 (.node 1292536760449951 47 .leaf .leaf) (.node 1292683454988817 61 .leaf .leaf))) (.node 1292693635993741 2399 (.node 1292691769624897 167 (.node 1292691694457887 28181 .leaf .leaf) (.node 1292691787144441 53 .leaf .leaf)) (.node 1292699492248543 43 (.node 1292693638479871 15809 .leaf .leaf) .leaf))) (.node 1292716751060191 5021 (.node 1292701957881727 257 (.node 1292701955784703 10039 (.node 1292701955084941 1641797 .leaf .leaf) (.node 1292701955850751 1 .leaf .leaf)) (.node 1292716749584551 59 (.node 1292701957881847 11743 .leaf .leaf) .leaf)) (.node 1334561784233983 43 (.node 1334411279915767 1 (.node 1292721682948351 181 .leaf .leaf) (.node 1334556693886903 373 .leaf .leaf)) (.node 1334571646459111 101 (.node 1334565281658823 15925463 .leaf .leaf) .leaf))))

def lookupPart87 : Table := (.node 1334735850827647 157 (.node 1334719603639423 311 (.node 1334590737714271 1 (.node 1334575464710143 131 (.node 1334574191649031 43 .leaf .leaf) (.node 1334590737015043 2657 .leaf .leaf)) (.node 1334719264282951 1 (.node 1334595828560263 821 .leaf .leaf) .leaf)) (.node 1334728191022207 5126479 (.node 1334727181357567 14977733 (.node 1334727181357183 359 .leaf .leaf) (.node 1334727854149693 1 .leaf .leaf)) (.node 1334728213397503 1303 (.node 1334728193508343 1319 .leaf .leaf) .leaf))) (.node 1334753671511551 1 (.node 1334745081479167 1 (.node 1334738396021791 1 (.node 1334735850831871 43 .leaf .leaf) (.node 1334745081474943 1 .leaf .leaf)) (.node 1334753671473217 3739 (.node 1334753669414887 243157 .leaf .leaf) .leaf)) (.node 1334933479351873 1723 (.node 1334770539740653 48079 (.node 1334753671512061 599 .leaf .leaf) (.node 1334774038236787 359 .leaf .leaf)) (.node 1378334264258047 1 (.node 1378325631178567 89 .leaf .leaf) .leaf))))

def lookupPart88 : Table := (.node 1602742796928127 8737 (.node 1602730001996953 1 (.node 1532457931619101 846563 (.node 1441539172281661 1759 (.node 1378343371001983 1 .leaf .leaf) (.node 1441539273869311 1 .leaf .leaf)) (.node 1582293102379537 1 (.node 1532479863721087 127 .leaf .leaf) (.node 1582303285870591 167 .leaf .leaf))) (.node 1602742401116887 89 (.node 1602741863255527 71 (.node 1602741750021553 467 .leaf .leaf) (.node 1602742008336577 307 .leaf .leaf)) (.node 1602742793897341 107 (.node 1602742769127391 67 .leaf .leaf) .leaf))) (.node 1654858774818253 43 (.node 1654849128888583 431 (.node 1654659219702343 183708691 (.node 1654649751100183 8273 .leaf .leaf) (.node 1654659921703807 1 .leaf .leaf)) (.node 1654858073322247 257 (.node 1654849305622327 14503 .leaf .leaf) .leaf)) (.node 1654861229676727 1069 (.node 1654861112574463 1 (.node 1654861054345087 97 .leaf .leaf) (.node 1654861215565303 1 .leaf .leaf)) (.node 1654880051185813 149 (.node 1654861931188351 199 .leaf .leaf) .leaf))))

def lookupPart89 : Table := (.node 1764496465727041 193 (.node 1708466843451391 53 (.node 1654886480897983 12923 (.node 1654880855454493 61 (.node 1654880168101591 727 .leaf .leaf) (.node 1654886305520971 1459 .leaf .leaf)) (.node 1708466836145911 163 (.node 1708464406477063 67 .leaf .leaf) .leaf)) (.node 1708694983311871 1 (.node 1708672170233983 1395859 (.node 1708486387997383 293 .leaf .leaf) (.node 1708694983311607 19872283 .leaf .leaf)) (.node 1764496465613311 269791 (.node 1764496363881157 283 .leaf .leaf) .leaf))) (.node 1839905622808543 1726313 (.node 1839696162948151 1 (.node 1839695253116701 1 (.node 1781959246557121 7013 .leaf .leaf) (.node 1839695383099423 2143 .leaf .leaf)) (.node 1839905358513217 1 (.node 1839905245533127 59 .leaf .leaf) .leaf)) (.node 1839919982659081 73 (.node 1839919852716031 71 (.node 1839919743544327 4673491 .leaf .leaf) (.node 1839919950209023 1077793 .leaf .leaf)) (.node 1899494344687231 1 (.node 1839920003525503 59 .leaf .leaf) .leaf))))

def lookupPart90 : Table := (.node 1899736514158591 1818199 (.node 1899519243304447 382001 (.node 1899516185991967 43 (.node 1899505215070207 1307 (.node 1899505098166471 1 .leaf .leaf) (.node 1899509039650303 1841659 .leaf .leaf)) (.node 1899517158964351 151 (.node 1899516525688633 4554881 .leaf .leaf) (.node 1899517192500607 48017 .leaf .leaf))) (.node 1899722169796657 67 (.node 1899520174866877 44851 (.node 1899520170395647 1 .leaf .leaf) (.node 1899520178405887 181 .leaf .leaf)) (.node 1899736027668487 149 (.node 1899733493112703 229 .leaf .leaf) .leaf))) (.node 1899747183294847 338347 (.node 1899737559583711 41 (.node 1899737116116991 257 (.node 1899737100324991 53 .leaf .leaf) (.node 1899737116571647 151 .leaf .leaf)) (.node 1899745438659967 131 (.node 1899737586065023 103 .leaf .leaf) .leaf)) (.node 1899751130271751 8581 (.node 1899748076691847 1061 (.node 1899747523032823 1201 .leaf .leaf) (.node 1899748345126783 47 .leaf .leaf)) (.node 1899752077656031 6047 (.node 1899751146520573 73 .leaf .leaf) .leaf))))

def lookupPart91 : Table := (.node 1961048013896701 1 (.node 1899779794678783 83 (.node 1899765987343621 1 (.node 1899752081850367 157 (.node 1899752078194951 53 .leaf .leaf) (.node 1899758857337863 43 .leaf .leaf)) (.node 1899773822787583 1466783 (.node 1899766104261631 1 .leaf .leaf) .leaf)) (.node 1961040532178911 1 (.node 1899781065572287 43 (.node 1899780134422591 1347679 .leaf .leaf) (.node 1961035856109751 3391 .leaf .leaf)) (.node 1961047078681087 11483 (.node 1961042402601223 29296387 .leaf .leaf) .leaf))) (.node 1961277959137597 311 (.node 1961271997823101 149 (.node 1961266385888503 101 (.node 1961263112203903 202877 .leaf .leaf) (.node 1961271530107807 6367 .leaf .leaf)) (.node 1961276205615007 103 (.node 1961273810016991 1621 .leaf .leaf) .leaf)) (.node 1961283688231807 1 (.node 1961282752679143 47 (.node 1961281817577703 1 .leaf .leaf) (.node 1961283679843351 1 .leaf .leaf)) (.node 1961286476761111 12334403 (.node 1961285441744833 1 .leaf .leaf) .leaf))))

def lookupPart92 : Table := (.node 1961528743038967 151 (.node 1961508166477633 3533 (.node 1961311744438303 79 (.node 1961311727925247 941 (.node 1961304244677121 823129 .leaf .leaf) (.node 1961311736311687 59 .leaf .leaf)) (.node 1961498287394221 191 (.node 1961316420393151 67 .leaf .leaf) (.node 1961507699076217 251 .leaf .leaf))) (.node 1961523131973631 163 (.node 1961513778647167 53 (.node 1961509920469753 1 .leaf .leaf) (.node 1961513778673927 149 .leaf .leaf)) (.node 1961525002600447 1 (.node 1961524985856031 1 .leaf .leaf) .leaf))) (.node 1961551175081983 1187 (.node 1961543182869667 557 (.node 1961535758749207 34757 (.node 1961528743952383 73 .leaf .leaf) (.node 1961536226390911 5387 .leaf .leaf)) (.node 1961551174565887 10928639 (.node 1961543709000703 10657 .leaf .leaf) .leaf)) (.node 1961553062441341 179 (.node 1961551175090173 1 (.node 1961551175090167 67 .leaf .leaf) (.node 1961553062440897 113 .leaf .leaf)) (.node 1961558672678911 1 (.node 1961554933129471 193 .leaf .leaf) .leaf))))

def lookupPart93 : Table := (.node 2025641200854511 41 (.node 1961815159886047 61 (.node 1961588605458241 109 (.node 1961573622737593 127 (.node 1961558674505281 28386643 .leaf .leaf) (.node 1961581105985791 563 .leaf .leaf)) (.node 1961814189668461 313 (.node 1961799982910983 127 .leaf .leaf) .leaf)) (.node 2025594838314247 193 (.node 1961815436964127 1410223 (.node 1961815323857023 119131 .leaf .leaf) (.node 1961815660020157 32987 .leaf .leaf)) (.node 2025610175578111 1134667 (.node 2025597488336977 21381071 .leaf .leaf) .leaf))) (.node 2112179561103613 47 (.node 2111937454649311 101 (.node 2111921857674751 1 (.node 2111909771685607 54547769 .leaf .leaf) (.node 2111935472799583 631 .leaf .leaf)) (.node 2112178652192767 1 (.node 2111938494320671 41 .leaf .leaf) .leaf)) (.node 2112179692109821 37813 (.node 2112179691602047 151 (.node 2112179688047647 6221 .leaf .leaf) (.node 2112179692109791 1579 .leaf .leaf)) (.node 2112195290988031 383 (.node 2112180214103551 1 .leaf .leaf) .leaf))))

def lookupPart94 : Table := (.node 2180596376222713 107 (.node 2180595336305401 1 (.node 2180329649209021 9677 (.node 2112211921414207 43 (.node 2112196326851581 9817 .leaf .leaf) (.node 2112228559964287 1733 .leaf .leaf)) (.node 2180591676317497 80819 (.node 2180590136718823 1 .leaf .leaf) (.node 2180594795307007 41 .leaf .leaf))) (.node 2180595835215871 167 (.node 2180595826836487 3191 (.node 2180595701022847 1 .leaf .leaf) (.node 2180595834970177 3299 .leaf .leaf)) (.node 2180596374125821 137 (.node 2180595835224031 1 .leaf .leaf) .leaf))) (.node 2180610765244063 1 (.node 2180602609533463 167 (.node 2180598455033857 47 (.node 2180597906670583 1 .leaf .leaf) (.node 2180600534662201 87523 .leaf .leaf)) (.node 2180608854024001 61 (.node 2180602613719297 39719 .leaf .leaf) .leaf)) (.node 2180611973046271 1 (.node 2180610933636991 151 (.node 2180610899445247 127 .leaf .leaf) (.node 2180611805168767 2251 .leaf .leaf)) (.node 2180613012979711 10459 (.node 2180613008785921 83 .leaf .leaf) .leaf))))

def lookupPart95 : Table := (.node 2180863016198431 3779 (.node 2180857760104831 197 (.node 2180640047989471 90559093 (.node 2180627567695273 47 (.node 2180622870020887 2906459 .leaf .leaf) (.node 2180631728492311 89783 .leaf .leaf)) (.node 2180847458592031 137 (.node 2180847360934903 59 .leaf .leaf) .leaf)) (.node 2180859709949191 43 (.node 2180857894313983 3920069 (.node 2180857885933591 53 .leaf .leaf) (.node 2180858433288697 1 .leaf .leaf)) (.node 2180859839938783 1235659 (.node 2180859838890241 1 .leaf .leaf) .leaf))) (.node 2180875069947913 1 (.node 2180864154927103 47 (.node 2180864087900671 251 (.node 2180863999606783 1 .leaf .leaf) (.node 2180864125435903 8147 .leaf .leaf)) (.node 2180864674857991 239 (.node 2180864642392063 27617 .leaf .leaf) .leaf)) (.node 2180889083445151 2953 (.node 2180876080252927 2711 (.node 2180875073126653 5431 .leaf .leaf) (.node 2180881309497343 64763 .leaf .leaf)) (.node 2180889632873527 59 (.node 2180889091309561 97 .leaf .leaf) .leaf))))

def lookupPart96 : Table := (.node 2251503462547453 13241387 (.node 2181200010548893 61 (.node 2180908351647001 1 (.node 2180906267181001 491 (.node 2180905063926271 557 .leaf .leaf) (.node 2180906267705293 43 .leaf .leaf)) (.node 2180939548839823 16339 (.node 2180914590777343 4318231 .leaf .leaf) (.node 2181198931842253 43 .leaf .leaf))) (.node 2251239355326463 773 (.node 2251224326930167 3329 (.node 2181200315221981 41 .leaf .leaf) (.node 2251230768545533 2940559 .leaf .leaf)) (.node 2251498562136583 1 (.node 2251262971462033 1 .leaf .leaf) .leaf))) (.node 2251507758006271 1 (.node 2251507221184513 41 (.node 2251505073734143 39451 (.node 2251503932900191 7128581 .leaf .leaf) (.node 2251507154100223 1 .leaf .leaf)) (.node 2251507756457983 1 (.node 2251507724455903 1 .leaf .leaf) .leaf)) (.node 2251516346636287 47 (.node 2251512050876383 1 (.node 2251512049827973 67 .leaf .leaf) (.node 2251516345843711 175811 .leaf .leaf)) (.node 2251517420115967 6091 (.node 2251517285914783 565937 .leaf .leaf) .leaf))))

def lookupPart97 : Table := (.node 2251791089541373 41 (.node 2251556070047743 2556143 (.node 2251542113026081 1 (.node 2251524935778301 12799 (.node 2251518493065343 179 .leaf .leaf) (.node 2251542112239631 1 .leaf .leaf)) (.node 2251550700732481 575177 (.node 2251548554927071 353 .leaf .leaf) .leaf)) (.node 2251765420523767 2099 (.node 2251585058373583 11413007 (.node 2251585057193917 6661 .leaf .leaf) (.node 2251764313236103 1 .leaf .leaf)) (.node 2251788942061951 2487557 (.node 2251782600261631 47 .leaf .leaf) .leaf))) (.node 2251816993292287 43 (.node 2251807799436511 41 (.node 2251795517669377 269 (.node 2251795384500223 43 .leaf .leaf) (.node 2251807797339367 12163 .leaf .leaf)) (.node 2251808403421183 12979 (.node 2251808403390463 6421 .leaf .leaf) .leaf)) (.node 2251834173423103 127 (.node 2251825583489023 3389 (.node 2251821154253311 269 .leaf .leaf) (.node 2251829878390783 167 .leaf .leaf)) (.node 2251859941523431 83 (.node 2251853955945421 41 .leaf .leaf) .leaf))))

def lookupPart98 : Table := (.node 2252128924141567 419 (.node 2252127684843367 1 (.node 2252113186723327 1 (.node 2252111312521183 4813 (.node 2252111061154687 4864529 .leaf .leaf) (.node 2252111442461053 1361 .leaf .leaf)) (.node 2252113589476063 121351 (.node 2252113425390463 521 .leaf .leaf) (.node 2252114380064767 191 .leaf .leaf))) (.node 2252127944824543 563 (.node 2252127823445887 11969 (.node 2252127760228351 43 .leaf .leaf) (.node 2252127919302721 263 .leaf .leaf)) (.node 2252128874012671 73 (.node 2252128873982017 1 .leaf .leaf) .leaf))) (.node 2325080688771517 43 (.node 2325077097561727 70619 (.node 2325062402535583 727 (.node 2325052423217791 1097 .leaf .leaf) (.node 2325065728974847 251 .leaf .leaf)) (.node 2325078197994247 67931 (.node 2325078072180607 71 .leaf .leaf) .leaf)) (.node 2325345149873023 30637 (.node 2325080692408321 337 (.node 2325080690593663 227 .leaf .leaf) (.node 2325331844115967 263 .leaf .leaf)) (.node 2325346532456503 1 (.node 2325345917133751 139 .leaf .leaf) .leaf))))

def lookupPart99 : Table := (.node 2325399764209663 419473 (.node 2325359846686207 53 (.node 2325357620657431 373 (.node 2325349583028223 167 (.node 2325349565236351 84047 .leaf .leaf) (.node 2325357494828671 73 .leaf .leaf)) (.node 2325359846686111 5857 (.node 2325357897480703 1 .leaf .leaf) .leaf)) (.node 2325376196328721 1 (.node 2325376176750463 9463 (.node 2325360115119367 83 .leaf .leaf) (.node 2325376194542311 283 .leaf .leaf)) (.node 2325390759429631 1 (.node 2325376196632351 1 .leaf .leaf) .leaf))) (.node 2585078452166527 1123 (.node 2585053157010937 49991 (.node 2401332310131133 2211347 (.node 2325400028454847 83 .leaf .leaf) (.node 2503977604389361 1 .leaf .leaf)) (.node 2585071677926911 1 (.node 2585056884222247 47 .leaf .leaf) .leaf)) (.node 2585087041949431 257 (.node 2585084616094423 1823 (.node 2585084612056021 127 .leaf .leaf) (.node 2585085849066463 59 .leaf .leaf)) (.node 2585363824360951 347 (.node 2585088312668671 521 .leaf .leaf) .leaf))))

def lookupPart100 : Table := (.node 2585403910169887 12281 (.node 2585383548650527 32259683 (.node 2585383390158847 1 (.node 2585366910599167 1 (.node 2585366910533503 1 .leaf .leaf) (.node 2585367552020191 227 .leaf .leaf)) (.node 2585383545209887 233 (.node 2585383539327487 7114777 .leaf .leaf) .leaf)) (.node 2585398980302791 150533 (.node 2585386004062207 1 (.node 2585383574288887 1 .leaf .leaf) (.node 2585387276959231 1 .leaf .leaf)) (.node 2585402638795777 59 (.node 2585402483744767 347 .leaf .leaf) .leaf))) (.node 2669118476877823 4547 (.node 2585443365275167 859 (.node 2585416864361137 3043507 (.node 2585416863126007 251611 .leaf .leaf) (.node 2585426726838847 101 .leaf .leaf)) (.node 2669113386530743 1 (.node 2668814921232583 139 .leaf .leaf) .leaf)) (.node 2669145838418911 53366609 (.node 2669135650357783 557 (.node 2669130565414783 709 .leaf .leaf) (.node 2669135654551423 1 .leaf .leaf)) (.node 2669181475428541 61 (.node 2669164297459927 38377 .leaf .leaf) .leaf))))

def lookupPart101 : Table := (.node 2756349919176001 227 (.node 2669490162434041 1093 (.node 2669456387016703 4339 (.node 2669451335210941 383 (.node 2669438531052031 9636413 .leaf .leaf) (.node 2669455710785503 131 .leaf .leaf)) (.node 2669486976260557 53 (.node 2669469155852287 373349 .leaf .leaf) .leaf)) (.node 2669512434569347 4801 (.node 2669507338829767 311 (.node 2669500346138623 1187 .leaf .leaf) (.node 2669507343024127 1 .leaf .leaf)) (.node 2669517526114567 389 (.node 2669517523783807 6389849 .leaf .leaf) .leaf))) (.node 2883078344961601 53 (.node 2756668687628287 181199 (.node 2756668528516093 353 (.node 2756350237324741 677 .leaf .leaf) (.node 2756668677683743 577 .leaf .leaf)) (.node 2756686428749821 1 (.node 2756686418805247 28814129 .leaf .leaf) .leaf)) (.node 3164586204759073 1847 (.node 3164202159203977 277 (.node 2883078547738177 202567 .leaf .leaf) (.node 3164582427709111 439 .leaf .leaf)) (.node 3205460287076797 59 (.node 3164606571119647 20543 .leaf .leaf) .leaf))))

def lookupPart102 : Table := (.node 2112195290988511 659 (.node 1899497851246717 73 (.node 1378343214374911 1 (.node 1334573555351551 285517 lookupPart86 lookupPart87) (.node 1654880167579081 1 lookupPart88 lookupPart89)) (.node 1961289282750463 1 (.node 1899752077740031 389 lookupPart90 lookupPart91) (.node 1961558674391551 73 lookupPart92 lookupPart93))) (.node 2252110922552311 521 (.node 2180900032276753 487 (.node 2180613885018103 1424767 lookupPart94 lookupPart95) (.node 2251518359654527 43 lookupPart96 lookupPart97)) (.node 2585366750243911 491 (.node 2325346774627831 1168619 lookupPart98 lookupPart99) (.node 2669438528565901 1657 lookupPart100 lookupPart101))))

def lookupPart103 : Table := (.node 3309698054088967 1 (.node 3309315284186887 977 (.node 3205485593729311 113 (.node 3205485255169663 226843 (.node 3205483726511071 1548941 .leaf .leaf) (.node 3205485538247647 128099 .leaf .leaf)) (.node 3309294241878343 1 (.node 3205486953680383 2287 .leaf .leaf) (.node 3309305464290457 71 .leaf .leaf))) (.node 3309318681694021 101 (.node 3309318426429943 1 (.node 3309316687008973 1 .leaf .leaf) (.node 3309318439535743 461 .leaf .leaf)) (.node 3309697207212103 5538431 (.node 3309319843405831 3559 .leaf .leaf) .leaf))) (.node 3309722225475583 1051 (.node 3309715912812493 79 (.node 3309699075722881 307 (.node 3309698257775383 421 .leaf .leaf) (.node 3309714860900977 18457781 .leaf .leaf)) (.node 3309722197298161 103 (.node 3309716145595921 569 .leaf .leaf) .leaf)) (.node 3309760335158161 647 (.node 3309724322791423 1151 (.node 3309722225606143 1 .leaf .leaf) (.node 3309760074063133 83 .leaf .leaf)) (.node 3416516580739831 1 (.node 3309762178579231 113 .leaf .leaf) .leaf))))

def lookupPart104 : Table := (.node 3679390506233401 383 (.node 3417350829375487 491 (.node 3417323866498561 1063 (.node 3416972775994321 1 (.node 3416933686902271 653 .leaf .leaf) (.node 3416985839780767 251 .leaf .leaf)) (.node 3417344136806527 113368207 (.node 3417341081028607 67 .leaf .leaf) .leaf)) (.node 3417389967052927 1 (.node 3417389966623231 107 (.node 3417389937837697 761591 .leaf .leaf) (.node 3417389966623741 41 .leaf .leaf)) (.node 3563946505108861 293 (.node 3528992727763207 104347 .leaf .leaf) .leaf))) (.node 3679837537229911 109 (.node 3679810751045503 144883 (.node 3679810587544543 157 (.node 3679390701211453 67 .leaf .leaf) (.node 3679810717534207 79 .leaf .leaf)) (.node 3679812523234801 1 (.node 3679811245609951 143461 .leaf .leaf) .leaf)) (.node 3679839704924287 2039 (.node 3679837927201663 13759 (.node 3679837893688447 53 .leaf .leaf) (.node 3679839487088671 409 .leaf .leaf)) (.node 3679884155944753 161573 (.node 3679840233519103 1 .leaf .leaf) .leaf))))

def lookupPart105 : Table := (.node 3799034183727487 43 (.node 3799016200492543 1 (.node 3799010413891711 67 (.node 3799006806679423 47 (.node 3799004994947143 19473989 .leaf .leaf) (.node 3799010196332941 1087 .leaf .leaf)) (.node 3799010430138367 1523369 (.node 3799010415527671 1511 .leaf .leaf) (.node 3799011370893121 1 .leaf .leaf))) (.node 3799023715868671 47 (.node 3799023648768223 7459 (.node 3799016511879817 239 .leaf .leaf) (.node 3799023648768247 211879 .leaf .leaf)) (.node 3799032506185087 1 (.node 3799025854694431 1 .leaf .leaf) .leaf))) (.node 3799083833606713 5839 (.node 3799039820232703 263 (.node 3799037941399543 79 (.node 3799034863121143 337 .leaf .leaf) (.node 3799038470360071 41 .leaf .leaf)) (.node 3799040340791287 173 (.node 3799040340783361 241 .leaf .leaf) .leaf)) (.node 3799472971700191 325477 (.node 3799444339594207 1 (.node 3799098325787641 39983 .leaf .leaf) (.node 3799472399267197 233 .leaf .leaf)) (.node 3799473966817537 12911 (.node 3799473071308471 2777 .leaf .leaf) .leaf))))

def lookupPart106 : Table := (.node 3799502016217087 773 (.node 3799494366589567 59 (.node 3799493292724351 1 (.node 3799475172130303 89 (.node 3799474233141247 31336399 .leaf .leaf) (.node 3799475175784447 1 .leaf .leaf)) (.node 3799494140121751 313 (.node 3799493293203583 641 .leaf .leaf) .leaf)) (.node 3799496690251783 1 (.node 3799494542774143 33487 (.node 3799494500807167 73471 .leaf .leaf) (.node 3799496690221831 3011 .leaf .leaf)) (.node 3799501747257343 59 (.node 3799496916721663 5783 .leaf .leaf) .leaf))) (.node 3799531974687247 25357 (.node 3799504155312127 1 (.node 3799502293041151 97 (.node 3799502026711057 3671 .leaf .leaf) (.node 3799504131203071 71 .leaf .leaf)) (.node 3799517681166343 479 (.node 3799504161931453 193 .leaf .leaf) .leaf)) (.node 3799559924907007 71 (.node 3799547108698111 1 (.node 3799532208523231 353 .leaf .leaf) (.node 3799547645543431 113 .leaf .leaf)) (.node 3799562139533311 1907471 (.node 3799559988478333 1 .leaf .leaf) .leaf))))

def lookupPart107 : Table := (.node 3922571100549151 1514963 (.node 3922548655374463 103 (.node 3922099751880703 34763 (.node 3922084805200663 157 (.node 3922081064357821 101 .leaf .leaf) (.node 3922094140587031 4027 .leaf .leaf)) (.node 3922547616380797 1279 (.node 3922532654875501 773 .leaf .leaf) (.node 3922548435651577 181 .leaf .leaf))) (.node 3922567376014303 3067 (.node 3922563600224383 16041269 (.node 3922552410705793 125029 .leaf .leaf) (.node 3922563635153623 6983 .leaf .leaf)) (.node 3922567376463871 577 (.node 3922567376463583 47 .leaf .leaf) .leaf))) (.node 3922623455850367 1421603 (.node 3922608523951111 15992633 (.node 3922578599051263 608497 (.node 3922574824181791 302483 .leaf .leaf) (.node 3922608490402687 419 .leaf .leaf)) (.node 3922619748037063 336767 (.node 3922608523952863 1321 .leaf .leaf) .leaf)) (.node 3923019139442167 11113 (.node 3922623487345663 1129 (.node 3922623455850487 2089 .leaf .leaf) (.node 3922623489400831 113 .leaf .leaf)) (.node 3923027557351423 47 (.node 3923026501451263 6794113 .leaf .leaf) .leaf))))

def lookupPart108 : Table := (.node 3923628430073983 2776303 (.node 3923147279554297 1 (.node 3923072419284727 839 (.node 3923071400580853 1 (.node 3923049971712061 71 .leaf .leaf) (.node 3923071483944247 97 .leaf .leaf)) (.node 3923109632422927 20484049 (.node 3923072452838911 43 .leaf .leaf) .leaf)) (.node 3923603788998637 1 (.node 3923162245526527 1289 (.node 3923162210922991 1493771 .leaf .leaf) (.node 3923603581096183 695281 .leaf .leaf)) (.node 3923603858297671 41 (.node 3923603857056391 1 .leaf .leaf) .leaf))) (.node 3923630874182143 59 (.node 3923629040176177 1 (.node 3923628832117447 1 (.node 3923628642387703 7430153 .leaf .leaf) (.node 3923628832272823 101 .leaf .leaf)) (.node 3923630873928223 1 (.node 3923629109477887 43 .leaf .leaf) .leaf)) (.node 4050700449697921 11073859 (.node 3923631320041207 53 (.node 3923631318455677 211 .leaf .leaf) (.node 4050700446045181 569 .leaf .leaf)) (.node 4050725817421951 43 (.node 4050710597045767 307 .leaf .leaf) .leaf))))

def lookupPart109 : Table := (.node 4223841635769277 1 (.node 4051221045346303 113 (.node 4051189676366353 4673 (.node 4050726518776543 1 (.node 4050726051197311 73 .leaf .leaf) (.node 4051189442797831 1 .leaf .leaf)) (.node 4051220316505597 149 (.node 4051194976674847 97 .leaf .leaf) (.node 4051220584988671 1559 .leaf .leaf))) (.node 4091314801383037 1 (.node 4051267380548551 1 (.node 4051221052625023 1 .leaf .leaf) (.node 4051282167873007 1 .leaf .leaf)) (.node 4223839686662653 5857 (.node 4223827600697311 1 .leaf .leaf) .leaf))) (.node 4224327150853087 43 (.node 4224325846894591 481651 (.node 4223843715095617 73 (.node 4223843455399927 1 .leaf .leaf) (.node 4223843715349501 331 .leaf .leaf)) (.node 4224326147749501 41 (.node 4224326105858311 709 .leaf .leaf) .leaf)) (.node 4224359367843871 103 (.node 4224357044404351 1 (.node 4224347298230503 251 .leaf .leaf) (.node 4224357044406271 733 .leaf .leaf)) (.node 4224388242146431 65309 (.node 4224359375079751 8861 .leaf .leaf) .leaf))))

def lookupPart110 : Table := (.node 4361190668417017 1459 (.node 4360693649735551 4783 (.node 4360659298401661 151 (.node 4224423842828407 11897143 (.node 4224423841812871 257 .leaf .leaf) (.node 4360657218837817 107 .leaf .leaf)) (.node 4360691570122561 1 (.node 4360674933389881 1720703 .leaf .leaf) .leaf)) (.node 4361187511795447 13584019 (.node 4361178920944903 79 (.node 4361171949905383 1 .leaf .leaf) (.node 4361183352618613 172987 .leaf .leaf)) (.node 4361189590611967 47 (.node 4361189573838871 1 .leaf .leaf) .leaf))) (.node 4361195561713663 1 (.node 4361191670447071 1 (.node 4361191402045567 79 (.node 4361190672348661 109 .leaf .leaf) (.node 4361191402045693 103 .leaf .leaf)) (.node 4361191670448127 227 (.node 4361191670448061 3191 .leaf .leaf) .leaf)) (.node 4361213546848513 1 (.node 4361196847127293 1 (.node 4361195813341183 317 .leaf .leaf) (.node 4361205227454463 547 .leaf .leaf)) (.node 4361223946107871 71 (.node 4361217708080767 263 .leaf .leaf) .leaf))))

def lookupPart111 : Table := (.node 4361725763963527 149 (.node 4361694989254663 1 (.node 4361292572987407 911 (.node 4361280095979007 167 (.node 4361273856356113 1217 .leaf .leaf) (.node 4361290492843027 47 .leaf .leaf)) (.node 4361693551963207 1201 (.node 4361296731703423 61 .leaf .leaf) (.node 4361693816334367 229 .leaf .leaf))) (.node 4361719679877631 3391 (.node 4361715788644351 107 (.node 4361715518112517 4253 .leaf .leaf) (.node 4361716866577393 178183 .leaf .leaf)) (.node 4361719931535391 277 (.node 4361719688333311 6427 .leaf .leaf) .leaf))) (.node 4361762625356287 2347 (.node 4361751900524671 1087 (.node 4361741828906233 28813 (.node 4361726028334657 13477 .leaf .leaf) (.node 4361750139895831 79 .leaf .leaf)) (.node 4361762618998783 619 (.node 4361761544487043 53 .leaf .leaf) .leaf)) (.node 4361794818278431 10639 (.node 4361778183667711 2930761 (.node 4361777913132007 1 .leaf .leaf) (.node 4361779263713383 59 .leaf .leaf)) (.node 4361810396291071 1016419 (.node 4361804224302103 3237709 .leaf .leaf) .leaf))))

def lookupPart112 : Table := (.node 4502988534406423 17903 (.node 4362366272757697 613 (.node 4361862458685271 53 (.node 4361820862025761 59 (.node 4361812543672351 19861 .leaf .leaf) (.node 4361829182349343 433 .leaf .leaf)) (.node 4361895738707743 43 (.node 4361879099776831 251 .leaf .leaf) .leaf)) (.node 4502483005075423 1 (.node 4501929091669693 1307087 (.node 4362398171888671 1 .leaf .leaf) (.node 4502483005073407 41 .leaf .leaf)) (.node 4502562443789323 67 (.node 4502551706993761 41 .leaf .leaf) .leaf))) (.node 4503032691679231 1 (.node 4503010013267071 577 (.node 4502997128466943 1 (.node 4502989679305087 877 .leaf .leaf) (.node 4502998260786463 587 .leaf .leaf)) (.node 4503030545795071 107 (.node 4503015448911871 59 .leaf .leaf) .leaf)) (.node 4503067048869943 32713 (.node 4503041014267903 5209 (.node 4503034571829631 1 .leaf .leaf) (.node 4503045576556543 31147 .leaf .leaf)) (.node 4503084224479261 56891 (.node 4503075634772983 691 .leaf .leaf) .leaf))))

def lookupPart113 : Table := (.node 4503565267632127 1571 (.node 4503118582644727 44059 (.node 4503101402513407 59 (.node 4503084226576447 627379 (.node 4503084224804863 227 .leaf .leaf) (.node 4503097109854207 1 .leaf .leaf)) (.node 4503118581596287 353 (.node 4503114287611903 683 .leaf .leaf) (.node 4503118582120447 761 .leaf .leaf))) (.node 4503529834422271 1109 (.node 4503528626472223 397759 (.node 4503170116222873 109 .leaf .leaf) (.node 4503529834418143 89 .leaf .leaf)) (.node 4503556677762943 1 (.node 4503530841047551 2441 .leaf .leaf) .leaf))) (.node 4503616806846463 53 (.node 4503615598873087 13807 (.node 4503582179082751 1511 (.node 4503573855506437 53 .leaf .leaf) (.node 4503586740371461 3546451 .leaf .leaf)) (.node 4503616731348127 367 (.node 4503615733090303 1 .leaf .leaf) .leaf)) (.node 4503633986322433 1 (.node 4503632912826367 41 (.node 4503632774412223 1256681 .leaf .leaf) (.node 4503633919474687 97863019 .leaf .leaf)) (.node 4503638279831527 173 (.node 4503633986584063 29983 .leaf .leaf) .leaf))))

def lookupPart114 : Table := (.node 4504193914445311 151 (.node 4503705684577741 53 (.node 4503659752587271 2311 (.node 4503651164880871 3919 (.node 4503642576945151 8837683 .leaf .leaf) (.node 4503651166846903 181 .leaf .leaf)) (.node 4503702706585591 71 (.node 4503668346847231 1 .leaf .leaf) .leaf)) (.node 4503708540959197 1051 (.node 4503707911874461 173 (.node 4503707768417287 41 .leaf .leaf) (.node 4503708028335127 1 .leaf .leaf)) (.node 4503805788946447 1 (.node 4503737066323951 1 .leaf .leaf) .leaf))) (.node 4504227174889921 1 (.node 4504222902247423 137849 (.node 4504222122309631 149 (.node 4504222105083871 2264551 .leaf .leaf) (.node 4504222366040191 181 .leaf .leaf)) (.node 4504226850781183 1097 (.node 4504226532558847 79 .leaf .leaf) .leaf)) (.node 4504255369686733 1567 (.node 4504229392515583 79 (.node 4504229392508161 4133 .leaf .leaf) (.node 4504255361343487 6302981 .leaf .leaf)) (.node 4504255630642951 1579 (.node 4504255519835167 41 .leaf .leaf) .leaf))))

def lookupPart115 : Table := (.node 4650662579418847 3967 (.node 4650153926721151 14083 (.node 4650113716940287 1 (.node 4504258375831933 903179 (.node 4504257864531967 111847 .leaf .leaf) (.node 4649593734542797 437543 .leaf .leaf)) (.node 4650131457949183 931901 (.node 4650131453755903 509 .leaf .leaf) (.node 4650134773164031 79 .leaf .leaf))) (.node 4650160831268863 39113 (.node 4650154731928063 67 (.node 4650154178348311 1 .leaf .leaf) (.node 4650156412763647 1 .leaf .leaf)) (.node 4650161381195647 1 (.node 4650161381187583 397 .leaf .leaf) .leaf))) (.node 4650699170250751 1 (.node 4650693064913023 1 (.node 4650663688230151 149 (.node 4650663618931117 43 .leaf .leaf) (.node 4650692501348161 27308573 .leaf .leaf)) (.node 4650693618556927 1249 (.node 4650693081688063 22679 .leaf .leaf) .leaf)) (.node 4650719676595231 95443 (.node 4650715794339871 251 (.node 4650715258092031 115663 .leaf .leaf) (.node 4650719424937471 79 .leaf .leaf)) (.node 4650728563933183 4476931 (.node 4650719693372287 175393 .leaf .leaf) .leaf))))

def lookupPart116 : Table := (.node 5170123630914271 499 (.node 4650782324136001 1 (.node 4650781787297791 61 (.node 4650781518858751 61 (.node 4650752393264701 73 .leaf .leaf) (.node 4650781518859261 79 .leaf .leaf)) (.node 4650782315786143 73 (.node 4650782284396543 45247 .leaf .leaf) .leaf)) (.node 5007955208778721 1033 (.node 4802663805972511 1 (.node 4802633728916641 1 .leaf .leaf) (.node 4802664065852221 47 .leaf .leaf)) (.node 5170116176477431 131 (.node 5007957674412031 10301 .leaf .leaf) .leaf))) (.node 5170171689745351 31723 (.node 5170143355543057 269 (.node 5170135901388511 9533 (.node 5170135583200957 59 .leaf .leaf) (.node 5170140810369517 64627 .leaf .leaf)) (.node 5170147041799807 110989 (.node 5170143355853821 1 .leaf .leaf) .leaf)) (.node 5170733819955271 97 (.node 5170174079836657 157 (.node 5170173765711277 191 .leaf .leaf) (.node 5170733801309311 65183 .leaf .leaf)) (.node 5170733821198207 1066651 (.node 5170733821067263 149 .leaf .leaf) .leaf))))

def lookupPart117 : Table := (.node 5170774553919487 739 (.node 5170771689900031 8807 (.node 5170767078499591 19843 (.node 5170759760214823 1 (.node 5170733821198333 569 .leaf .leaf) (.node 5170766780317693 89 .leaf .leaf)) (.node 5170767148577773 109 (.node 5170767098544127 3958013 .leaf .leaf) (.node 5170768381394431 257 .leaf .leaf))) (.node 5170774542731911 1 (.node 5170772008124383 1 (.node 5170772008124287 16007 .leaf .leaf) (.node 5170772008124413 607 .leaf .leaf)) (.node 5170774553918461 3923 (.node 5170774543974967 991 .leaf .leaf) .leaf))) (.node 5170886731793407 41 (.node 5170807823403007 1 (.node 5170807820339767 101 (.node 5170805285715967 33886033 .leaf .leaf) (.node 5170807821582847 1 .leaf .leaf)) (.node 5170886723404663 16963 (.node 5170807831527391 474211 .leaf .leaf) .leaf)) (.node 5337629846658943 11239 (.node 5337619660462423 83 (.node 5337585313502503 1 .leaf .leaf) (.node 5337619664656183 1 .leaf .leaf)) (.node 5338256039245501 17479279 (.node 5338240764493303 2237 .leaf .leaf) .leaf))))

def lookupPart118 : Table := (.node 5338909043654623 1 (.node 5338378223161987 43 (.node 5338332400770001 53 (.node 5338294221406207 71 (.node 5338286585836447 1 .leaf .leaf) (.node 5338296766596127 131 .leaf .leaf)) (.node 5338362950857087 443 (.node 5338348958794303 137 .leaf .leaf) .leaf)) (.node 5338903952064511 733 (.node 5338878494113663 1 (.node 5338383310668223 307 .leaf .leaf) (.node 5338897578837817 131 .leaf .leaf)) (.node 5338909042606081 1 (.node 5338908725430271 6605891 .leaf .leaf) .leaf))) (.node 5338973952598807 2827673 (.node 5338919226834943 1 (.node 5338911580645441 19429 (.node 5338911421571071 5618707 .leaf .leaf) (.node 5338912764088831 1 .leaf .leaf)) (.node 5338953578184703 163 (.node 5338943403327487 59 .leaf .leaf) .leaf)) (.node 5339700169051537 1 (.node 5339014686046207 142885801 (.node 5339000691966481 163 .leaf .leaf) (.node 5339014686048247 19252669 .leaf .leaf)) (.node 5513337355367551 311 (.node 5513337057032191 9461 .leaf .leaf) .leaf))))

def lookupPart119 : Table := (.node 4361255137487431 1429 (.node 3922062360116863 4153 (.node 3798995936296447 73 (.node 3416933686895647 617 lookupPart103 lookupPart104) (.node 3799474218418687 2113 lookupPart105 lookupPart106)) (.node 4050726036613111 12613 (.node 3923049737879617 173 lookupPart107 lookupPart108) (.node 4224390581972983 1 lookupPart109 lookupPart110))) (.node 4504257747964033 1 (.node 4503084224774143 47 (.node 4361812535410591 12941 lookupPart111 lookupPart112) (.node 4503638281928671 113 lookupPart113 lookupPart114)) (.node 5170733821198303 1 (.node 4650729093496831 197 lookupPart115 lookupPart116) (.node 5338259858079223 47 lookupPart117 lookupPart118))))

def lookupPart120 : Table := (.node 6410920234453681 199 (.node 6328416390423991 59 (.node 5766160343612737 1543 (.node 5513373485289853 1889 (.node 5513372857499641 707501 .leaf .leaf) (.node 5766156689688607 1381 .leaf .leaf)) (.node 5953734082477303 1 (.node 5953665898045471 827 .leaf .leaf) (.node 6129831726476407 13063 .leaf .leaf))) (.node 6329253866521087 89 (.node 6329195035458313 1 (.node 6329172409518151 89 .leaf .leaf) (.node 6329213143482367 2935813 .leaf .leaf)) (.node 6410920234200241 281 (.node 6329285575578583 1 .leaf .leaf) .leaf))) (.node 6410971175589367 53 (.node 6410969604467551 431 (.node 6410966886852223 1 (.node 6410920687386751 1 .leaf .leaf) (.node 6410968033346311 3079 .leaf .leaf)) (.node 6410971076509567 1 (.node 6410970736807423 3923 .leaf .leaf) .leaf)) (.node 6618627411976471 167 (.node 6618601810031527 1 (.node 6618598302993037 227 .leaf .leaf) (.node 6618611627893063 1 .leaf .leaf)) (.node 6618636385252081 86561 (.node 6618630100766413 499 .leaf .leaf) .leaf))))

def lookupPart121 : Table := (.node 6619520615796511 53 (.node 6619444451213311 167 (.node 6619396108177933 43 (.node 6619393948597873 887 (.node 6619393715029351 673 .leaf .leaf) (.node 6619394416521343 72907 .leaf .leaf)) (.node 6619444160763877 563 (.node 6619425978397237 271 .leaf .leaf) .leaf)) (.node 6619448603572417 73 (.node 6619444918764031 1567 (.node 6619444801961983 263 .leaf .leaf) (.node 6619447668250567 1217 .leaf .leaf)) (.node 6619520555495941 73 (.node 6619472211926257 7673 .leaf .leaf) .leaf))) (.node 6833867344583647 14051 (.node 6619545455919457 73 (.node 6619524355389181 157 (.node 6619520670316327 73 .leaf .leaf) (.node 6619545222083887 149 .leaf .leaf)) (.node 6833033161479661 6367 (.node 6619545921232603 1103 .leaf .leaf) .leaf)) (.node 6834779934105853 1 (.node 6834649514115517 2549993 (.node 6834647739362881 12541 .leaf .leaf) (.node 6834779875676287 1 .leaf .leaf)) (.node 7057985862453247 253157 (.node 6834884166169243 353 .leaf .leaf) .leaf))))

def lookupPart122 : Table := (.node 7359680467031071 43 (.node 7359665893351297 47 (.node 7359625046469601 14361211 (.node 7359620982132511 1 (.node 7358739419971333 877 .leaf .leaf) (.node 7359621435067903 1 .leaf .leaf)) (.node 7359626114687233 101 (.node 7359625074778111 1 .leaf .leaf) (.node 7359627933517063 1733663 .leaf .leaf))) (.node 7359679427113471 75315379 (.node 7359678974177311 1831 (.node 7359675724412743 229 .leaf .leaf) (.node 7359679410864127 67 .leaf .leaf)) (.node 7359679930826623 113 (.node 7359679930699807 107 .leaf .leaf) .leaf))) (.node 7359795350453731 89 (.node 7359684074278903 103 (.node 7359683050475551 34632761 (.node 7359680467036423 1 .leaf .leaf) (.node 7359684027571453 89 .leaf .leaf)) (.node 7359792230630383 73 (.node 7359764152140913 15777457 .leaf .leaf) .leaf)) (.node 7598020392665887 106759 (.node 7597977378748927 547021 (.node 7597119935712961 41 .leaf .leaf) (.node 7598013613330303 1009 .leaf .leaf)) (.node 7598022741786241 1 (.node 7598020860280831 54877 .leaf .leaf) .leaf))))

def lookupPart123 : Table := (.node 7598890490918911 1 (.node 7598075881783423 61 (.node 7598069843154943 1667 (.node 7598051726163967 41 (.node 7598047297536511 53 .leaf .leaf) (.node 7598066221891393 127 .leaf .leaf)) (.node 7598069843609863 1 (.node 7598069843583103 821 .leaf .leaf) .leaf)) (.node 7598888452722103 5304241 (.node 7598079640469503 16607 (.node 7598076973217791 43 .leaf .leaf) (.node 7598080649092861 1 .leaf .leaf)) (.node 7598888679188413 1181 (.node 7598888679186631 199 .leaf .leaf) .leaf))) (.node 7598948464467967 2219621 (.node 7598946056634367 67 (.node 7598943213122647 1549 (.node 7598926724513287 47 .leaf .leaf) (.node 7598945809183681 849481 .leaf .leaf)) (.node 7598947998629887 3578249 (.node 7598947994974471 3529 .leaf .leaf) .leaf)) (.node 7598950334791807 89 (.node 7598949150446977 1319 (.node 7598948466286591 131 .leaf .leaf) (.node 7598949277835263 149 .leaf .leaf)) (.node 7598981754639871 1 (.node 7598950344261631 1 .leaf .leaf) .leaf))))

def lookupPart124 : Table := (.node 7599091082118103 397 (.node 7599004118417407 89 (.node 7598989000565761 3001 (.node 7598988733179391 1 (.node 7598988548678431 1 .leaf .leaf) (.node 7598988951330823 10337 .leaf .leaf)) (.node 7598992759703551 5917081 (.node 7598992306767391 4157 .leaf .leaf) (.node 7599003898216447 2207 .leaf .leaf))) (.node 7599008310960127 701 (.node 7599008310624127 461 (.node 7599008262406111 1324613 .leaf .leaf) (.node 7599008310624253 9029 .leaf .leaf)) (.node 7599090861914623 199 (.node 7599034961688343 1619 .leaf .leaf) .leaf))) (.node 7844192022036511 3559 (.node 7599124262289151 127 (.node 7599095224123903 1823 (.node 7599094217396221 293 .leaf .leaf) (.node 7599119984033791 587 .leaf .leaf)) (.node 7844188314724351 43 (.node 7844169576861823 1 .leaf .leaf) .leaf)) (.node 7845095440317703 8719 (.node 7845089856177733 1 (.node 7844192055586807 40660129 .leaf .leaf) (.node 7845089861721823 1 .leaf .leaf)) (.node 7845097344303103 197 (.node 7845097338908287 28627 .leaf .leaf) .leaf))))

def lookupPart125 : Table := (.node 7845276872146303 2087 (.node 7845149715399967 1 (.node 7845134752927231 101 (.node 7845134719373407 30671177 (.node 7845127267549183 21153971 .leaf .leaf) (.node 7845134752021471 1 .leaf .leaf)) (.node 7845145974136831 719 (.node 7845145907044447 1831331 .leaf .leaf) .leaf)) (.node 7845246945246751 1 (.node 7845232009186303 173 (.node 7845202082456071 1 .leaf .leaf) (.node 7845246909604087 1 .leaf .leaf)) (.node 7845269422948417 79 (.node 7845265681572607 1 .leaf .leaf) .leaf))) (.node 7846054997786623 457 (.node 7846052943102481 7853 (.node 7846030796304871 9677 (.node 7845993149576887 9679 .leaf .leaf) (.node 7846032666951967 1 .leaf .leaf)) (.node 7846053244043263 1 (.node 7846053002903551 67 .leaf .leaf) .leaf)) (.node 7846099542867967 1097 (.node 7846055114695711 71 (.node 7846055114588671 1 .leaf .leaf) (.node 7846092524240863 1 .leaf .leaf)) (.node 7846114972155871 451201 (.node 7846100010401791 359 .leaf .leaf) .leaf))))

def lookupPart126 : Table := (.node 7846354421834743 8447 (.node 7846212249765367 349 (.node 7846189334351383 32321 (.node 7846143034996831 1753 (.node 7846142967888487 41 .leaf .leaf) (.node 7846144838569447 901643 .leaf .leaf)) (.node 7846204698263551 41 (.node 7846189800973057 673 .leaf .leaf) (.node 7846204700360671 89 .leaf .leaf))) (.node 7846324423943167 1 (.node 7846234697566207 1 (.node 7846234690715647 631 .leaf .leaf) (.node 7846234698021127 16661213 .leaf .leaf)) (.node 7846354421832967 41 (.node 7846324490004463 53 .leaf .leaf) .leaf))) (.node 7847258204801527 8521129 (.node 7847256730365361 127 (.node 7847256305737951 239 (.node 7847207577997273 701 .leaf .leaf) (.node 7847256721545463 73 .leaf .leaf)) (.node 7847258080353247 1 (.node 7847257664234893 41 .leaf .leaf) .leaf)) (.node 7847261731038973 761 (.node 7847261531262193 137 (.node 7847260639544191 7541 .leaf .leaf) (.node 7847261545387903 3137 .leaf .leaf)) (.node 7847261748237343 2379683 (.node 7847261747856511 43 .leaf .leaf) .leaf))))

def lookupPart127 : Table := (.node 8102533895057863 103 (.node 8102389953349687 2549 (.node 8101453023054583 179 (.node 8101451600193277 1987 (.node 8101421193567313 2738063 .leaf .leaf) (.node 8101452102451711 13004077 .leaf .leaf)) (.node 8101453037665543 277 (.node 8101453037553151 131 .leaf .leaf) .leaf)) (.node 8102441140748287 41 (.node 8102440702306303 1237 (.node 8102389953363967 80021 .leaf .leaf) (.node 8102440702312447 1039 .leaf .leaf)) (.node 8102533894533577 163 (.node 8102442090692161 14423 .leaf .leaf) .leaf))) (.node 8447701474283641 457 (.node 8447675344709863 137 (.node 8447639086742431 59 (.node 8182694061858817 149 .leaf .leaf) (.node 8447655201394621 239 .leaf .leaf)) (.node 8447687430699007 61 (.node 8447686910799853 233 .leaf .leaf) .leaf)) (.node 8448713568850207 30593 (.node 8447753977282687 1 (.node 8447749818597247 9857 .leaf .leaf) (.node 8448694596429271 137605423 .leaf .leaf)) (.node 8448714084746497 73 (.node 8448714056314897 3067 .leaf .leaf) .leaf))))

def lookupPart128 : Table := (.node 8722341207411703 1 (.node 8448815456344513 1 (.node 8448780643991551 11117 (.node 8448718768439167 103 (.node 8448718766408191 16543283 .leaf .leaf) (.node 8448765049182973 71 .leaf .leaf)) (.node 8448785305375231 46103 (.node 8448781147705351 1 .leaf .leaf) (.node 8448815452290271 47 .leaf .leaf))) (.node 8721318596786941 47 (.node 8448877848519181 10211 (.node 8448847685656831 71 .leaf .leaf) (.node 8448914239857151 331 .leaf .leaf)) (.node 8721383140277887 243227 (.node 8721383139753631 1 .leaf .leaf) .leaf))) (.node 8722383340894207 13903 (.node 8722382804091391 12503011 (.node 8722366705269991 64877 (.node 8722358380790023 383 .leaf .leaf) (.node 8722378640229637 1759 .leaf .leaf)) (.node 8722383340863487 2586271 (.node 8722383307345951 51069211 .leaf .leaf) .leaf)) (.node 8722410454877191 857 (.node 8722393818231271 197 (.node 8722391660232703 1 .leaf .leaf) (.node 8722393820135431 61 .leaf .leaf)) (.node 8722431255468793 881 (.node 8722410456971767 5610211 .leaf .leaf) .leaf))))

def lookupPart129 : Table := (.node 8722560187764223 1 (.node 8722447892215807 163567 (.node 8722447891692511 263 (.node 8722435416161407 1 (.node 8722435416096007 19377341 .leaf .leaf) (.node 8722443734547967 1 .leaf .leaf)) (.node 8722447892185087 1 (.node 8722447891693567 59 .leaf .leaf) .leaf)) (.node 8722526913969247 553687 (.node 8722452051847441 43 (.node 8722447892217823 16451 .leaf .leaf) (.node 8722524752351623 3067 .leaf .leaf)) (.node 8722560185291143 9551 (.node 8722551872460823 7755157 .leaf .leaf) .leaf))) (.node 8723431040419327 328007 (.node 8723389834368127 191 (.node 8723387640793087 3011 (.node 8722560191433721 89923 .leaf .leaf) (.node 8723387867218183 1 .leaf .leaf)) (.node 8723389980606463 509 (.node 8723389850616823 67 .leaf .leaf) .leaf)) (.node 8723438839796767 1 (.node 8723431573226527 167329 (.node 8723431543734367 1 .leaf .leaf) (.node 8723433741535441 1 .leaf .leaf)) (.node 8723439355560967 593 (.node 8723439343112257 1 .leaf .leaf) .leaf))))

def lookupPart130 : Table := (.node 8723556367327231 311 (.node 8723495997551617 167 (.node 8723456351602687 79 (.node 8723453737766983 109 (.node 8723451787908223 641 .leaf .leaf) (.node 8723454258384967 1 .leaf .leaf)) (.node 8723458682781823 103 (.node 8723456531235871 3137 .leaf .leaf) (.node 8723458699550977 641 .leaf .leaf))) (.node 8723508599193631 13339 (.node 8723500296568831 2488121 (.node 8723500292506591 439 .leaf .leaf) (.node 8723508096008191 301759 .leaf .leaf)) (.node 8723555830458367 157 (.node 8723525254774783 2141 .leaf .leaf) .leaf))) (.node 8723591808975103 3313 (.node 8723558531494111 239 (.node 8723558523232351 223 (.node 8723556451746757 827 .leaf .leaf) (.node 8723558527426783 353 .leaf .leaf)) (.node 8723589610864123 107 (.node 8723589103607743 1 .leaf .leaf) .leaf)) (.node 8723758197456487 673 (.node 8723658357082111 61 (.node 8723633406588007 577 .leaf .leaf) (.node 8723658363175423 8123 .leaf .leaf)) (.node 8724731538349633 654221 (.node 8724727614287617 1 .leaf .leaf) .leaf))))

def lookupPart131 : Table := (.node 9005979341835103 208497869 (.node 9004966010142721 1 (.node 9003841007680633 41 (.node 8724796343777341 491 (.node 8724796189675261 1 .leaf .leaf) (.node 8724801260887927 1279 .leaf .leaf)) (.node 9004948832387071 79 (.node 9004880125885927 367 .leaf .leaf) .leaf)) (.node 9004991776817143 1 (.node 9004974601158397 338803 (.node 9004966010150911 79997 .leaf .leaf) (.node 9004991776751623 704027 .leaf .leaf)) (.node 9005962317266911 541 (.node 9005069063751223 3347 .leaf .leaf) .leaf))) (.node 9006056798732281 43 (.node 9006022441107463 1 (.node 9006005265563623 1 (.node 9005994525335551 167 .leaf .leaf) (.node 9006018147221503 22543 .leaf .leaf)) (.node 9006039616815103 67 (.node 9006031032025087 35677 .leaf .leaf) .leaf)) (.node 9006069680463871 1 (.node 9006065386540927 41 (.node 9006065383374847 227 .leaf .leaf) (.node 9006065386545151 4523 .leaf .leaf)) (.node 9006073974374401 4493 (.node 9006073438618111 1 .leaf .leaf) .leaf))))

def lookupPart132 : Table := (.node 9007059668836351 8623 (.node 9006202804502593 19219 (.node 9006168453152887 1 (.node 9006134093152387 461 (.node 9006086854017541 25561 .leaf .leaf) (.node 9006168449613823 409 .leaf .leaf)) (.node 9006194219712511 1 (.node 9006185631776791 1 .leaf .leaf) (.node 9006202796639263 53 .leaf .leaf))) (.node 9006228573126913 1 (.node 9006219986206753 1 (.node 9006202805026303 54062849 .leaf .leaf) (.node 9006228566836231 21803 .leaf .leaf)) (.node 9006340228775671 821 (.node 9006237165289471 41651 .leaf .leaf) .leaf))) (.node 9007111208046583 15287 (.node 9007104631439743 1 (.node 9007102349744767 3490187 (.node 9007102341356311 541 .leaf .leaf) (.node 9007102618179583 643 .leaf .leaf)) (.node 9007110939611647 1 (.node 9007110671179903 1 .leaf .leaf) .leaf)) (.node 9007128387715063 24700649 (.node 9007113204531487 181 (.node 9007112684441863 139 .leaf .leaf) (.node 9007128110956543 127 .leaf .leaf)) (.node 9007130535133183 59 (.node 9007130384269183 25793 .leaf .leaf) .leaf))))

def lookupPart133 : Table := (.node 9007416056670253 41 (.node 9007310923464703 1 (.node 9007267822171903 73 (.node 9007231466184703 107 (.node 9007199254740991 6361 .leaf .leaf) (.node 9007265817264193 1 .leaf .leaf)) (.node 9007302333693823 83 (.node 9007284617013247 1 .leaf .leaf) .leaf)) (.node 9007405412909041 41 (.node 9007336693694461 137 (.node 9007336691597311 1 .leaf .leaf) (.node 9007346140700353 157 .leaf .leaf)) (.node 9007411369116637 41 (.node 9007411050967897 109 .leaf .leaf) .leaf))) (.node 9007611577630747 313 (.node 9007448364154873 479 (.node 9007417096405087 113 (.node 9007416056733727 4567 .leaf .leaf) (.node 9007439773958137 6701 .leaf .leaf)) (.node 9007474134745087 1 (.node 9007474132647901 358703 .leaf .leaf) .leaf)) (.node 9008445788246143 41 (.node 9008444177670337 87811 (.node 9008443690209247 59 .leaf .leaf) (.node 9008444244618751 71 .leaf .leaf)) (.node 9008446999543297 127 (.node 9008445804493063 1 .leaf .leaf) .leaf))))

def lookupPart134 : Table := (.node 9008515496050687 59 (.node 9008510739373471 233 (.node 9008458785032191 1 (.node 9008453063874631 1 (.node 9008452746893311 131 .leaf .leaf) (.node 9008453701566463 83 .leaf .leaf)) (.node 9008510706875857 419 (.node 9008510219411167 83 .leaf .leaf) .leaf)) (.node 9008511677210887 1 (.node 9008511040913407 1307 (.node 9008511039670327 103 .leaf .leaf) (.node 9008511663212023 1663 .leaf .leaf)) (.node 9008515209101311 811 (.node 9008512317459463 159191 .leaf .leaf) .leaf))) (.node 9299187469069213 8940167 (.node 9008649136345723 186687971 (.node 9008516768989183 647 (.node 9008515696566271 61 .leaf .leaf) (.node 9008619863282041 43 .leaf .leaf)) (.node 9008654228045881 97 (.node 9008653188105211 41 .leaf .leaf) .leaf)) (.node 9300287287451647 75014759 (.node 9300254037007111 83 (.node 9300251813867137 1259851 .leaf .leaf) (.node 9300285677041663 1 .leaf .leaf)) (.node 9300312791976991 23981 (.node 9300309447080983 41 .leaf .leaf) .leaf))))

def lookupPart135 : Table := (.node 9301385487910903 1 (.node 9301325150449153 181 (.node 9300322769567743 1571 (.node 9300322752923647 8330857 (.node 9300321696088063 9090611 .leaf .leaf) (.node 9300322755086071 19081 .leaf .leaf)) (.node 9300464681362171 1 (.node 9300322769696767 61 .leaf .leaf) .leaf)) (.node 9301383912185863 131 (.node 9301371720598807 1 (.node 9301325158835911 139 .leaf .leaf) (.node 9301371728987383 4435237 .leaf .leaf)) (.node 9301384733605693 43 (.node 9301383945740023 89 .leaf .leaf) .leaf))) (.node 9301440460456063 2166029 (.node 9301438798780417 89293 (.node 9301429979314687 89 (.node 9301387220336767 1 .leaf .leaf) (.node 9301438295464927 929 .leaf .leaf)) (.node 9301439386744831 2621 (.node 9301439386744447 1757653 .leaf .leaf) .leaf)) (.node 9301563541040767 83 (.node 9301540268576767 587413 (.node 9301440460477471 1 .leaf .leaf) (.node 9301563037718527 1003417 .leaf .leaf)) (.node 9605329275019783 109 (.node 9605329274553631 1931 .leaf .leaf) .leaf))))

def lookupPart136 : Table := (.node 8448714608771071 8796761 (.node 7598986585448701 3833 (.node 7127836986228487 1721 (.node 6618639686815231 1 lookupPart120 lookupPart121) (.node 7598037215430751 139 lookupPart122 lookupPart123)) (.node 7846142734053373 173 (.node 7845112302243967 67 lookupPart124 lookupPart125) (.node 7847262640080631 337 lookupPart126 lookupPart127))) (.node 9006073975414783 3607 (.node 8723439376666591 97 (.node 8722435415153917 149 lookupPart128 lookupPart129) (.node 8724740193875527 73 lookupPart130 lookupPart131)) (.node 9008448030797953 89 (.node 9007156300922887 1 lookupPart132 lookupPart133) (.node 9300312825527293 89 lookupPart134 lookupPart135))))

def lookupPart137 : Table := (.node 545234887472101 419 (.node 34075937096191 1427 (.node 2062675353631 983 lookupPart17 lookupPart34) (.node 145336922464351 73 lookupPart51 lookupPart68)) (.node 3205483216958167 8090897 (.node 1162699877910463 226741 lookupPart85 lookupPart102) (.node 5513372837610367 269 lookupPart119 lookupPart136)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in

def table := lookupPart137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
def nodes : List Nat := [
  [3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 126943, 131071, 155383, 262111, 262147, 524221, 524287, 1048447, 1048573, 1769281],
  [2031103, 2096893, 4194271, 7077127, 8662657, 14154247, 16248703, 16248823, 16777183, 17325313, 28308493, 33554167, 56616991, 67108351, 116916223, 116917561, 233803903, 259979263, 277205023, 452936191],
  [519962623, 536866807, 554410111, 616408327, 636452863, 1039917313, 1073733343, 1073758207, 1108813087, 1272750343, 2079833983, 2079874297, 2147205121, 2147477503, 2147483647, 3156397303, 3741361951, 4159668223, 4159700983, 4159764463],
  [4295032831, 5091590143, 7246974463, 7482616927, 7482723967, 8588877823, 8589017071, 15454180087, 16636749061, 16636772863, 17180131327, 25251176647, 25251178423, 33277345663, 34360131583, 34360786951, 39449568337, 57975799807, 57975824383, 59860992511],
  [61816720351, 68718952447, 68719738873, 70955831677, 115951599613, 119721977887, 119723583487, 133110050911, 137422045183, 137423224633, 137437872127, 141911646973, 141928988671, 231874874353, 239447164927, 266186015041, 266187984991, 266218004677, 274810540063, 274842255487],
  [274842779647, 274842779713, 274881314803, 274918075441, 325863244831, 325865498407, 449199206593, 478830393343, 478837701763, 515668616257, 532372030081, 549686607871, 567646652977, 567712300543, 808037652703, 834314167327, 927606013951, 927613313281, 927623412613, 957659420671],
  [1031345356927, 1064745010183, 1064883451903, 1064887251871, 1099239014911, 1099374264577, 1099376361463, 1099494588481, 1099500093463, 1099503239167, 1099515821983, 1303294487647, 1303452979327, 1854985561591, 1854993097207, 1854999912223, 1855211913727, 1855212027901, 1915306968823, 1915540342783],
  [1978134937087, 2129487104791, 2129733881983, 2129762718751, 2198478029821, 2198746432261, 2198771594143, 2198777885671, 2199006445567, 2199031119673, 2199329516983, 2270846231293, 2606874264703, 2606940764671, 3232150610497, 3337294889281, 3956269874173, 3956270102527, 4125381427711, 4258976240671],
  [4259007759871, 4259466748423, 4259499997183, 4397534799583, 4398101036863, 4398113619967, 4398180729727, 4398689820673, 4541173227391, 4541698404343, 4890583666417, 5049577244671, 5049584525311, 5213747286343, 5213778052177, 6464301221887, 6464301676543, 6673698607231, 6674589778561, 7419997044157],
  [7420849945567, 7420885338343, 7661286293503, 7661373937207, 7662161135647, 7662309277663, 8250762347647, 8518015519231, 8519000605183, 8794949820703, 8795010891703, 8796067856383, 8796160130047, 8797323032257, 8797374529543, 9082288003807, 9083557654021, 10098001212913, 10099234045951, 10427556104353],
  [10427623834591, 10427695949023, 12928601987071, 12928610635903, 14374260615367, 14841699891133, 14841775393777, 14841803700223, 14842030170223, 14842030956667, 15322528814311, 15324322285567, 17037967499521, 17590239853567, 17590290185983, 17594617665271, 17594636135863, 18164690747143, 18164692895263, 18166910517247],
  [20198178988543, 20198326913671, 20198776296067, 20852622301183, 27570257275207, 29683383033727, 29683549738981, 29683626024991, 30645495748831, 30649003275661, 30649237372927, 30649354287367, 33002791440511, 33002807681281, 33003067599121, 34071807828481, 35184036545023, 35184094183423, 35189496253567, 36329385790591],
  [36333535232317, 36333586956817, 36333747604471, 40396357978111, 40396656313471, 41709988235263, 43073225293831, 50085680572813, 57497495389441, 57497499459583, 59359534317757, 59367252426751, 61290115257247, 61290992021887, 61291225563643, 61298007075607, 61298357828293, 61299175726933, 61299643920583, 66005615378431],
  [66006102843391, 68143619850751, 68144026688761, 68144086413877, 68145001499671, 68151467974783, 68151869998087, 68153043836923, 70351498256383, 70359616389247, 70359751589887, 70359885832351, 70359915184837, 70360892341471, 70367653662847, 70367987107381, 70368206127103, 70368542818303, 70368993732391, 70369549481983],
  [70369817919487, 70379037102343, 72658771581181, 72667062076093, 72667495208941, 80792715645457, 80792715956221, 80793352404991, 80793872212231, 83420448834847, 83420490962047, 83422104469471, 86145896177617, 86146450587661, 98894591664391, 114994080860767, 118719489024007, 118733343319543, 118733495437873, 118734927568183],
  [118735381516351, 118736249750527, 122579645920441, 122580230514487, 122580347416447, 122581516373527, 122581983519481, 122581984043773, 122596714608013, 122613464810257, 126585203711767, 132010223591101, 132011222632447, 136287239701471, 136288237823047, 136288248315871, 136303748384767, 136304007839743, 136304040149503, 136306641993727],
  [136307161948417, 140702593908607, 140719232778493, 140719234778623, 140735307325567, 140738696310271, 140757168516127, 145316400158473, 145334175317761, 145335259234303, 161566746918391, 161585431912447, 161586625253887, 161587744735231, 161590210329697, 166840907614207, 166841024188543, 197787910423057, 200342732906941, 206857639100383],
  [206857653709591, 213586872913951, 229989967943041, 229989981557767, 237439636482967, 237468509586481, 237469008200191, 237471727816711, 245159058038317, 245159058178807, 245159759504887, 245163967038961, 245163967959103, 245189156569087, 245190391382527, 245191092879871, 245193896886271, 245226773708557, 272543223117301, 272573767089853],
  [272574738333823, 272576496615391, 272576496631807, 272576735627263, 272605920116863, 272607480520831, 272609384140831, 272612176142401, 272617443736051, 281443837804543, 281470539154513, 281470677565471, 281473886192671, 281474439839743, 281476050427903, 281515960605421, 281516010428383, 290668316557063, 300166539849223, 323170843935871],
  [323173409619967, 323175330357247, 333688417353721, 344583584710471, 383119965930271, 400685430428263, 413715482797087, 413720042025397, 427116709036477, 427168853671423, 474875850833143, 474877093210297, 474877325964421, 474877956096031, 474879742674943, 474879776227327, 474880042598911, 474932920343767, 474934277316607, 474934279029247],
  [474937718472703, 474937752018943, 474938019414007, 474944990613343, 490260133044727, 490318116357613, 490320454221823, 490327000574143, 490327931981311, 490384052410591, 490453604034103, 506398709578561, 506410300213627, 528044922011911, 528048822746623, 528052980353551, 545086446234601, 545152733409247, 545152993230847, 545218466546527],
  [545219256000511, 545222270861287, 545222407964173, 562873718300671, 562879086460927, 562884454346623, 562889822830591, 562941229302271, 562956395855863, 562963503545857, 563031955861471, 581270106005503, 581270172649447, 581344048635577, 625985750387383, 646272078636097, 646340956090237, 646345893572221, 646346817996871, 646350977542471],
  [646360840425583, 667202458082023, 667359811764223, 667362993697297, 667363927074847, 667367925413887, 667376835756031, 720769586211967, 791156733315127, 827329595533303, 827430614838367, 919959871772167, 919959975102463, 919959991329541, 919960381325311, 919960509284863, 949752603472927, 949754186420593, 949756331569663, 949861311364417],
  [949872685775647, 949875573260287, 949882993671811, 949883052130807, 980524006948351, 980639038019551, 980643246768127, 980655863700511, 980655872350207, 980658677868607, 980754960234877, 980756872896511, 980767870986061, 980768104821181, 980768113209727, 980775587545087, 980776531220671, 980794302729343, 980907094834231, 1012798744168711],
  [1012805254500733, 1012816736882233, 1056089780551807, 1056089843769937, 1056089846054911, 1056098163425791, 1090292650926463, 1090298188111357, 1090305466818493, 1090306504392961, 1090423731327103, 1090424017057783, 1090437534973957, 1090437536563327, 1090453133852647, 1090456691661823, 1125623972102143, 1125761394137983, 1125762467889151, 1125771056644111],
  [1125888901005823, 1125891048464383, 1125895544770687, 1126063846727647, 1126063879958791, 1162531201267783, 1162535776730623, 1162671466123423, 1162672993217503, 1292534606154733, 1292701955850751, 1334411279915767, 1334590737714271, 1334719264282951, 1334727854149693, 1334738396021791, 1334745081474943, 1334745081479167, 1334753671511551, 1378334264258047],
  [1378343214374911, 1378343371001983, 1441539273869311, 1582293102379537, 1602730001996953, 1654659921703807, 1654861112574463, 1654861215565303, 1654880167579081, 1708694983311871, 1839695253116701, 1839696162948151, 1839905358513217, 1899494344687231, 1899505098166471, 1899520170395647, 1899765987343621, 1899766104261631, 1961040532178911, 1961048013896701],
  [1961281817577703, 1961283679843351, 1961283688231807, 1961285441744833, 1961289282750463, 1961509920469753, 1961524985856031, 1961525002600447, 1961551175090173, 1961558672678911, 2111921857674751, 2112178652192767, 2112180214103551, 2180590136718823, 2180595336305401, 2180595701022847, 2180595835224031, 2180597906670583, 2180610765244063, 2180611973046271],
  [2180858433288697, 2180859838890241, 2180863999606783, 2180875069947913, 2180908351647001, 2251262971462033, 2251498562136583, 2251507154100223, 2251507724455903, 2251507756457983, 2251507758006271, 2251512050876383, 2251542112239631, 2251542113026081, 2251764313236103, 2252113186723327, 2252127684843367, 2252128873982017, 2325346532456503, 2325357897480703],
  [2325376196328721, 2325376196632351, 2325390759429631, 2503977604389361, 2585071677926911, 2585366910533503, 2585366910599167, 2585383390158847, 2585383574288887, 2585386004062207, 2585387276959231, 2669113386530743, 2669135654551423, 2669507343024127, 2756686428749821, 3309294241878343, 3309316687008973, 3309318426429943, 3309698054088967, 3309722225606143],
  [3416516580739831, 3416972775994321, 3417389967052927, 3679812523234801, 3679840233519103, 3799011370893121, 3799016200492543, 3799025854694431, 3799032506185087, 3799444339594207, 3799475175784447, 3799493292724351, 3799496690251783, 3799504155312127, 3799547108698111, 3799559988478333, 3923071400580853, 3923147279554297, 3923603788998637, 3923603857056391],
  [3923628832117447, 3923629040176177, 3923630873928223, 4050726518776543, 4051189442797831, 4051221052625023, 4051267380548551, 4051282167873007, 4091314801383037, 4223827600697311, 4223841635769277, 4223843455399927, 4224357044404351, 4224390581972983, 4360691570122561, 4361171949905383, 4361189573838871, 4361191670447071, 4361195561713663, 4361196847127293],
  [4361213546848513, 4361694989254663, 4361777913132007, 4362398171888671, 4502483005075423, 4502997128466943, 4503032691679231, 4503034571829631, 4503097109854207, 4503556677762943, 4503615733090303, 4503633986322433, 4503668346847231, 4503708028335127, 4503737066323951, 4503805788946447, 4504227174889921, 4504257747964033, 4650113716940287, 4650154178348311],
  [4650156412763647, 4650161381195647, 4650693064913023, 4650699170250751, 4650782324136001, 4802633728916641, 4802663805972511, 5170143355853821, 5170733821198303, 5170759760214823, 5170772008124383, 5170774542731911, 5170807821582847, 5170807823403007, 5337585313502503, 5337619664656183, 5338286585836447, 5338878494113663, 5338909042606081, 5338909043654623],
  [5338912764088831, 5338919226834943, 5339700169051537, 5953734082477303, 6329195035458313, 6329285575578583, 6410920687386751, 6410966886852223, 6410971076509567, 6618601810031527, 6618611627893063, 6618639686815231, 6834779875676287, 6834779934105853, 7359620982132511, 7359621435067903, 7359625074778111, 7359680467036423, 7598022741786241, 7598069843609863],
  [7598080649092861, 7598890490918911, 7598950344261631, 7598981754639871, 7598988548678431, 7598988733179391, 7844169576861823, 7845089856177733, 7845089861721823, 7845134752021471, 7845149715399967, 7845202082456071, 7845246909604087, 7845246945246751, 7845265681572607, 7846032666951967, 7846053244043263, 7846055114588671, 7846092524240863, 7846234697566207],
  [7846324423943167, 7847258080353247, 8447753977282687, 8448781147705351, 8448815456344513, 8721383139753631, 8722341207411703, 8722391660232703, 8722435416161407, 8722443734547967, 8722447892185087, 8722560187764223, 8723387867218183, 8723431543734367, 8723433741535441, 8723438839796767, 8723439343112257, 8723454258384967, 8723589103607743, 8724727614287617],
  [8724796189675261, 9004966010142721, 9004991776817143, 9006005265563623, 9006022441107463, 9006069680463871, 9006073438618111, 9006168453152887, 9006185631776791, 9006194219712511, 9006219986206753, 9006228573126913, 9007104631439743, 9007110671179903, 9007110939611647, 9007156300922887, 9007265817264193, 9007284617013247, 9007310923464703, 9007336691597311],
  [9007474134745087, 9008445804493063, 9008453063874631, 9008458785032191, 9008511677210887, 9300285677041663, 9300464681362171, 9301371720598807, 9301385487910903, 9301387220336767, 9301440460477471]
].flatten
def prodBlock0 : List Nat := [
  [1, 4802663805972511, 4802633728916641, 4650782324136001, 4650699170250751, 4650693064913023, 4650161381195647, 4650156412763647, 4650154178348311, 4650113716940287, 4504257747964033, 4504227174889921, 4503805788946447, 4503737066323951, 4503708028335127, 4503668346847231, 4503633986322433, 4503615733090303, 4503556677762943, 4503097109854207],
  [4503034571829631, 4503032691679231, 4502997128466943, 4502483005075423, 4362398171888671, 4361777913132007, 4361694989254663, 4361213546848513, 4361196847127293, 4361195561713663, 4361191670447071, 4361189573838871]
].flatten

def prodBlock1 : List Nat := [
  [4361171949905383, 4360691570122561, 4224390581972983, 4224357044404351, 4223843455399927, 4223841635769277, 4223827600697311, 4091314801383037, 4051282167873007, 4051267380548551, 4051221052625023, 4051189442797831, 4050726518776543, 3923630873928223, 3923629040176177, 3923628832117447, 3923603857056391, 3923603788998637, 3923147279554297, 3923071400580853],
  [3799559988478333, 3799547108698111, 3799504155312127, 3799496690251783, 3799493292724351, 3799475175784447, 3799444339594207, 3799032506185087, 3799025854694431, 3799016200492543, 3799011370893121, 3679840233519103]
].flatten

def prodBlock2 : List Nat := [
  [3679812523234801, 3417389967052927, 3416972775994321, 3416516580739831, 3309722225606143, 3309698054088967, 3309318426429943, 3309316687008973, 3309294241878343, 2756686428749821, 2669507343024127, 2669135654551423, 2669113386530743, 2585387276959231, 2585386004062207, 2585383574288887, 2585383390158847, 2585366910599167, 2585366910533503, 2585071677926911],
  [2503977604389361, 2325390759429631, 2325376196632351, 2325376196328721, 2325357897480703, 2325346532456503, 2252128873982017, 2252127684843367, 2252113186723327, 2251764313236103, 2251542113026081, 2251542112239631]
].flatten

def prodBlock3 : List Nat := [
  [2251512050876383, 2251507758006271, 2251507756457983, 2251507724455903, 2251507154100223, 2251498562136583, 2251262971462033, 2180908351647001, 2180875069947913, 2180863999606783, 2180859838890241, 2180858433288697, 2180611973046271, 2180610765244063, 2180597906670583, 2180595835224031, 2180595701022847, 2180595336305401, 2180590136718823, 2112180214103551],
  [2112178652192767, 2111921857674751, 1961558672678911, 1961551175090173, 1961525002600447, 1961524985856031, 1961509920469753, 1961289282750463, 1961285441744833, 1961283688231807, 1961283679843351, 1961281817577703]
].flatten

def prodBlock4 : List Nat := [
  [1961048013896701, 1961040532178911, 1899766104261631, 1899765987343621, 1899520170395647, 1899505098166471, 1899494344687231, 1839905358513217, 1839696162948151, 1839695253116701, 1708694983311871, 1654880167579081, 1654861215565303, 1654861112574463, 1654659921703807, 1602730001996953, 1582293102379537, 1441539273869311, 1378343371001983, 1378343214374911],
  [1378334264258047, 1334753671511551, 1334745081479167, 1334745081474943, 1334738396021791, 1334727854149693, 1334719264282951, 1334590737714271, 1334411279915767, 1292701955850751, 1292534606154733, 1162672993217503]
].flatten

def prodBlock5 : List Nat := [
  [1162671466123423, 1162535776730623, 1162531201267783, 1126063879958791, 1126063846727647, 1125895544770687, 1125891048464383, 1125888901005823, 1125771056644111, 1125762467889151, 1125761394137983, 1125623972102143, 1090456691661823, 1090453133852647, 1090437536563327, 1090437534973957, 1090424017057783, 1090423731327103, 1090306504392961, 1090305466818493],
  [1090298188111357, 1090292650926463, 1056098163425791, 1056089846054911, 1056089843769937, 1056089780551807, 1012816736882233, 1012805254500733, 1012798744168711, 980907094834231, 980794302729343, 980776531220671]
].flatten

def prodBlock6 : List Nat := [
  [980775587545087, 980768113209727, 980768104821181, 980767870986061, 980756872896511, 980754960234877, 980658677868607, 980655872350207, 980655863700511, 980643246768127, 980639038019551, 980524006948351, 949883052130807, 949882993671811, 949875573260287, 949872685775647, 949861311364417, 949756331569663, 949754186420593, 949752603472927],
  [919960509284863, 919960381325311, 919959991329541, 919959975102463, 919959871772167, 827430614838367, 827329595533303, 791156733315127, 720769586211967, 667376835756031, 667367925413887, 667363927074847]
].flatten

def prodBlock7 : List Nat := [
  [667362993697297, 667359811764223, 667202458082023, 646360840425583, 646350977542471, 646346817996871, 646345893572221, 646340956090237, 646272078636097, 625985750387383, 581344048635577, 581270172649447, 581270106005503, 563031955861471, 562963503545857, 562956395855863, 562941229302271, 562889822830591, 562884454346623, 562879086460927],
  [562873718300671, 545222407964173, 545222270861287, 545219256000511, 545218466546527, 545152993230847, 545152733409247, 545086446234601, 528052980353551, 528048822746623, 528044922011911, 506410300213627]
].flatten

def prodBlock8 : List Nat := [
  [506398709578561, 490453604034103, 490384052410591, 490327931981311, 490327000574143, 490320454221823, 490318116357613, 490260133044727, 474944990613343, 474938019414007, 474937752018943, 474937718472703, 474934279029247, 474934277316607, 474932920343767, 474880042598911, 474879776227327, 474879742674943, 474877956096031, 474877325964421],
  [474877093210297, 474875850833143, 427168853671423, 427116709036477, 413720042025397, 413715482797087, 400685430428263, 383119965930271, 344583584710471, 333688417353721, 323175330357247, 323173409619967]
].flatten

def prodBlock9 : List Nat := [
  [323170843935871, 300166539849223, 290668316557063, 281516010428383, 281515960605421, 281476050427903, 281474439839743, 281473886192671, 281470677565471, 281470539154513, 281443837804543, 272617443736051, 272612176142401, 272609384140831, 272607480520831, 272605920116863, 272576735627263, 272576496631807, 272576496615391, 272574738333823],
  [272573767089853, 272543223117301, 245226773708557, 245193896886271, 245191092879871, 245190391382527, 245189156569087, 245163967959103, 245163967038961, 245159759504887, 245159058178807, 245159058038317]
].flatten

def prodBlock10 : List Nat := [
  [237471727816711, 237469008200191, 237468509586481, 237439636482967, 229989981557767, 229989967943041, 213586872913951, 206857653709591, 206857639100383, 200342732906941, 197787910423057, 166841024188543, 166840907614207, 161590210329697, 161587744735231, 161586625253887, 161585431912447, 161566746918391, 145335259234303, 145334175317761],
  [145316400158473, 140757168516127, 140738696310271, 140735307325567, 140719234778623, 140719232778493, 140702593908607, 136307161948417, 136306641993727, 136304040149503, 136304007839743, 136303748384767]
].flatten

def prodBlock11 : List Nat := [
  [136288248315871, 136288237823047, 136287239701471, 132011222632447, 132010223591101, 126585203711767, 122613464810257, 122596714608013, 122581984043773, 122581983519481, 122581516373527, 122580347416447, 122580230514487, 122579645920441, 118736249750527, 118735381516351, 118734927568183, 118733495437873, 118733343319543, 118719489024007],
  [114994080860767, 98894591664391, 86146450587661, 86145896177617, 83422104469471, 83420490962047, 83420448834847, 80793872212231, 80793352404991, 80792715956221, 80792715645457, 72667495208941]
].flatten

def prodBlock12 : List Nat := [
  [72667062076093, 72658771581181, 70379037102343, 70369817919487, 70369549481983, 70368993732391, 70368542818303, 70368206127103, 70367987107381, 70367653662847, 70360892341471, 70359915184837, 70359885832351, 70359751589887, 70359616389247, 70351498256383, 68153043836923, 68151869998087, 68151467974783, 68145001499671],
  [68144086413877, 68144026688761, 68143619850751, 66006102843391, 66005615378431, 61299643920583, 61299175726933, 61298357828293, 61298007075607, 61291225563643, 61290992021887, 61290115257247]
].flatten

def prodBlock13 : List Nat := [
  [59367252426751, 59359534317757, 57497499459583, 57497495389441, 50085680572813, 43073225293831, 41709988235263, 40396656313471, 40396357978111, 36333747604471, 36333586956817, 36333535232317, 36329385790591, 35189496253567, 35184094183423, 35184036545023, 34071807828481, 33003067599121, 33002807681281, 33002791440511],
  [30649354287367, 30649237372927, 30649003275661, 30645495748831, 29683626024991, 29683549738981, 29683383033727, 27570257275207, 20852622301183, 20198776296067, 20198326913671, 20198178988543]
].flatten

def prodBlock14 : List Nat := [
  [18166910517247, 18164692895263, 18164690747143, 17594636135863, 17594617665271, 17590290185983, 17590239853567, 17037967499521, 15324322285567, 15322528814311, 14842030956667, 14842030170223, 14841803700223, 14841775393777, 14841699891133, 14374260615367, 12928610635903, 12928601987071, 10427695949023, 10427623834591],
  [10427556104353, 10099234045951, 10098001212913, 9083557654021, 9082288003807, 8797374529543, 8797323032257, 8796160130047, 8796067856383, 8795010891703, 8794949820703, 8519000605183]
].flatten

def prodBlock15 : List Nat := [
  [8518015519231, 8250762347647, 7662309277663, 7662161135647, 7661373937207, 7661286293503, 7420885338343, 7420849945567, 7419997044157, 6674589778561, 6673698607231, 6464301676543, 6464301221887, 5213778052177, 5213747286343, 5049584525311, 5049577244671, 4890583666417, 4541698404343, 4541173227391],
  [4398689820673, 4398180729727, 4398113619967, 4398101036863, 4397534799583, 4259499997183, 4259466748423, 4259007759871, 4258976240671, 4125381427711, 3956270102527, 3956269874173]
].flatten

def prodBlock16 : List Nat := [
  [3337294889281, 3232150610497, 2606940764671, 2606874264703, 2270846231293, 2199329516983, 2199031119673, 2199006445567, 2198777885671, 2198771594143, 2198746432261, 2198478029821, 2129762718751, 2129733881983, 2129487104791, 1978134937087, 1915540342783, 1915306968823, 1855212027901, 1855211913727],
  [1854999912223, 1854993097207, 1854985561591, 1303452979327, 1303294487647, 1099515821983, 1099503239167, 1099500093463, 1099494588481, 1099376361463, 1099374264577, 1099239014911]
].flatten

def prodBlock17 : List Nat := [
  [1064887251871, 1064883451903, 1064745010183, 1031345356927, 957659420671, 927623412613, 927613313281, 927606013951, 834314167327, 808037652703, 567712300543, 567646652977, 549686607871, 532372030081, 515668616257, 478837701763, 478830393343, 449199206593, 325865498407, 325863244831],
  [274918075441, 274881314803, 274842779713, 274842779647, 274842255487, 274810540063, 266218004677, 266187984991, 266186015041, 239447164927, 231874874353, 141928988671]
].flatten

def prodBlock18 : List Nat := [
  [141911646973, 137437872127, 137423224633, 137422045183, 133110050911, 119723583487, 119721977887, 115951599613, 70955831677, 68719738873, 68718952447, 61816720351, 59860992511, 57975824383, 57975799807, 39449568337, 34360786951, 34360131583, 33277345663, 25251178423],
  [25251176647, 17180131327, 16636772863, 16636749061, 15454180087, 8589017071, 8588877823, 7482723967, 7482616927, 7246974463, 5091590143, 4295032831]
].flatten

def prodBlock19 : List Nat := [
  [4159764463, 4159700983, 4159668223, 3741361951, 3156397303, 2147483647, 2147477503, 2147205121, 2079874297, 2079833983, 1272750343, 1108813087, 1073758207, 1073733343, 1039917313, 636452863, 616408327, 554410111, 536866807, 519962623],
  [452936191, 277205023, 259979263, 233803903, 116917561, 116916223, 67108351, 56616991, 3799472904591841, 33554167, 3923071367026687, 3923026471551241]
].flatten

def prodBlock20 : List Nat := [
  [2251764816548617, 1899735971051497, 28308493, 3309759957145573, 3309722080381939, 1899736284525043, 1602741693404563, 949867901640331, 17325313, 4802663788647199, 4504222104984319, 4050725800096639, 2025633339521593, 2025610158252799, 1162673185988863, 980907090193183, 581336445729271, 490453501783309, 16777183, 4650719399390209],
  [4361719671556129, 3922570866745249, 1961547316810663, 1961524868939809, 1125889085555233, 949873618916353, 562944400171561, 474936767515219, 290669946733279, 16248823, 4504255353437929, 4224357028157449]
].flatten

def prodBlock21 : List Nat := [
  [3799038236556169, 1899772754280703, 1899751013355529, 1090431717220873, 919959465551593, 545215720495441, 459979692153739, 281515944356599, 272609477005609, 16248703, 4504222088835169, 4224325830645889, 3799010180087809, 1899758724173383, 1899736983408769, 1090423664218753, 919952671512673, 545211693995401, 459976295134579, 281513865319039],
  [272607463743649, 264022299026569, 14154247, 3923628365182681, 3679810703379961, 3309318192626041, 1654880037031567, 1654861098649081, 949868175816697, 801370875010777, 474933967597249, 400685402119771]
].flatten

def prodBlock22 : List Nat := [
  [245226759554311, 237468392146201, 229989854201281, 229988155691641, 8662657, 4802664628924927, 4650693003726199, 4504257855869311, 3923630865519487, 2401332032926111, 2252111182481791, 2025363016950271, 1012816728219577, 1012805137584511, 581336626548607, 490453573405087, 290668239641719, 245226765045901, 150083243936641, 145334981755231],
  [140757980302711, 140756940783871, 122613386854279, 7077127, 4504257740964601, 4362400014036529, 3923630765631097, 3799474575223489, 3679841518224121, 3205486946603257, 1961815152808921, 1839906261617401]
].flatten

def prodBlock23 : List Nat := [
  [1654659914626681, 827440427727247, 827430958531321, 474934322787577, 400685635664857, 237467101238209, 200342800139611, 122613440415751, 118734254793241, 114994983971521, 114994134716281, 100171403608369, 61306723746439, 4194271, 4650662575224577, 4503632908632097, 4503528622277953, 4361695028313823, 2669455786147873, 2585383570094617],
  [2325346250674081, 2251764879462697, 2180864150732833, 1899737130761761, 1162672989023233, 1090423483402273, 980636930039713, 490383935493031, 490378323558433, 281470610457121, 237467003458561, 140735269577257]
].flatten

def prodBlock24 : List Nat := [
  [118733491243603, 72667057881823, 70368052118593, 68151967093033, 68151463780513, 59366747718937, 36333531038047, 29683388539417, 2096893, 4503043427008771, 4503030543698179, 4502459387789053, 4361273854259221, 4361189320114819, 2668821284984299, 2325062400438691, 2251556067950851, 2251503930803299, 2180595334208509, 1334573553254659],
  [1292542306028011, 1162538680885123, 1125752249530651, 1090305984430339, 949758728354563, 581269272293539, 545148696729859, 490261767573379, 245163615237973, 245160809595139, 140719031453443, 118719772108963]
].flatten

def prodBlock25 : List Nat := [
  [70359497903131, 59359880812249, 36329327552509, 35179957592419, 34072043206939, 34071791579779, 29679941454571, 18164664824701, 14839978066411, 8794937500003, 2031103, 4361760477872641, 4361747998775809, 4361194762878463, 4224438924259591, 4224357042373249, 2585087039918329, 2252113587444961, 2180913515512321, 2180863014167329],
  [2112179174186239, 1292701319397889, 1251988802194681, 1126064039682433, 1090431782298121, 1056097643463169, 919960056348673, 563031953830369, 528044661017089, 474879808795009, 237471608899783, 237468891283969]
].flatten

def prodBlock26 : List Nat := [
  [136303973041153, 114994940271073, 68151969256201, 57497465057779, 35189495210239, 34076186722849, 33003033141769, 33002789409409, 28748733544441, 17594748620671, 14374373881081, 8518996410913, 4259005662979, 1769281, 3799502014447807, 3799491143985343, 3799009223688001, 3679882076070457, 3679810749276223, 2251852999613383],
  [1961801927380447, 1899779994239167, 1899736002836383, 1839905943461953, 1126063957901503, 1090599541202887, 980907275600191, 949868241155767, 919959989584063, 801371396948671, 490453580298463, 459976370419903]
].flatten

def prodBlock27 : List Nat := [
  [413664803303743, 206860019243641, 206857651945663, 118733530365631, 100171366453471, 59366750143927, 50085678803533, 30653347109953, 29683551115423, 28748733806263, 28748521492543, 25042840286407, 15326674439617, 12521426335687, 7420843989151, 3709992943933, 3593591946943, 1048573, 4503655460700163, 4361816702261299],
  [4361750138847259, 4361715787595779, 3923091125045923, 3309712989198619, 2251793370185731, 2251786927753219, 2251501315342333, 2180900031228181, 2180857759056259, 1334571645410539, 1162671465074851, 1125913864388611]
].flatten

def prodBlock28 : List Nat := [
  [1125887792669539, 1090429216644349, 667367287914499, 646349128667371, 581339473321603, 562944038416411, 545218767486979, 474936660605443, 290669702582179, 272607235741699, 245160459980419, 122596597690453, 122595194699779, 70368004933123, 59367048103843, 35183993553691, 29683521430489, 18166855428349, 17592101109859, 17038077079579],
  [17037951250819, 14841761239531, 9083428238461, 7420884289771, 4397999325283, 2198745383689, 2129759766019, 1855220286013, 1048447, 4503114286563457, 4361292571938961, 4361226016523401]
].flatten

def prodBlock29 : List Nat := [
  [4361191669399681, 3922619713440097, 3309315283138441, 2251522787246209, 2251516345587841, 2251230767497087, 2180637967066759, 2180595699974401, 1334411278867321, 1162531754625889, 1125778570854529, 1125752502268321, 1090298187062911, 667287094853761, 646271461218169, 581269617647617, 562876393198729, 545153252196481, 474879590645377, 290634774749281],
  [272574478354561, 245131000688641, 122581866077767, 122580463255681, 70359549280897, 59359914362977, 35179765728649, 29679954560371, 18164672438911, 17589987184801, 17036029727881, 17035903914241]
].flatten

def prodBlock30 : List Nat := [
  [14839977804409, 9082336743679, 7419992571769, 4397470847137, 2198481175171, 2129503847041, 1854997356607, 1099373216131, 524287, 4503109993103377, 4503036987187201, 3923094900486529, 3923038780806049, 3799494500282881, 2669454521303041, 2251829877866497, 2180910431012881, 2180877149274121, 2180859973632001, 1961547433203937],
  [1654858072797961, 1125897758834689, 1125894537615361, 1125751731273727, 1090451055551239, 1090429919445121, 667286459080441, 581336286943969, 562957469073409, 562944433201441, 545215128280831, 333683962183681]
].flatten

def prodBlock31 : List Nat := [
  [323174872537849, 290670013865857, 281472287641609, 272609643724801, 237468556770817, 145334989893601, 136303747860481, 122580346892161, 61298357304007, 61297655808001, 35184036020737, 29683552360417, 17592013553929, 14841774869491, 9083436376831, 8796058943521, 8519046664201, 8518983749761, 7420887696889, 4541718450559],
  [3710445683449, 2199001759777, 1099373740291, 1064880898561, 927611027647, 549753192451, 549687132289, 524221, 4502543117976691, 4502470121250883, 3922601040704707, 3922544928088867]
].flatten

def prodBlock32 : List Nat := [
  [3799016199968323, 2669118476353603, 2251546405699651, 2180635886558323, 2180602609009243, 2180585435529283, 1961300503315171, 1654649750575963, 1125756024913987, 1125752804100163, 1125610015735741, 1090313783847637, 1090292650402243, 667202457557803, 581263105280227, 562886601031747, 562873566800803, 545146493738173, 333641956294723, 323134189588267],
  [290633422798531, 281436854432347, 272575326191683, 237438662982211, 145316694362083, 136286589229123, 122564915834563, 61290640744981, 61289939337283, 35179606869571, 29679815639011, 17589798978907]
].flatten

def prodBlock33 : List Nat := [
  [14839906508953, 9082292906173, 8794951649443, 8517974241883, 8517911335363, 7419953516587, 4541146715197, 3709978593067, 2198724937891, 1099235345353, 1064746845763, 927494255101, 549683986633, 549617934787, 274842255427, 262147, 4503719886979069, 4361280095716861, 4361273856093967, 4051266947266789],
  [2251585058111437, 2251548554665981, 1961573639777149, 1961545579562269, 1899772614552061, 1334745081217021, 1125929971548157, 1090469774682061, 1090453133590501, 1090444545654781, 980786811368797, 827440083789541]
].flatten

def prodBlock34 : List Nat := [
  [562956395610109, 562954784978941, 562883380854787, 545232807335659, 545222239141501, 333647684166421, 290672024317789, 281482492690429, 281475974667421, 272611203851011, 166844208676861, 161589593698069, 145336947368317, 140738022854629, 136306641731581, 118735863662077, 72668465164381, 68152783857661, 61290991759741, 30649587863467],
  [30649237110781, 17592252889597, 14841974339677, 8796124216549, 7420986514471, 4541778827011, 4398088191901, 4259580202981, 4259548745341, 3710493388309, 2270889544579, 1855247611669]
].flatten

def prodBlock35 : List Nat := [
  [1099515559837, 549694209271, 532447558141, 463811706307, 274880266231, 274847235709, 137440264189, 137422962487, 262111, 4503101402251297, 4360681171893793, 4360674933127771, 4050710596783657, 2251275853496881, 2251239355064353, 1961304261714337, 1961276205352897, 1899511723471393, 1334561783971873, 1125775350366241],
  [1090320023161393, 1090303384355113, 1090294797598753, 980652122338561, 827326453486633, 562879086198817, 562877475788833, 562806081470431, 545157931860967, 545147365118113, 333601865154073, 290632107046657]
].flatten

def prodBlock36 : List Nat := [
  [281443837394977, 281437320267073, 272573766827743, 166821296373793, 161567402998297, 145316988604321, 140718695649577, 136287923077153, 118719557959201, 72658485783553, 68143424604193, 61282574819233, 30645378831271, 30645028126753, 17589836988961, 14839936128001, 8794916266537, 7419967408723, 4541155115743, 4397484213313],
  [4258995245353, 4258963792033, 3709983835417, 2270577688927, 1854992835097, 1099364566081, 549618721123, 532374438433, 463748012191, 274842517603, 274809491617, 137421389857]
].flatten

def prodBlock37 : List Nat := [
  [137404090531, 68711612317, 155383, 3923603856901009, 3923603580940801, 2669500345983241, 2585071677771529, 2585067979345363, 2401316864458321, 1334587239543193, 1334565602771209, 1162688098164361, 1162671465968041, 1126056632984329, 791146551189769, 667375086379273, 646356681554329, 646346817841489, 646341727494409, 581344044032233],
  [490450482132049, 333682451521801, 333681496848649, 333639173316343, 323177107890751, 323170843780489, 197763766546369, 172290703897321, 166843771478281, 166839908035369, 161585471845879, 98893955211529]
].flatten

def prodBlock38 : List Nat := [
  [95779375074241, 86145906277513, 83419975072081, 80793352249609, 70378584166153, 43072948088809, 40396357822729, 36329151859849, 18167001380863, 18166793478409, 10427496903433, 8797317912553, 5213747130961, 4398658567819, 2692059109879, 2606889026089, 2524790864209, 2524772218249, 2199329361601, 1346029632631],
  [1099665224641, 651718410793, 325821525019, 315598877449, 274916189623, 162930418459, 162910840201, 81465286921, 81455031643, 40733187301, 40727593513, 131071]
].flatten

def prodBlock39 : List Nat := [
  [4503702706454521, 4503616806715393, 4361694973395073, 3309697207081033, 3309696974298937, 2251816993161217, 2180598455926273, 2180595336174331, 2025594838183177, 1125771056513041, 1125752805138433, 980768113078657, 980754083238817, 949868189839873, 667359811633153, 562954248192001, 545224487929873, 545216167542793, 545211873656833, 490384052279521],
  [413712150901513, 281472829095937, 281472023795713, 281436322414591, 272611203982087, 272605919985793, 166820660207353, 145333240126177, 140738561949697, 140735303000353, 136303002132223, 83420513206273]
].flatten

def prodBlock40 : List Nat := [
  [80793255828217, 72667087658881, 70367669260297, 68152020959233, 59366799490561, 36333539569633, 34075741980673, 30644911370113, 15324501637831, 15324326264833, 8795958673921, 7420845627361, 4397978222857, 3710422486003, 2270846100223, 2199002152993, 2129749479433, 2129733750913, 1855211308537, 1135423115647],
  [927606113017, 549747294241, 274841862403, 266218701313, 231901429951, 137437511683, 137420996737, 68718821377, 68710170691, 34359869437, 34355150881, 20366205193]
].flatten

def prodBlock41 : List Nat := [
  [126943, 4361861377920793, 4361778183540769, 4224326090498209, 3205460342550889, 3205460117100121, 2180897411043361, 2111921857547809, 2111918836050523, 1961799982784041, 1090315594043953, 1090297917485089, 949879428542881, 949865840564161, 919952679256609, 646341727522849, 545224352665633, 528052980226609, 528044921884969, 528040763232289],
  [474939710145793, 400682542834729, 272608016601121, 272607236663329, 272572659675103, 264025482884071, 264020365303969, 161566746791449, 140756059703041, 136306088071201, 136302931760449, 132010223464159]
].flatten

def prodBlock42 : List Nat := [
  [80793235787809, 78248722254361, 70378482720673, 68151483081001, 66005615251489, 57497078894113, 35189237234689, 33002547583009, 29679768858529, 14841865946023, 14841696096289, 8518935400993, 7187130688513, 4259466621481, 3593565026899, 2199327208159, 2129745941569, 2062674338089, 2062659104929, 1796782576921],
  [1099663667551, 898391732761, 532433343553, 266185888099, 257834308129, 224597837983, 133109002339, 133093007521, 66554564641, 66546186403, 33277726621, 33273156673]
].flatten

def prodBlock43 : List Nat := [
  [19724784169, 16638545953, 4361744905941091, 4361145918286783, 2585347185814999, 19423, 4650782284377121, 4503705684558319, 2756686746956833, 2756349919156579, 2669455790322721, 2669171292046759, 2669148383589409, 2585396518844353, 2325391162068001, 2325359976499201, 2252127919283299, 1378175118662371, 1334743488130279, 1334728213378081],
  [1200666159377473, 1162680057541153, 1126064436991009, 1126063959651361, 766228965809551, 667389564949273, 667376835736609, 646345884812449, 490453638509929, 490453604014681, 333689690764321, 323136039318049]
].flatten

def prodBlock44 : List Nat := [
  [323135577011803, 300166539829801, 166824478570033, 166821773956129, 145336947611041, 145334868573121, 140757984994849, 98893955347489, 83422422676513, 80795105164849, 80793872192809, 80793235895329, 72668473174273, 61306704816169, 41710574875681, 41710455540769, 41705165065183, 40397398470631, 40396615451809, 24720629912089],
  [21536476588801, 20855605654561, 20855122721089, 20198313970399, 12361823958049, 11972498935321, 10768307585953, 10427563992361, 10099234026529, 8797379637793, 5384153161729, 5049577225249]
].flatten

def prodBlock45 : List Nat := [
  [4541173207969, 2270889787303, 2270863799329, 1303445501473, 1099671816193, 651722585641, 549835859539, 336509554399, 325863225409, 315600889129, 315598558369, 274917939481, 168254786911, 137459037721, 81465325633, 40727952739, 39450113569, 34364744863, 20366433379, 20363986081],
  [10183226401, 10181944483, 5091681181, 2669502251342947, 2669166200385001, 5090981953, 2669135655192511, 2668799650383613, 1334585646033091, 3018004009, 3164597517729157, 3164217249224023]
].flatten

def prodBlock46 : List Nat := [
  [1582300267866583, 1582101079601989, 791160696947323, 791052048802999, 2545792033, 4504221473938273, 2669448789418909, 2669128019622751, 1334725667605471, 1334557645331293, 667371744074851, 667280095561663, 395572803463639, 2465613889, 4362363807143809, 2585376152430397, 2585065485080383, 1292689309022143, 1292526578505469, 646353284159683],
  [646264522059679, 383114482914487, 323170478045119, 8191, 4650131453747713, 4649593734534607, 4502483005071361, 4360659298393471, 4223841635761087, 3922159615140733, 3922099751872513, 3679390701203263]
].flatten

def prodBlock47 : List Nat := [
  [2669164297451737, 2669145838410721, 2251853955937231, 2251552849551373, 2251237208629183, 2251237208088577, 2251232914694017, 2250973133656033, 2180591676309307, 2180345785061281, 2180329649200831, 1961311727917057, 1899287095825423, 1162540346204161, 1162398300355843, 1125753610592257, 1125633632968903, 1125623972093953, 1090304427012001, 980655872342017],
  [980642720872417, 949759552430083, 581199217266307, 562883381108743, 562876939493377, 506340756395041, 490321389657601, 474879977521153, 474879776219137, 323131414248367, 281449205915641, 281443837796353]
].flatten

def prodBlock48 : List Nat := [
  [272574738325633, 206832402462793, 206832387915577, 140722455699457, 136271806520833, 136271611558651, 126585189092617, 70352638828561, 70351498248193, 61290992013697, 61290115249057, 59359967826433, 41705214861313, 35180613918721, 34072630716433, 34072110751753, 34071842414593, 30645495740641, 25854050308873, 17590038552577],
  [17589988227073, 17587757146111, 17036250366727, 17035920154753, 10425098059513, 9082287995617, 8795153473537, 8794949812513, 8517962710783, 5213185400833, 5049000606457, 4541173219201]
].flatten

def prodBlock49 : List Nat := [
  [4397476016137, 4259013844993, 3710000340481, 2270586343393, 2129490143233, 1915087769473, 957671742151, 957660782593, 549684503041, 463749773281, 274842181897, 231874866163, 141911638783, 137421905953, 133094109193, 133093126273, 115937437177, 70955823487, 57968747257, 34355273761],
  [17175650563, 16636764673, 14492180671, 8588861443, 8587829377, 4294434817, 4503028399366141, 4502487300579199, 4293894211, 4502461534510903, 4501920503840317, 2251232914202557]
].flatten

def prodBlock50 : List Nat := [
  [2147246077, 4502545268138761, 4361277948732931, 3799081686360637, 2251544260698121, 2251273707692419, 1125773203972099, 1125631485731017, 2146951201, 4501926944718493, 4360679025204703, 3798559967856481, 2251235061686173, 2250964545834847, 1125618604318687, 1125476905539421, 562816816488547, 1272742153, 2668804111430629, 2585070405184759],
  [2251838509201993, 1334563057597669, 1334402692086391, 667282165169911, 667198164187813, 333645537182491, 333599718464983, 1073602561, 4502980087128031, 2251229694942973, 2180597382454783, 1899504612728641]
].flatten

def prodBlock51 : List Nat := [
  [1125750658195453, 1125615384272767, 562875865899007, 562805008129981, 281441690558467, 281403040866271, 166819586735863, 1039790113, 4361161517042623, 2180328609418909, 2111920817884639, 1839680890918753, 1090295838158749, 1090164824604511, 545148438974431, 545079812826973, 272577858752611, 272540426308543, 161565707128279, 136286329901023],
  [159093793, 4503705525483949, 2756349760082209, 2669145679325119, 2585086882855639, 2585067791600479, 2251852842288871, 1378174959588001, 1125926977972711, 667282482259903, 333602660885149, 323135880243679]
].flatten

def prodBlock52 : List Nat := [
  [281481625172833, 166821455807389, 166801409989471, 83410807450591, 83400307260253, 41705960553571, 41700233177023, 24720470837719, 20852582542303, 20195843364799, 3967, 4361779265806561, 4361729349775489, 4361716870767721, 4361695032504127, 4361226025923721, 4361217707576959, 4360681172151937, 4224407728172257, 4224392653699201],
  [4223843455395961, 4091347030929409, 3799034921801857, 3679882077835771, 3679842013785727, 3679813057343617, 3309724301786209, 3205485368272801, 2252114696254081, 2251854272359759, 2180606773424257, 2111919843331327]
].flatten

def prodBlock53 : List Nat := [
  [2045657400691519, 1899549162893821, 1899520170391681, 1781973252554431, 1292708432180569, 1292699492244577, 1090600005274447, 1090454175823501, 1090301307121471, 1090301306859649, 1090299227516929, 1090173412429921, 1056086824553659, 1055967736459297, 1055959921667647, 949886903265409, 919847626558351, 563032298057857, 562963503541891, 545216038727809],
  [545157932119111, 545153253240961, 528047571963937, 474943455692929, 474937086277729, 459979995664771, 281481784262659, 272611204109191, 272608084357249, 245226929632417, 237468557291137, 229990095327361]
].flatten

def prodBlock54 : List Nat := [
  [229989997834369, 156496437592879, 136309241834617, 136306641989761, 132011230245121, 100171424804041, 100171417758649, 68153580974209, 65998077947521, 65997983524987, 61306732405129, 34072630720657, 34072078323841, 29683965977089, 29683541349409, 28748747694721, 20198338097281, 17038395240577, 16501785624721, 16501533799561],
  [16501403840641, 14841982859617, 12521428101001, 8519067627649, 8519043254401, 8517962715007, 8250861336199, 8250701410561, 5049000610681, 4398661516129, 4259598807169, 4259500171681]
].flatten

def prodBlock55 : List Nat := [
  [4125351980671, 2524808507521, 2445291833209, 2199344910337, 2129750623369, 2062691725441, 1796797869697, 1099672326241, 1031337736321, 927500083201, 463811964487, 463806656641, 266218828417, 224599603297, 133109380489, 112299791731, 68729516671, 66555084961, 64459080841, 64458604801],
  [56149897849, 34364760319, 28074962809, 16638673057, 8318374531, 8057385601, 7018737727, 4159689091, 4159189249, 4361213548391677, 2079846529, 4361215627734397]
].flatten

def prodBlock56 : List Nat := [
  [4224382524591487, 3679832946675649, 2180870914453117, 2180608853790463, 2079584707, 4360666615015351, 4223850737141821, 3679369709985667, 2180596374973111, 2180334347300029, 1090299227278909, 1039937149, 4361778225873379, 2180636928178057, 2112219463145347, 1839941038919869, 1090450016138377, 1090318984057603, 545225528037763, 545156892185929],
  [1039794337, 4361179233643327, 2180337466694941, 2111929397263711, 1839688364361697, 1090300267331101, 1090169253244639, 545150653562719, 545082027136477, 272578966061539, 616404361, 4362371946150847]
].flatten

def prodBlock57 : List Nat := [
  [2585366935615831, 1292533989750373, 1251980746840183, 1090592524234441, 646344970026853, 646267303077367, 323172793215607, 323132110527781, 161588554023067, 161566363466071, 519958657, 4504223499771649, 3679813450338439, 2180847516254047, 1090297668152701, 1056089588108671, 919952972615617, 545214608846461, 545149094055679, 272607564402559],
  [272573247131197, 136305602056579, 136286883544927, 80792736000631, 503582881, 4362365769174817, 3563920003862887, 2112163073874751, 1055959418088733, 1022828700347743, 890979623278561, 528043412278813]
].flatten

def prodBlock58 : List Nat := [
  [527979960835807, 264021957930847, 263988721460701, 132012741505507, 131994612521791, 78248218798423, 66005111795551, 77051041, 4362398094837631, 2585383497237847, 2181198854791213, 1334933402300833, 1292699415197503, 1251988727174743, 1251979481049823, 1090599465921127, 667466739675937, 545300002639207, 323172946786111, 161567788515613],
  [156498600528223, 136324942871521, 80793641214493, 80783932783327, 40396859132767, 40391773764061, 20198699245027, 20195925407551, 11972421903703, 10099156994911, 9781090297663, 32493697]
].flatten

def prodBlock59 : List Nat := [
  [3799083801113017, 3799040324546431, 2180598423563647, 1839695350605727, 1090298935585399, 919847594068621, 562963471052161, 545152700915551, 527984331168631, 527980431924991, 459923813281159, 281481751772929, 229962020368519, 136287371009887, 68135805783421, 65998045457791, 57490480721857, 34072013344381, 34067919138559, 17036022919039],
  [17033878335037, 8518125187459, 8516955414367, 5048968120951, 4258981359487, 4124847378271, 631125076831, 223, 4650134773163809, 4504327114022941, 4504226901748633, 4504193914445089]
].flatten

def prodBlock60 : List Nat := [
  [4051221045346081, 4050726515643649, 4050726036612889, 3923603858297449, 3923599739355433, 3922634711474209, 3922623487345441, 3799466752393183, 3417323869681441, 3416923925591353, 3309772903336741, 3309772727959729, 3309722225149729, 3309715912812271, 3309699075722659, 3205460117226841, 2883080171806369, 2883078243116833, 2325376196632129, 2325360115113793],
  [2325345011270719, 2252129192247073, 2251854270479599, 2025633356846683, 2025350224848961, 1961814520088089, 1961803036193311, 1961543709000481, 1961523131973409, 1961287428849769, 1961273810016769, 1899737134955809]
].flatten

def prodBlock61 : List Nat := [
  [1899517460788513, 1839920003525281, 1708694968918849, 1708661933249281, 1708486387997161, 1708466843451169, 1654857430450489, 1654849537861441, 1654659340847011, 1488433520619103, 1488234789412513, 1441539273869089, 1441539172480801, 1162672505635471, 1162665644854489, 1126057349144353, 1126055725561633, 1090600157610991, 1012798744168489, 1012681629708193],
  [980907830010079, 980794302729121, 980779337252641, 980776531220449, 980650260307009, 949868499371809, 949861084898329, 949758730451233, 949751701669633, 919960058379553, 882248232863521, 882248181940579]
].flatten

def prodBlock62 : List Nat := [
  [744216760309663, 720769586140831, 581347790521633, 581332961028769, 506398709578339, 490450482287209, 490383939687079, 490378437361441, 490327468504633, 490326065493889, 490320454394203, 490260600650083, 474937086281473, 474930655682209, 474875624368393, 441124090970401, 427165496440609, 427113454047529, 413712282221923, 413712256761121],
  [413664980425729, 413663460677161, 413661780234793, 290670014389921, 290634670745281, 245192028302209, 245189222334241, 245188520842249, 245187293231263, 245160928606249, 245160461000671, 245130300325153]
].flatten

def prodBlock63 : List Nat := [
  [237469857167233, 237469009774369, 237438137270809, 229990014594721, 213558050809633, 206860021012699, 206857768861663, 206856141111073, 186052059313921, 180192396552769, 126599843021089, 126585203613871, 122580113555233, 118718962708063, 114994101425311, 106780807493149, 106779177715489, 100171423070239, 72668006144761, 72667503597313],
  [61306730823343, 61298533201069, 61289939875999, 61289939861281, 61289822973601, 61282750434049, 59366615042971, 59359920652993, 59359481354143, 53396717778721, 51708096980719, 31650164473633]
].flatten

def prodBlock64 : List Nat := [
  [31646297274979, 30648645484321, 30645379093159, 30645116075809, 29683541353153, 26698359117601, 26698001068801, 25857206713699, 15823150463971, 15324501768679, 15324326395681, 13785128638273, 13349001329953, 12928608837409, 12928603356961, 8797253739151, 7662455490073, 7662309343009, 7420848082849, 5631012788329],
  [5631012392281, 3831169285921, 3710000348449, 3709995040603, 3446282159401, 1915350806833, 1915319754529, 1668647444641, 1668623574721, 1616075305249, 1135424601889, 957792321313]
].flatten

def prodBlock65 : List Nat := [
  [927627475249, 927613319209, 927606013729, 834323715073, 703876598569, 478888853281, 478887483169, 478826741983, 463811968231, 463802978209, 283823326489, 247265318401, 239448080161, 239442535489, 231901560799, 141928988449, 137459056921, 123633454753, 119721297961, 115951664929],
  [101004770593, 61816720129, 57975375649, 52138270369, 26072616103, 26072317729, 14965162273, 12625588993, 7482579241, 6312793939, 3863544799, 3741311809]
].flatten

def prodBlock66 : List Nat := [
  [3623487529, 3623460769, 3156397081, 1931772511, 1578199321, 935322433, 467607139, 4050720255908323, 3309315108809653, 1961271062500669, 452935969, 3923628942409633, 3205485375481063, 1899736199633599, 949758262844317, 394549663, 3417848400034591, 2792278072858201, 1654848209580673, 827328426497059],
  [801371004168289, 233831779, 4051208760521827, 3923038547498557, 3799491188746117, 3799463128932637, 3309712756415413, 2025604497176803, 1654857196618933, 980753849538109, 490320220562647, 474936427822237]
].flatten

def prodBlock67 : List Nat := [
  [413714123780899, 233803681, 4050721953877153, 3922567142210623, 3799034629317463, 3799006572875743, 3309315050383207, 2025361093840417, 1654658343504487, 980635998911551, 490261302063133, 474879357890143, 413664410523361, 245160227197213, 116916001, 3923019022526167, 3309715795896493, 2025606312033313, 1961521144405183, 1899747406116823],
  [1899733376196703, 1654857956406247, 1012803214474657, 827429387409127, 490377392430271, 245160344084893, 237468440379103, 206857259165281, 122594961916573, 122580230500447, 116901283, 3922525172296261]
].flatten

def prodBlock68 : List Nat := [
  [3309299151496519, 2025351318076579, 1961274217825789, 1899508255939909, 1899494227785949, 1654649634198901, 1012675717488931, 827325226253941, 490315661149693, 245129482013719, 237438546605149, 206831218887523, 122579529019159, 122564799457501, 61289822960221, 58458781, 3923072394380131, 3309760277747971, 1961535700290427, 1654879992727033],
  [1012816678423453, 980773666793923, 949886385264763, 949879370211043, 827440025592907, 506408368441117, 413720217402187, 245191969843651, 122581808667433, 118735805465443, 103430010506461, 61298299369513]
].flatten

def prodBlock69 : List Nat := [
  [61290933563107, 30649178914147, 30645320634601, 58450753, 3922533648538303, 3309305756544223, 1961266327437751, 1654652732145229, 1012677590810689, 980638979568799, 949755939713719, 949748925623359, 827326395297991, 506338824630721, 413663402226631, 245158298236063, 122564974810429, 118719499770559, 103415806718593, 61289881425469],
  [61282516630591, 30644969938111, 30641112188413, 15322689546691, 34650409, 4051241307932449, 4051194945685207, 2325331809465559, 1961801894499319, 1162665610204303, 980900860623637, 600329181503017]
].flatten

def prodBlock70 : List Nat := [
  [581336252817847, 563028362718607, 563024204669527, 490450447637023, 300164608076713, 245225345094943, 145333205606839, 72658200079237, 70378549671127, 61306310285929, 36333483316357, 36329117364823, 18166758983383, 18164472056389, 9083500768123, 9082253353399, 29228833, 3417363865236313, 3417324757057759, 1961498784284383],
  [1654848574901503, 980749143697111, 827424214378669, 506398680349729, 490377480117439, 474934133913559, 474930626453599, 413712121803751, 253199354789281, 206856163202791, 122593646615743, 61289735315869]
].flatten

def prodBlock71 : List Nat := [
  [59366770392799, 51714018879073, 30648565105309, 30644882272351, 15324297167071, 15322368064093, 7662250884451, 7661198646463, 4541663758039, 28308289, 3309736105963129, 3309698229472447, 1899722594421439, 1602730143538399, 949861056590263, 801365000998477, 490449967419457, 474933344969887, 459976377393847, 459972980399167],
  [400682514653383, 245224997863873, 200341356405703, 118732635612319, 59359453046077, 57497050712767, 50085317870209, 29683307521597, 29679740677183, 14841667914943, 14839799567869, 7420933036483]
].flatten

def prodBlock72 : List Nat := [
  [7419913938079, 4398626869687, 3710395747519, 4331329, 4802634279302623, 4650800060967103, 4650692366802847, 4504224015398977, 2756686742644927, 2669867262576583, 2401332591667519, 2325346770296503, 2252129187915967, 1961815659227839, 1200666155065567, 1126055721230527, 1012681625377087, 506408422568569, 506402627250367, 290668346828479],
  [245226815011039, 145334136597943, 122613396677197, 75041630630977, 72667499266207, 70378998275767, 70378478516287, 61306700504263, 37520817481153, 30653365411783, 18166767616159, 9082333460797]
].flatten

def prodBlock73 : List Nat := [
  [8797375325887, 7663338104449, 4541714643517, 4541168896063, 2270859487423, 2270573619709, 1135444903363, 1135288975519, 673014894007, 567711623359, 549831897247, 1826593, 3922578597224671, 3922567374637279, 3922069843582753, 3799083831780121, 3799010194509919, 2324796867271399, 2025350223022591, 1961319224598751],
  [1961273808190399, 1899505684504609, 1162540344385759, 1125927135239911, 1012681627881823, 980637151598551, 949760087433439, 827330075927263, 506340754576639, 474876301940959, 427064572592479, 213560798499673]
].flatten

def prodBlock74 : List Nat := [
  [213558354518239, 122579644178143, 103416199441663, 61289806563031, 51708095154349, 31646295448609, 30645085027519, 29679986350039, 29679767158879, 25854048490471, 15823148637601, 12927030638311, 7661226048703, 3830170075549, 3709998522079, 3231756289633, 1915316101789, 1915085951071, 957658964191, 957538409053],
  [478835875171, 478770117823, 283821500119, 239413371103, 231873195199, 35477915839, 4650125906933569, 4503673070350177, 884641, 4504229395693663, 3799562138648671, 3679898194312783]
].flatten

def prodBlock75 : List Nat := [
  [3679842037302103, 3679813056462943, 3309762177694591, 2792278466523223, 1899752080965727, 1899746645731423, 1899505685446561, 1839942077972377, 1839906414555103, 1125927136181863, 980901518096767, 949890533998687, 949868538284863, 919953491689633, 563032297177183, 545300078805607, 490453915005151, 474934389011287, 459980254773343, 400685924942431],
  [245226928751743, 229988315199583, 206832518553823, 103430068080601, 103428884430943, 59366798736991, 50085711535231, 29683391849047, 25042853556013, 15326682217633, 14841783946303, 14374375027543]
].flatten

def prodBlock76 : List Nat := [
  [14374268870623, 12521427220327, 7663341551137, 6260716706407, 3710424091711, 1854997520413, 1796796989023, 1565178513121, 927610667293, 927499202527, 463805775967, 463747389661, 231905984227, 231874137151, 137458172503, 115950780511, 112298982463, 17182382143, 4504309931641021, 4503691365883873],
  [2669850084525769, 2252112009865153, 2181183136378849, 7246094431, 3799033110945697, 3798554868713251, 1899541916803357, 1899281057403841, 1125919890972073, 949752843165601, 919840965354433, 140740892133313]
].flatten
def multipliers : List Nat := [
  [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 131074, 262144, 262148],
  [524288, 524296, 1048576, 1048592, 2097152, 2097184, 4194304, 4194368, 8388608, 8388736, 16777216, 16777472, 33554432, 33554944, 67108864, 67109888, 134217728, 134219776, 268435456, 268439552],
  [536870912, 536879104, 1073741824, 1073758208, 2147483648, 2147516416, 4294967296, 4295032832, 8589934592, 8590065664, 8590196738, 17179869184, 17180131328, 17180393476, 34359738368, 34360262656, 34360786952, 68719476736, 68720525312, 68721573904],
  [137438953472, 137441050624, 137443147808, 274877906944, 274882101248, 274886295616, 549755813888, 549764202496, 549772591232, 1099511627776, 1099528404992, 1099545182464, 2199023255552, 2199056809984, 2199090364928, 4398046511104, 4398113619968, 4398180729856, 8796093022208, 8796227239936],
  [8796361459712, 17592186044416, 17592454479872, 17592722919424, 35184372088832, 35184908959744, 35185445838848, 70368744177664, 70369817919488, 70370891677696, 140737488355328, 140739635838976, 140741783355392, 281474976710656, 281479271677952, 281483566710784, 562949953421312, 562958543355904, 562967133421568, 562975723618306],
  [1125899906842624, 1125917086711808, 1125934266843136, 1125951447236612, 2251799813685248, 2251834173423616, 2251868533686272, 2251902894473224, 4503599627370496, 4503668346847232, 4503737067372544, 4503805788946448, 9007199254740992, 9007336693694464, 9007474134745088, 9007611577892896]
].flatten

def parents : List Nat := nodes.filter (fun q => !(q ∈ ([3,5,7,19,31,607] : List Nat)))
def cap : Nat := 10000000000000001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in

theorem table_nodes : marks table = nodes := by decide +kernel

def testRow (d : Nat) : List Nat → Bool
  | [] => true
  | u::us => if cap < u*d then true else allowed table (u*d-1) && testRow d us
set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in

theorem testRow_sound {d us} (h : testRow d us = true) (sort : List.Pairwise (· ≤ ·) us) :
    ∀ u ∈ us, u*d ≤ cap → allowed table (u*d-1) = true := by
  induction us with
  | nil => simp
  | cons a us ih =>
    simp only [testRow] at h
    intro u hu hbound
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [if_neg (Nat.not_lt.mpr hbound),Bool.and_eq_true] at h
      exact h.1
    · have ha := (Nat.mul_le_mul_right d ((List.pairwise_cons.mp sort).1 u hu)).trans hbound
      rw [if_neg (Nat.not_lt.mpr ha),Bool.and_eq_true] at h
      exact ih h.2 (List.pairwise_cons.mp sort).2 u hu hbound
set_option maxRecDepth 100000 in

theorem verified0 : prodBlock0.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified1 : prodBlock1.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified2 : prodBlock2.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified3 : prodBlock3.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified4 : prodBlock4.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified5 : prodBlock5.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified6 : prodBlock6.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified7 : prodBlock7.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified8 : prodBlock8.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified9 : prodBlock9.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified10 : prodBlock10.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified11 : prodBlock11.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified12 : prodBlock12.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified13 : prodBlock13.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified14 : prodBlock14.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified15 : prodBlock15.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified16 : prodBlock16.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified17 : prodBlock17.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified18 : prodBlock18.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified19 : prodBlock19.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified20 : prodBlock20.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified21 : prodBlock21.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified22 : prodBlock22.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified23 : prodBlock23.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified24 : prodBlock24.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified25 : prodBlock25.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified26 : prodBlock26.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified27 : prodBlock27.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified28 : prodBlock28.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified29 : prodBlock29.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified30 : prodBlock30.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified31 : prodBlock31.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified32 : prodBlock32.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified33 : prodBlock33.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified34 : prodBlock34.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified35 : prodBlock35.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified36 : prodBlock36.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified37 : prodBlock37.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified38 : prodBlock38.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified39 : prodBlock39.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified40 : prodBlock40.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified41 : prodBlock41.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified42 : prodBlock42.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified43 : prodBlock43.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified44 : prodBlock44.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified45 : prodBlock45.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified46 : prodBlock46.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified47 : prodBlock47.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified48 : prodBlock48.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified49 : prodBlock49.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified50 : prodBlock50.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified51 : prodBlock51.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified52 : prodBlock52.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified53 : prodBlock53.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified54 : prodBlock54.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified55 : prodBlock55.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified56 : prodBlock56.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified57 : prodBlock57.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified58 : prodBlock58.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified59 : prodBlock59.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified60 : prodBlock60.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified61 : prodBlock61.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified62 : prodBlock62.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified63 : prodBlock63.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified64 : prodBlock64.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified65 : prodBlock65.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified66 : prodBlock66.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified67 : prodBlock67.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified68 : prodBlock68.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified69 : prodBlock69.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified70 : prodBlock70.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified71 : prodBlock71.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified72 : prodBlock72.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified73 : prodBlock73.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified74 : prodBlock74.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified75 : prodBlock75.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in

theorem verified76 : prodBlock76.all (fun d => testRow d multipliers) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in

def blocks := [prodBlock0, prodBlock1, prodBlock2, prodBlock3, prodBlock4, prodBlock5, prodBlock6, prodBlock7, prodBlock8, prodBlock9, prodBlock10, prodBlock11, prodBlock12, prodBlock13, prodBlock14, prodBlock15, prodBlock16, prodBlock17, prodBlock18, prodBlock19, prodBlock20, prodBlock21, prodBlock22, prodBlock23, prodBlock24, prodBlock25, prodBlock26, prodBlock27, prodBlock28, prodBlock29, prodBlock30, prodBlock31, prodBlock32, prodBlock33, prodBlock34, prodBlock35, prodBlock36, prodBlock37, prodBlock38, prodBlock39, prodBlock40, prodBlock41, prodBlock42, prodBlock43, prodBlock44, prodBlock45, prodBlock46, prodBlock47, prodBlock48, prodBlock49, prodBlock50, prodBlock51, prodBlock52, prodBlock53, prodBlock54, prodBlock55, prodBlock56, prodBlock57, prodBlock58, prodBlock59, prodBlock60, prodBlock61, prodBlock62, prodBlock63, prodBlock64, prodBlock65, prodBlock66, prodBlock67, prodBlock68, prodBlock69, prodBlock70, prodBlock71, prodBlock72, prodBlock73, prodBlock74, prodBlock75, prodBlock76]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in

theorem table_products : products parents (cap/2) = blocks.flatten := by
  rw [←collect_one]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in

theorem table_closed : (products parents (cap/2)).all (fun d => testRow d multipliers) = true := by
  rw [table_products]
  simp only [blocks,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,verified0, verified1, verified2, verified3, verified4, verified5, verified6, verified7, verified8, verified9, verified10, verified11, verified12, verified13, verified14, verified15, verified16, verified17, verified18, verified19, verified20, verified21, verified22, verified23, verified24, verified25, verified26, verified27, verified28, verified29, verified30, verified31, verified32, verified33, verified34, verified35, verified36, verified37, verified38, verified39, verified40, verified41, verified42, verified43, verified44, verified45, verified46, verified47, verified48, verified49, verified50, verified51, verified52, verified53, verified54, verified55, verified56, verified57, verified58, verified59, verified60, verified61, verified62, verified63, verified64, verified65, verified66, verified67, verified68, verified69, verified70, verified71, verified72, verified73, verified74, verified75, verified76, Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in

theorem captures {q d j k : Nat} {ds : List Nat}
    (hq : Nat.Prime q) (floor : 41348 ≤ q) (class3 : q%3 ≠ 2)
    (hz : q ≠ 65537) (hp : q ≠ 2478250459649) (hr : q ≠ 9113387193240421672340993)
    (hs : ds.Sublist parents) (prod : ds.prod = d) (size : d ≤ cap/2)
    (jpos : 1 ≤ j) (jh : j ≤ 53) (kh : k < 4) (smallq : q+1 ≤ cap)
    (factor : q+1 = 2^j * 65537^k * d) : q ∈ nodes := by
  have sorted : parents.Pairwise (· ≤ ·) := List.isChain_iff_pairwise.mp (by decide +kernel)
  have pos : ∀ q ∈ parents, 0 < q := by decide +kernel
  have hd := small_product hs pos sorted (prod ▸ size)
  rw [prod] at hd
  have hm : 2^j * 65537^k ∈ multipliers := by
    have lookup : (List.range 4).all (fun b => (List.range 53).all (fun a =>
        decide (cap < 2^(a+1)*65537^b ∨ 2^(a+1)*65537^b ∈ multipliers))) = true := by decide +kernel
    have entry := List.all_eq_true.mp (List.all_eq_true.mp lookup k (List.mem_range.mpr kh)) (j-1) (List.mem_range.mpr (by omega))
    simp only [show j-1+1 = j by omega,decide_eq_true_eq] at entry
    have dp : 0 < d := by
      by_contra! zero
      have dz : d = 0 := by omega
      simp [dz] at factor
    have le := Nat.le_mul_of_pos_right (2^j*65537^k) dp
    exact entry.resolve_left (Nat.not_lt.mpr (le.trans (factor ▸ smallq)))
  have st : multipliers.Pairwise (· ≤ ·) := List.isChain_iff_pairwise.mp (by decide +kernel)
  have yes := testRow_sound (List.all_eq_true.mp table_closed d hd) st _ hm (factor ▸ smallq)
  rw [←factor,Nat.add_sub_cancel] at yes
  rw [←table_nodes]
  exact prime_allowed hq floor class3 hz hp hr yes



end CodeWhale44.LowClosure

namespace CodeWhale44.LowSearch

structure Row where
  prime : Nat
  key : Nat
  children : Nat
  weight : Nat
  deriving Inhabited

/-- A choice of rows. Every selected row has all its children present, and
no child can be claimed by two selected suppliers. Seed rows start present. -/
inductive Attains : List Row → Nat → Nat → Nat → Prop where
  | nil (seen spent : Nat) : Attains [] seen spent 0
  | skip {r rs seen spent value} (tail : Attains rs seen spent value) :
      Attains (r::rs) seen spent value
  | take {r rs seen spent value} (includes : r.children &&& seen = r.children)
      (available : r.children &&& spent = 0)
      (tail : Attains rs (seen ||| r.key) (spent ||| r.children) value) :
      Attains (r::rs) seen spent (r.weight + value)

def weightSum : List Row → Nat
  | [] => 0
  | r::rs => r.weight + weightSum rs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in

theorem attains_le_sum {rs seen spent v} (h : Attains rs seen spent v) : v ≤ weightSum rs := by
  induction h with
  | nil => simp [weightSum]
  | skip h ih => simp only [weightSum]; omega
  | take _ _ h ih => simp only [weightSum]; omega

/-- Early termination uses only the remaining weight and the requested interval. -/
def search (lo hi : Nat) : List Row → Nat → Nat → Nat → Nat → Bool
  | [], _, value, _, _ => decide (lo ≤ value ∧ value ≤ hi)
  | r::rs, capacity, value, seen, spent =>
      if hi < value ∨ value + capacity < lo then false else
        search lo hi rs (capacity-r.weight) value seen spent ||
          (decide (r.children &&& seen = r.children ∧ r.children &&& spent = 0) &&
           search lo hi rs (capacity-r.weight) (value+r.weight) (seen ||| r.key) (spent ||| r.children))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in

theorem search_complete {rs seen spent v} (h : Attains rs seen spent v) (lo hi : Nat) :
    ∀ value, lo ≤ value + v → value + v ≤ hi →
      search lo hi rs (weightSum rs) value seen spent = true := by
  induction h with
  | nil seen spent =>
    intro value h1 h2
    simpa only [search, decide_eq_true_eq, Nat.add_zero] using And.intro h1 h2
  | @skip r rs seen spent v h ih =>
    intro value h1 h2
    have bound := attains_le_sum h
    have cut : ¬ (hi < value ∨ value + weightSum (r::rs) < lo) := by simp only [weightSum]; omega
    rw [search, if_neg cut, weightSum, Nat.add_sub_cancel_left]
    simp [ih value h1 h2]
  | @take r rs seen spent v includes available h ih =>
    intro value h1 h2
    have bound := attains_le_sum h
    have cut : ¬ (hi < value ∨ value + weightSum (r::rs) < lo) := by simp only [weightSum]; omega
    rw [search, if_neg cut, weightSum, Nat.add_sub_cancel_left]
    have found := ih (value+r.weight) (by omega) (by omega)
    simp [includes,available,found]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in

theorem both_reject {lo hi : Nat} {r : Row} {rs : List Row} {c v seen spent : Nat}
    (no : search lo hi rs (c-r.weight) v seen spent = false)
    (yes : search lo hi rs (c-r.weight) (v+r.weight) (seen ||| r.key) (spent ||| r.children) = false) :
    search lo hi (r::rs) c v seen spent = false := by simp [search,no,yes]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in

theorem unavailable_reject {lo hi : Nat} {r : Row} {rs : List Row} {c v seen spent : Nat}
    (no : search lo hi rs (c-r.weight) v seen spent = false)
    (unavailable : ¬ (r.children &&& seen = r.children ∧ r.children &&& spent = 0)) :
    search lo hi (r::rs) c v seen spent = false := by simp [search,no,unavailable]

def weight (p : Nat) : Nat :=
  10^26 * ((12*p^3-6*p^2) + 4*p-3) / (12*p^4)

def vertex (id p : Nat) (children : List Nat) : Row :=
  ⟨p, 2^id, children.foldl (fun m i => m ||| 2^i) 0, weight p⟩

def accumulate (choose : Nat → Bool) (mark : Row → Nat) : List Row → Nat → Nat
  | [], start => start
  | r::rs, start => accumulate choose mark rs (if choose r.prime then start ||| mark r else start)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in

theorem attains_chosen (rs : List Row) (choose : Nat → Bool) (seen spent : Nat)
    (consistent : ∀ pre r tail, rs = pre ++ r::tail → choose r.prime = true →
      (r.children &&& accumulate choose Row.key pre seen = r.children ∧
       r.children &&& accumulate choose Row.children pre spent = 0)) :
    Attains rs seen spent (((rs.filter (fun r => choose r.prime)).map Row.weight).sum) := by
  induction rs generalizing seen spent with
  | nil => simpa using Attains.nil seen spent
  | cons r rs ih =>
    cases sel : choose r.prime with
    | false =>
      simp only [List.filter_cons,sel,Bool.false_eq_true,if_false]
      apply Attains.skip
      apply ih
      intro pre a tail split picked
      have h := consistent (r::pre) a tail (by simp [split]) picked
      simpa [accumulate,sel] using h
    | true =>
      simp only [List.filter_cons,sel,if_true,List.map_cons,List.sum_cons]
      have head := consistent [] r rs rfl sel
      apply Attains.take head.1 head.2
      apply ih
      intro pre a tail split picked
      have h := consistent (r::pre) a tail (by simp [split]) picked
      simpa [accumulate,sel] using h

def rows0 : List Row := [
  vertex 10 126943 [7],
  vertex 11 131071 [],
  vertex 12 155383 [9],
  vertex 13 262111 [8],
  vertex 14 262147 [],
  vertex 15 524221 [13],
  vertex 16 524287 [],
  vertex 17 1048447 [8],
  vertex 18 1048573 [16],
  vertex 19 1769281 [5, 7],
  vertex 20 2031103 [7],
  vertex 21 2096893 [17],
  vertex 22 4194271 [11],
  vertex 23 7077127 [5, 7],
  vertex 24 8662657 [5, 9],
  vertex 25 14154247 [19],
  vertex 26 16248703 [10],
  vertex 27 16248823 [20],
  vertex 28 16777183 [16],
  vertex 29 17325313 [24],
  vertex 30 28308493 [25],
  vertex 31 33554167 [22],
  vertex 32 56616991 [19],
  vertex 33 67108351 [11]
]

def rows1 : List Row := [
  vertex 34 116916223 [5],
  vertex 35 116917561 [5, 14],
  vertex 36 233803903 [5, 8],
  vertex 37 259979263 [10],
  vertex 38 277205023 [24],
  vertex 39 452936191 [5, 7],
  vertex 40 519962623 [7],
  vertex 41 536866807 [33],
  vertex 42 554410111 [5, 9],
  vertex 43 616408327 [7, 9],
  vertex 44 636452863 [9],
  vertex 45 1039917313 [7, 11],
  vertex 46 1073733343 [31],
  vertex 47 1073758207 [],
  vertex 48 1108813087 [5, 12],
  vertex 49 1272750343 [8, 9],
  vertex 50 2079833983 [26],
  vertex 51 2079874297 [7, 14],
  vertex 52 2147205121 [8, 11],
  vertex 53 2147477503 [18],
  vertex 54 2147483647 [],
  vertex 55 3156397303 [5, 19],
  vertex 56 3741361951 [35],
  vertex 57 4159668223 [10]
]

def rows2 : List Row := [
  vertex 58 4159700983 [40],
  vertex 59 4159764463 [7],
  vertex 60 4295032831 [],
  vertex 61 5091590143 [12],
  vertex 62 7246974463 [25],
  vertex 63 7482616927 [5, 18],
  vertex 64 7482723967 [5, 14],
  vertex 65 8588877823 [17],
  vertex 66 8589017071 [8],
  vertex 67 15454180087 [5, 24],
  vertex 68 16636749061 [7, 21],
  vertex 69 16636772863 [7, 8],
  vertex 70 17180131327 [],
  vertex 71 25251176647 [5, 25],
  vertex 72 25251178423 [55],
  vertex 73 33277345663 [37],
  vertex 74 34360131583 [14],
  vertex 75 34360786951 [],
  vertex 76 39449568337 [10, 12],
  vertex 77 57975799807 [19],
  vertex 78 57975824383 [23],
  vertex 79 59860992511 [5, 16],
  vertex 80 61816720351 [5, 24],
  vertex 81 68718952447 [11]
]

def rows3 : List Row := [
  vertex 82 68719738873 [11, 14],
  vertex 83 70955831677 [5, 8, 9],
  vertex 84 115951599613 [77],
  vertex 85 119721977887 [5, 28],
  vertex 86 119723583487 [5, 14],
  vertex 87 133110050911 [7, 18],
  vertex 88 137422045183 [17],
  vertex 89 137423224633 [13, 14],
  vertex 90 137437872127 [22],
  vertex 91 141911646973 [8, 24],
  vertex 92 141928988671 [5, 9],
  vertex 93 231874874353 [8, 25],
  vertex 94 239447164927 [35],
  vertex 95 266186015041 [10, 17],
  vertex 96 266187984991 [7, 21],
  vertex 97 266218004677 [10, 18],
  vertex 98 274810540063 [8, 17],
  vertex 99 274842255487 [52],
  vertex 100 274842779647 [15],
  vertex 101 274842779713 [13, 16],
  vertex 102 274881314803 [18],
  vertex 103 274918075441 [9, 23],
  vertex 104 325863244831 [9, 16],
  vertex 105 325865498407 [12, 14]
]

def rows4 : List Row := [
  vertex 106 449199206593 [7, 32],
  vertex 107 478830393343 [36],
  vertex 108 478837701763 [5, 8],
  vertex 109 515668616257 [10, 20],
  vertex 110 532372030081 [95],
  vertex 111 549686607871 [13],
  vertex 112 567646652977 [5, 49],
  vertex 113 567712300543 [48],
  vertex 114 808037652703 [71],
  vertex 115 834314167327 [5, 34],
  vertex 116 927606013951 [5, 10],
  vertex 117 927613313281 [7, 34],
  vertex 118 927623412613 [14, 19],
  vertex 119 957659420671 [5, 21],
  vertex 120 1031345356927 [7, 20],
  vertex 121 1064745010183 [8, 26],
  vertex 122 1064883451903 [40],
  vertex 123 1064887251871 [10, 14],
  vertex 124 1099239014911 [8, 13],
  vertex 125 1099374264577 [16, 17],
  vertex 126 1099376361463 [88],
  vertex 127 1099494588481 [11, 22],
  vertex 128 1099500093463 [11, 18],
  vertex 129 1099503239167 [11]
]

def rows5 : List Row := [
  vertex 130 1099515821983 [11, 14],
  vertex 131 1303294487647 [9, 21],
  vertex 132 1303452979327 [9, 16],
  vertex 133 1854985561591 [5, 8, 10],
  vertex 134 1854993097207 [5, 7, 13],
  vertex 135 1854999912223 [8, 23],
  vertex 136 1855211913727 [5, 26],
  vertex 137 1855212027901 [116],
  vertex 138 1915306968823 [5, 8, 11],
  vertex 139 1915540342783 [5, 22],
  vertex 140 1978134937087 [5, 29],
  vertex 141 2129487104791 [10, 21],
  vertex 142 2129733881983 [10, 11],
  vertex 143 2129762718751 [7, 28],
  vertex 144 2198478029821 [124],
  vertex 145 2198746432261 [17, 18],
  vertex 146 2198771594143 [13, 14],
  vertex 147 2198777885671 [14, 17],
  vertex 148 2199006445567 [33],
  vertex 149 2199031119673 [14, 22],
  vertex 150 2199329516983 [12, 19],
  vertex 151 2270846231293 [11, 24],
  vertex 152 2606874264703 [11, 12],
  vertex 153 2606940764671 [9, 14]
]

def rows6 : List Row := [
  vertex 154 3232150610497 [5, 62],
  vertex 155 3337294889281 [5, 64],
  vertex 156 3956269874173 [140],
  vertex 157 3956270102527 [5, 24],
  vertex 158 4125381427711 [7, 20],
  vertex 159 4258976240671 [10, 17],
  vertex 160 4259007759871 [7, 21],
  vertex 161 4259466748423 [10, 22],
  vertex 162 4259499997183 [50],
  vertex 163 4397534799583 [14, 15],
  vertex 164 4398101036863 [18],
  vertex 165 4398113619967 [],
  vertex 166 4398180729727 [75],
  vertex 167 4398689820673 [7, 42],
  vertex 168 4541173227391 [5, 8, 9],
  vertex 169 4541698404343 [113],
  vertex 170 4890583666417 [7, 43],
  vertex 171 5049577244671 [9, 10],
  vertex 172 5049584525311 [7, 12],
  vertex 173 5213747286343 [12, 22],
  vertex 174 5213778052177 [12, 28],
  vertex 175 6464301221887 [5, 25],
  vertex 176 6464301676543 [55],
  vertex 177 6673698607231 [5, 36]
]

def rows7 : List Row := [
  vertex 178 6674589778561 [155],
  vertex 179 7419997044157 [5, 8, 20],
  vertex 180 7420849945567 [5, 45],
  vertex 181 7420885338343 [5, 7, 18],
  vertex 182 7661286293503 [36],
  vertex 183 7661373937207 [8, 35],
  vertex 184 7662161135647 [5, 46],
  vertex 185 7662309277663 [94],
  vertex 186 8250762347647 [7, 27],
  vertex 187 8518015519231 [68],
  vertex 188 8519000605183 [7, 22],
  vertex 189 8794949820703 [8, 31],
  vertex 190 8795010891703 [126],
  vertex 191 8796067856383 [18],
  vertex 192 8796160130047 [11],
  vertex 193 8797323032257 [7, 48],
  vertex 194 8797374529543 [9, 32],
  vertex 195 9082288003807 [5, 8, 12],
  vertex 196 9083557654021 [14, 29],
  vertex 197 10098001212913 [8, 43],
  vertex 198 10099234045951 [7, 9],
  vertex 199 10427556104353 [174],
  vertex 200 10427623834591 [104],
  vertex 201 10427695949023 [105]
]

def rows8 : List Row := [
  vertex 202 12928601987071 [5, 30],
  vertex 203 12928610635903 [5, 39],
  vertex 204 14374260615367 [10, 25],
  vertex 205 14841699891133 [180],
  vertex 206 14841775393777 [16, 25],
  vertex 207 14841803700223 [62],
  vertex 208 14842030170223 [25],
  vertex 209 14842030956667 [32],
  vertex 210 15322528814311 [5, 8, 18],
  vertex 211 15324322285567 [5, 31],
  vertex 212 17037967499521 [16, 26],
  vertex 213 17590239853567 [13],
  vertex 214 17590290185983 [17],
  vertex 215 17594617665271 [10, 29],
  vertex 216 17594636135863 [150],
  vertex 217 18164690747143 [8, 38],
  vertex 218 18164692895263 [112],
  vertex 219 18166910517247 [42],
  vertex 220 20198178988543 [76],
  vertex 221 20198326913671 [12, 27],
  vertex 222 20198776296067 [7, 9],
  vertex 223 20852622301183 [9, 15],
  vertex 224 27570257275207 [5, 67],
  vertex 225 29683383033727 [11, 19]
]

def rows9 : List Row := [
  vertex 226 29683549738981 [16, 30],
  vertex 227 29683626024991 [117],
  vertex 228 30645495748831 [8, 35],
  vertex 229 30649003275661 [11, 35],
  vertex 230 30649237372927 [5, 14],
  vertex 231 30649354287367 [5, 70],
  vertex 232 33002791440511 [10, 20],
  vertex 233 33002807681281 [7, 57],
  vertex 234 33003067599121 [7, 58],
  vertex 235 34071807828481 [17, 26],
  vertex 236 35184036545023 [11, 16],
  vertex 237 35184094183423 [46],
  vertex 238 35189496253567 [9, 25],
  vertex 239 36329385790591 [5, 49],
  vertex 240 36333535232317 [5, 9, 22],
  vertex 241 36333586956817 [12, 34],
  vertex 242 36333747604471 [16, 24],
  vertex 243 40396357978111 [10, 12],
  vertex 244 40396656313471 [12, 20],
  vertex 245 41709988235263 [11, 12],
  vertex 246 43073225293831 [9, 38],
  vertex 247 50085680572813 [19, 25],
  vertex 248 57497495389441 [7, 62],
  vertex 249 57497499459583 [7, 19]
]

def rows10 : List Row := [
  vertex 250 59359534317757 [5, 8, 26],
  vertex 251 59367252426751 [39],
  vertex 252 61290115257247 [5, 8, 18],
  vertex 253 61290992021887 [5, 8, 14],
  vertex 254 61291225563643 [36],
  vertex 255 61298007075607 [5, 11, 14],
  vertex 256 61298357828293 [5, 14, 16],
  vertex 257 61299175726933 [14, 35],
  vertex 258 61299643920583 [5, 75],
  vertex 259 66005615378431 [7, 10],
  vertex 260 66006102843391 [7, 20],
  vertex 261 68143619850751 [10, 17],
  vertex 262 68144026688761 [7, 8, 18],
  vertex 263 68144086413877 [21, 27],
  vertex 264 68145001499671 [7, 8, 14],
  vertex 265 68151467974783 [10, 22],
  vertex 266 68151869998087 [16, 26],
  vertex 267 68153043836923 [37],
  vertex 268 70351498256383 [8, 17],
  vertex 269 70359616389247 [8, 33],
  vertex 270 70359751589887 [15],
  vertex 271 70359885832351 [145],
  vertex 272 70359915184837 [21, 28],
  vertex 273 70360892341471 [147]
]

def rows11 : List Row := [
  vertex 274 70367653662847 [11, 22],
  vertex 275 70367987107381 [18, 31],
  vertex 276 70368206127103 [41],
  vertex 277 70368542818303 [53],
  vertex 278 70368993732391 [14, 31],
  vertex 279 70369549481983 [74],
  vertex 280 70369817919487 [],
  vertex 281 70379037102343 [9, 39],
  vertex 282 72658771581181 [239],
  vertex 283 72667062076093 [22, 24],
  vertex 284 72667495208941 [242],
  vertex 285 80792715645457 [12, 37],
  vertex 286 80792715956221 [243],
  vertex 287 80793352404991 [7, 12],
  vertex 288 80793872212231 [9, 40],
  vertex 289 83420448834847 [12, 28],
  vertex 290 83420490962047 [9, 31],
  vertex 291 83422104469471 [153],
  vertex 292 86145896177617 [12, 38],
  vertex 293 86146450587661 [246],
  vertex 294 98894591664391 [9, 44],
  vertex 295 114994080860767 [10, 30],
  vertex 296 118719489024007 [13, 32],
  vertex 297 118733343319543 [5, 10, 16]
]

def rows12 : List Row := [
  vertex 298 118733495437873 [22, 25],
  vertex 299 118734927568183 [10, 35],
  vertex 300 118735381516351 [5, 10],
  vertex 301 118736249750527 [19],
  vertex 302 122579645920441 [5, 15, 16],
  vertex 303 122580230514487 [210],
  vertex 304 122580347416447 [5, 8, 16],
  vertex 305 122581516373527 [5, 13, 14],
  vertex 306 122581983519481 [14, 36],
  vertex 307 122581984043773 [253],
  vertex 308 122596714608013 [16, 35],
  vertex 309 122613464810257 [7, 67],
  vertex 310 126585203711767 [5, 83],
  vertex 311 132010223591101 [7, 10, 11],
  vertex 312 132011222632447 [7, 26],
  vertex 313 136287239701471 [159],
  vertex 314 136288237823047 [17, 27],
  vertex 315 136288248315871 [160],
  vertex 316 136303748384767 [10, 16],
  vertex 317 136304007839743 [37],
  vertex 318 136304040149503 [7, 33],
  vertex 319 136306641993727 [7, 14],
  vertex 320 136307161948417 [7, 70],
  vertex 321 140702593908607 [124]
]

def rows13 : List Row := [
  vertex 322 140719232778493 [269],
  vertex 323 140719234778623 [15, 16],
  vertex 324 140735307325567 [127],
  vertex 325 140738696310271 [14, 18],
  vertex 326 140757168516127 [7, 48],
  vertex 327 145316400158473 [5, 12, 21],
  vertex 328 145334175317761 [11, 42],
  vertex 329 145335259234303 [29],
  vertex 330 161566746918391 [8, 9, 10],
  vertex 331 161585431912447 [10, 12],
  vertex 332 161586625253887 [12, 20],
  vertex 333 161587744735231 [7, 9],
  vertex 334 161590210329697 [9, 59],
  vertex 335 166840907614207 [12, 16],
  vertex 336 166841024188543 [9, 33],
  vertex 337 197787910423057 [12, 44],
  vertex 338 200342732906941 [19, 32],
  vertex 339 206857639100383 [175],
  vertex 340 206857653709591 [5, 84],
  vertex 341 213586872913951 [178],
  vertex 342 229989967943041 [23, 27],
  vertex 343 229989981557767 [7, 62],
  vertex 344 237439636482967 [17, 30],
  vertex 345 237468509586481 [23, 28]
]

def rows14 : List Row := [
  vertex 346 237469008200191 [7, 34],
  vertex 347 237471727816711 [7, 64],
  vertex 348 245159058038317 [5, 15, 18],
  vertex 349 245159058178807 [5, 11, 17],
  vertex 350 245159759504887 [5, 13, 16],
  vertex 351 245163967038961 [306],
  vertex 352 245163967959103 [5, 13],
  vertex 353 245189156569087 [5, 31],
  vertex 354 245190391382527 [5, 53],
  vertex 355 245191092879871 [5, 54],
  vertex 356 245193896886271 [35],
  vertex 357 245226773708557 [24, 25],
  vertex 358 272543223117301 [8, 68],
  vertex 359 272573767089853 [7, 11, 13],
  vertex 360 272574738333823 [8, 37],
  vertex 361 272576496615391 [187],
  vertex 362 272576496631807 [7, 21],
  vertex 363 272576735627263 [8, 27],
  vertex 364 272605920116863 [11, 26],
  vertex 365 272607480520831 [10, 28],
  vertex 366 272609384140831 [7, 53],
  vertex 367 272612176142401 [10, 47],
  vertex 368 272617443736051 [7, 14],
  vertex 369 281443837804543 [8, 14]
]

def rows15 : List Row := [
  vertex 370 281470539154513 [22, 31],
  vertex 371 281470677565471 [11, 33],
  vertex 372 281473886192671 [16, 28],
  vertex 373 281474439839743 [16],
  vertex 374 281476050427903 [11, 14],
  vertex 375 281515960605421 [24, 27],
  vertex 376 281516010428383 [5, 9, 20],
  vertex 377 290668316557063 [11, 38],
  vertex 378 300166539849223 [5, 9, 24],
  vertex 379 323170843935871 [12, 26],
  vertex 380 323173409619967 [7, 12],
  vertex 381 323175330357247 [9, 20],
  vertex 382 333688417353721 [14, 44],
  vertex 383 344583584710471 [12, 38],
  vertex 384 383119965930271 [9, 43],
  vertex 385 400685430428263 [19, 30],
  vertex 386 413715482797087 [5, 78],
  vertex 387 413720042025397 [5, 118],
  vertex 388 427116709036477 [5, 8, 34],
  vertex 389 427168853671423 [115],
  vertex 390 474875850833143 [5, 95],
  vertex 391 474877093210297 [5, 15, 20],
  vertex 392 474877325964421 [15, 39],
  vertex 393 474877956096031 [13, 32]
]

def rows16 : List Row := [
  vertex 394 474879742674943 [93],
  vertex 395 474879776227327 [8, 19],
  vertex 396 474880042598911 [7, 36],
  vertex 397 474932920343767 [5, 97],
  vertex 398 474934277316607 [5, 37],
  vertex 399 474934279029247 [5, 57],
  vertex 400 474937718472703 [25],
  vertex 401 474937752018943 [77],
  vertex 402 474938019414007 [251],
  vertex 403 474944990613343 [209],
  vertex 404 490260133044727 [5, 13, 17],
  vertex 405 490318116357613 [349],
  vertex 406 490320454221823 [5, 13],
  vertex 407 490327000574143 [5, 15],
  vertex 408 490327931981311 [8, 35],
  vertex 409 490384052410591 [11, 35],
  vertex 410 490453604034103 [5, 9, 25],
  vertex 411 506398709578561 [5, 11, 24],
  vertex 412 506410300213627 [5, 24],
  vertex 413 528044922011911 [10, 40],
  vertex 414 528048822746623 [120],
  vertex 415 528052980353551 [7, 10],
  vertex 416 545086446234601 [358],
  vertex 417 545152733409247 [7, 8, 16]
]

def rows17 : List Row := [
  vertex 418 545152993230847 [68],
  vertex 419 545218466546527 [18, 27],
  vertex 420 545219256000511 [7, 28],
  vertex 421 545222270861287 [14, 37],
  vertex 422 545222407964173 [11, 51],
  vertex 423 562873718300671 [11, 15],
  vertex 424 562879086460927 [13],
  vertex 425 562884454346623 [163],
  vertex 426 562889822830591 [8],
  vertex 427 562941229302271 [127],
  vertex 428 562956395855863 [279],
  vertex 429 562963503545857 [7, 8, 24],
  vertex 430 563031955861471 [20, 24],
  vertex 431 581270106005503 [8, 24],
  vertex 432 581270172649447 [282],
  vertex 433 581344048635577 [14, 48],
  vertex 434 625985750387383 [7, 10, 12],
  vertex 435 646272078636097 [9, 69],
  vertex 436 646340956090237 [9, 10, 11],
  vertex 437 646345893572221 [7, 9, 22],
  vertex 438 646346817996871 [12, 40],
  vertex 439 646350977542471 [9, 58],
  vertex 440 646360840425583 [43],
  vertex 441 667202458082023 [8, 9, 15]
]

def rows18 : List Row := [
  vertex 442 667359811764223 [11, 12],
  vertex 443 667362993697297 [12, 53],
  vertex 444 667363927074847 [9, 46],
  vertex 445 667367925413887 [104],
  vertex 446 667376835756031 [9, 14],
  vertex 447 720769586211967 [5, 71],
  vertex 448 791156733315127 [294],
  vertex 449 827329595533303 [5, 8, 32],
  vertex 450 827430614838367 [5, 84],
  vertex 451 919959871772167 [23, 27],
  vertex 452 919959975102463 [106],
  vertex 453 919959991329541 [7, 84],
  vertex 454 919960381325311 [7, 23],
  vertex 455 919960509284863 [7, 39],
  vertex 456 949752603472927 [10, 36],
  vertex 457 949754186420593 [391],
  vertex 458 949756331569663 [13, 23],
  vertex 459 949861311364417 [5, 142],
  vertex 460 949872685775647 [18, 30],
  vertex 461 949875573260287 [5, 20],
  vertex 462 949882993671811 [5, 26],
  vertex 463 949883052130807 [300],
  vertex 464 980524006948351 [5, 8, 17],
  vertex 465 980639038019551 [5, 13, 16]
]

def rows19 : List Row := [
  vertex 466 980643246768127 [5, 21],
  vertex 467 980655863700511 [8, 56],
  vertex 468 980655872350207 [5, 8, 14],
  vertex 469 980658677868607 [5, 17],
  vertex 470 980754960234877 [5, 11, 28],
  vertex 471 980756872896511 [5, 41],
  vertex 472 980767870986061 [22, 35],
  vertex 473 980768104821181 [409],
  vertex 474 980768113209727 [5, 11, 14],
  vertex 475 980775587545087 [35],
  vertex 476 980776531220671 [5, 18],
  vertex 477 980794302729343 [5, 75],
  vertex 478 980907094834231 [24, 25],
  vertex 479 1012798744168711 [5, 113],
  vertex 480 1012805254500733 [5, 9, 34],
  vertex 481 1012816736882233 [5, 14, 24],
  vertex 482 1056089780551807 [7, 50],
  vertex 483 1056089843769937 [10, 58],
  vertex 484 1056089846054911 [7, 10],
  vertex 485 1056098163425791 [7, 40],
  vertex 486 1090292650926463 [15, 26],
  vertex 487 1090298188111357 [7, 11, 17],
  vertex 488 1090305466818493 [417],
  vertex 489 1090306504392961 [17, 40]
]

def rows20 : List Row := [
  vertex 490 1090423731327103 [10, 33],
  vertex 491 1090424017057783 [11, 45],
  vertex 492 1090437534973957 [18, 40],
  vertex 493 1090437536563327 [7, 53],
  vertex 494 1090453133852647 [14, 40],
  vertex 495 1090456691661823 [27],
  vertex 496 1125623972102143 [8, 17],
  vertex 497 1125761394137983 [190],
  vertex 498 1125762467889151 [8],
  vertex 499 1125771056644111 [8, 11],
  vertex 500 1125888901005823 [16, 22],
  vertex 501 1125891048464383 [90],
  vertex 502 1125895544770687 [16, 28],
  vertex 503 1126063846727647 [20, 29],
  vertex 504 1126063879958791 [9, 62],
  vertex 505 1162531201267783 [327],
  vertex 506 1162535776730623 [13, 24],
  vertex 507 1162671466123423 [5, 12, 18],
  vertex 508 1162672993217503 [22, 24],
  vertex 509 1292534606154733 [7, 12, 17],
  vertex 510 1292701955850751 [7, 44],
  vertex 511 1334411279915767 [8, 9, 17],
  vertex 512 1334590737714271 [8, 9, 14],
  vertex 513 1334719264282951 [12, 46]
]

def rows21 : List Row := [
  vertex 514 1334727854149693 [444],
  vertex 515 1334738396021791 [9, 54],
  vertex 516 1334745081474943 [201],
  vertex 517 1334745081479167 [12, 14],
  vertex 518 1334753671511551 [153],
  vertex 519 1378334264258047 [12, 29],
  vertex 520 1378343214374911 [9, 24],
  vertex 521 1378343371001983 [9, 42],
  vertex 522 1441539273869311 [5, 55],
  vertex 523 1582293102379537 [12, 61],
  vertex 524 1602730001996953 [5, 10, 30],
  vertex 525 1654659921703807 [5, 8, 23],
  vertex 526 1654861112574463 [154],
  vertex 527 1654861215565303 [19, 34],
  vertex 528 1654880167579081 [14, 55],
  vertex 529 1708694983311871 [155],
  vertex 530 1839695253116701 [7, 93],
  vertex 531 1839696162948151 [7, 8, 23],
  vertex 532 1839905358513217 [10, 62],
  vertex 533 1899494344687231 [5, 10, 15],
  vertex 534 1899505098166471 [5, 121],
  vertex 535 1899520170395647 [7, 36],
  vertex 536 1899765987343621 [462],
  vertex 537 1899766104261631 [5, 10]
]

def rows22 : List Row := [
  vertex 538 1961040532178911 [5, 13, 17],
  vertex 539 1961048013896701 [464],
  vertex 540 1961281817577703 [5, 17, 18],
  vertex 541 1961283679843351 [18, 36],
  vertex 542 1961283688231807 [210],
  vertex 543 1961285441744833 [8, 85],
  vertex 544 1961289282750463 [8, 34],
  vertex 545 1961509920469753 [470],
  vertex 546 1961524985856031 [16, 34],
  vertex 547 1961525002600447 [79],
  vertex 548 1961551175090173 [475],
  vertex 549 1961558672678911 [5, 47],
  vertex 550 2111921857674751 [7, 8, 10],
  vertex 551 2112178652192767 [10, 20],
  vertex 552 2112180214103551 [7, 45],
  vertex 553 2180590136718823 [359],
  vertex 554 2180595336305401 [7, 11, 21],
  vertex 555 2180595701022847 [17, 26],
  vertex 556 2180595835224031 [261],
  vertex 557 2180597906670583 [360],
  vertex 558 2180610765244063 [263],
  vertex 559 2180611973046271 [96],
  vertex 560 2180858433288697 [18, 45],
  vertex 561 2180859838890241 [16, 50]
]

def rows23 : List Row := [
  vertex 562 2180863999606783 [26],
  vertex 563 2180875069947913 [492],
  vertex 564 2180908351647001 [7, 102],
  vertex 565 2251262971462033 [8, 14, 15],
  vertex 566 2251498562136583 [13, 46],
  vertex 567 2251507154100223 [8, 31],
  vertex 568 2251507724455903 [269],
  vertex 569 2251507756457983 [15, 16],
  vertex 570 2251507758006271 [8, 11],
  vertex 571 2251512050876383 [270],
  vertex 572 2251542112239631 [52],
  vertex 573 2251542113026081 [11, 66],
  vertex 574 2251764313236103 [370],
  vertex 575 2252113186723327 [12, 30],
  vertex 576 2252127684843367 [375],
  vertex 577 2252128873982017 [9, 78],
  vertex 578 2325346532456503 [377],
  vertex 579 2325357897480703 [5, 9, 18],
  vertex 580 2325376196328721 [12, 64],
  vertex 581 2325376196632351 [5, 105],
  vertex 582 2325390759429631 [14, 29],
  vertex 583 2503977604389361 [20, 43],
  vertex 584 2585071677926911 [7, 8, 12],
  vertex 585 2585366910533503 [220]
]

def rows24 : List Row := [
  vertex 586 2585366910599167 [10, 12],
  vertex 587 2585383390158847 [9, 26],
  vertex 588 2585383574288887 [7, 9, 22],
  vertex 589 2585386004062207 [12, 20],
  vertex 590 2585387276959231 [172],
  vertex 591 2669113386530743 [12, 52],
  vertex 592 2669135654551423 [223],
  vertex 593 2669507343024127 [9, 14],
  vertex 594 2756686428749821 [520],
  vertex 595 3309294241878343 [5, 133],
  vertex 596 3309316687008973 [5, 17, 23],
  vertex 597 3309318426429943 [19, 36],
  vertex 598 3309698054088967 [5, 136],
  vertex 599 3309722225606143 [175],
  vertex 600 3416516580739831 [5, 8, 36],
  vertex 601 3416972775994321 [5, 183],
  vertex 602 3417389967052927 [5, 86],
  vertex 603 3679812523234801 [23, 37],
  vertex 604 3679840233519103 [5, 7, 20],
  vertex 605 3799011370893121 [5, 7, 52],
  vertex 606 3799016200492543 [15, 25],
  vertex 607 3799025854694431 [13, 39],
  vertex 608 3799032506185087 [21, 25],
  vertex 609 3799444339594207 [5, 10, 22]
]

def rows25 : List Row := [
  vertex 610 3799475175784447 [5, 7, 11],
  vertex 611 3799493292724351 [7, 63],
  vertex 612 3799496690251783 [5, 143],
  vertex 613 3799504155312127 [39],
  vertex 614 3799547108698111 [14, 23],
  vertex 615 3799559988478333 [19, 47],
  vertex 616 3923071400580853 [5, 14, 31],
  vertex 617 3923147279554297 [14, 64],
  vertex 618 3923603788998637 [5, 12, 32],
  vertex 619 3923603857056391 [12, 55],
  vertex 620 3923628832117447 [9, 71],
  vertex 621 3923629040176177 [5, 194],
  vertex 622 3923630873928223 [309],
  vertex 623 4050726518776543 [310],
  vertex 624 4051189442797831 [5, 11, 29],
  vertex 625 4051221052625023 [5, 92],
  vertex 626 4051267380548551 [5, 9, 35],
  vertex 627 4051282167873007 [5, 29],
  vertex 628 4091314801383037 [7, 109],
  vertex 629 4223827600697311 [7, 10, 13],
  vertex 630 4223841635769277 [8, 10, 20],
  vertex 631 4223843455399927 [7, 8, 26],
  vertex 632 4224357044404351 [20, 26],
  vertex 633 4224390581972983 [414]
]

def rows26 : List Row := [
  vertex 634 4360691570122561 [8, 96],
  vertex 635 4361171949905383 [15, 45],
  vertex 636 4361189573838871 [21, 37],
  vertex 637 4361191670447071 [313],
  vertex 638 4361195561713663 [8, 26],
  vertex 639 4361196847127293 [7, 8, 33],
  vertex 640 4361213546848513 [7, 111],
  vertex 641 4361694989254663 [11, 57],
  vertex 642 4361777913132007 [14, 50],
  vertex 643 4362398171888671 [7, 9, 19],
  vertex 644 4502483005075423 [321],
  vertex 645 4502997128466943 [13, 31],
  vertex 646 4503032691679231 [111],
  vertex 647 4503034571829631 [21, 28],
  vertex 648 4503097109854207 [147],
  vertex 649 4503556677762943 [236],
  vertex 650 4503615733090303 [149],
  vertex 651 4503633986322433 [11, 70],
  vertex 652 4503668346847231 [],
  vertex 653 4503708028335127 [7, 91],
  vertex 654 4503737066323951 [60],
  vertex 655 4503805788946447 [],
  vertex 656 4504227174889921 [20, 48],
  vertex 657 4504257747964033 [577]
]

def rows27 : List Row := [
  vertex 658 4650113716940287 [5, 12, 13],
  vertex 659 4650154178348311 [21, 38],
  vertex 660 4650156412763647 [17, 24],
  vertex 661 4650161381195647 [239],
  vertex 662 4650693064913023 [11, 38],
  vertex 663 4650699170250751 [5, 12],
  vertex 664 4650782324136001 [9, 86],
  vertex 665 4802633728916641 [12, 67],
  vertex 666 4802663805972511 [24, 29],
  vertex 667 5170143355853821 [584],
  vertex 668 5170733821198303 [331],
  vertex 669 5170759760214823 [7, 12, 18],
  vertex 670 5170772008124383 [332],
  vertex 671 5170774542731911 [12, 58],
  vertex 672 5170807821582847 [9, 40],
  vertex 673 5170807823403007 [7, 44],
  vertex 674 5337585313502503 [8, 12, 15],
  vertex 675 5337619664656183 [441],
  vertex 676 5338286585836447 [8, 9, 18],
  vertex 677 5338878494113663 [245],
  vertex 678 5338909042606081 [16, 61],
  vertex 679 5338909043654623 [335],
  vertex 680 5338912764088831 [9, 41],
  vertex 681 5338919226834943 [12]
]

def rows28 : List Row := [
  vertex 682 5339700169051537 [5, 7, 9, 12],
  vertex 683 5953734082477303 [5, 155],
  vertex 684 6329195035458313 [9, 12, 18],
  vertex 685 6329285575578583 [9, 12, 14],
  vertex 686 6410920687386751 [5, 10, 19],
  vertex 687 6410966886852223 [19, 30],
  vertex 688 6410971076509567 [5, 7, 32],
  vertex 689 6618601810031527 [5, 15, 23],
  vertex 690 6618611627893063 [13, 55],
  vertex 691 6618639686815231 [5, 8, 23],
  vertex 692 6834779875676287 [5, 94],
  vertex 693 6834779934105853 [602],
  vertex 694 7359620982132511 [25, 26],
  vertex 695 7359621435067903 [204],
  vertex 696 7359625074778111 [10, 23],
  vertex 697 7359680467036423 [5, 158],
  vertex 698 7598022741786241 [605],
  vertex 699 7598069843609863 [5, 160],
  vertex 700 7598080649092861 [7, 8, 34],
  vertex 701 7598890490918911 [5, 10, 11],
  vertex 702 7598950344261631 [5, 45],
  vertex 703 7598981754639871 [18, 25],
  vertex 704 7598988548678431 [25, 28],
  vertex 705 7598988733179391 [16, 30]
]

def rows29 : List Row := [
  vertex 706 7844169576861823 [13, 36],
  vertex 707 7845089856177733 [15, 63],
  vertex 708 7845089861721823 [349],
  vertex 709 7845134752021471 [5, 125],
  vertex 710 7845149715399967 [5, 126],
  vertex 711 7845202082456071 [5, 163],
  vertex 712 7845246909604087 [467],
  vertex 713 7845246945246751 [351],
  vertex 714 7845265681572607 [5, 21],
  vertex 715 7846032666951967 [5, 128],
  vertex 716 7846053244043263 [5, 22],
  vertex 717 7846055114588671 [5, 81],
  vertex 718 7846092524240863 [354],
  vertex 719 7846234697566207 [5, 70],
  vertex 720 7846324423943167 [35],
  vertex 721 7847258080353247 [5, 9, 32],
  vertex 722 8447753977282687 [7, 69],
  vertex 723 8448781147705351 [20, 40],
  vertex 724 8448815456344513 [7, 123],
  vertex 725 8721383139753631 [358],
  vertex 726 8722341207411703 [486],
  vertex 727 8722391660232703 [8, 10],
  vertex 728 8722435416161407 [262],
  vertex 729 8722443734547967 [7, 8, 16]
]

def rows30 : List Row := [
  vertex 730 8722447892185087 [96],
  vertex 731 8722560187764223 [8, 51],
  vertex 732 8723387867218183 [22, 37],
  vertex 733 8723431543734367 [18, 37],
  vertex 734 8723433741535441 [7, 128],
  vertex 735 8723438839796767 [26, 28],
  vertex 736 8723439343112257 [28, 37],
  vertex 737 8723454258384967 [20, 41],
  vertex 738 8723589103607743 [50],
  vertex 739 8724727614287617 [9, 10, 19],
  vertex 740 8724796189675261 [7, 9, 32],
  vertex 741 9004966010142721 [8, 111],
  vertex 742 9004991776817143 [496],
  vertex 743 9006005265563623 [8, 11, 18],
  vertex 744 9006022441107463 [11, 65],
  vertex 745 9006069680463871 [16, 21],
  vertex 746 9006073438618111 [17, 28],
  vertex 747 9006168453152887 [499],
  vertex 748 9006185631776791 [8, 14, 16],
  vertex 749 9006194219712511 [14, 17],
  vertex 750 9006219986206753 [16, 66],
  vertex 751 9006228573126913 [17, 60],
  vertex 752 9007104631439743 [18, 33],
  vertex 753 9007110671179903 [22, 28]
]

def rows31 : List Row := [
  vertex 754 9007110939611647 [16, 31],
  vertex 755 9007156300922887 [16, 53],
  vertex 756 9007265817264193 [22, 47],
  vertex 757 9007284617013247 [14, 28],
  vertex 758 9007310923464703 [102],
  vertex 759 9007336691597311 [60],
  vertex 760 9007474134745087 [],
  vertex 761 9008445804493063 [5, 171],
  vertex 762 9008453063874631 [12, 62],
  vertex 763 9008458785032191 [7, 48],
  vertex 764 9008511677210887 [9, 77],
  vertex 765 9300285677041663 [13, 29],
  vertex 766 9300464681362171 [5, 8, 9],
  vertex 767 9301371720598807 [18, 48],
  vertex 768 9301385487910903 [29, 33],
  vertex 769 9301387220336767 [11, 42],
  vertex 770 9301440460477471 [5, 132]
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in

def rows := [rows0, rows1, rows2, rows3, rows4, rows5, rows6, rows7, rows8, rows9, rows10, rows11, rows12, rows13, rows14, rows15, rows16, rows17, rows18, rows19, rows20, rows21, rows22, rows23, rows24, rows25, rows26, rows27, rows28, rows29, rows30, rows31].flatten
end CodeWhale44.LowSearch

namespace CodeWhale44.EdgeFacts
open CodeWhale44.LowClosure (nodes)
structure Entry where
  id : Nat
  p : Nat
  kids : List Nat
  deriving DecidableEq

def seeds : List Nat := [3,5,7,19,31,223,607,3967,8191,19423]
def nodeArray := nodes.toArray
def number (i : Nat) : Nat := nodeArray[i]?.getD 0

def valid (v : Entry) : Bool := decide (number v.id = v.p ∧ 100000 ≤ v.p ∧ v.kids.Nodup) &&
  v.kids.all (fun j => decide (j < v.id ∧ number j ∣ v.p+1))

def block0 : List Entry := [
  ⟨10, 126943, [7]⟩,
  ⟨11, 131071, []⟩,
  ⟨12, 155383, [9]⟩,
  ⟨13, 262111, [8]⟩,
  ⟨14, 262147, []⟩,
  ⟨15, 524221, [13]⟩,
  ⟨16, 524287, []⟩,
  ⟨17, 1048447, [8]⟩,
  ⟨18, 1048573, [16]⟩,
  ⟨19, 1769281, [5, 7]⟩,
  ⟨20, 2031103, [7]⟩,
  ⟨21, 2096893, [17]⟩,
  ⟨22, 4194271, [11]⟩,
  ⟨23, 7077127, [5, 7]⟩,
  ⟨24, 8662657, [5, 9]⟩,
  ⟨25, 14154247, [19]⟩,
  ⟨26, 16248703, [10]⟩,
  ⟨27, 16248823, [20]⟩,
  ⟨28, 16777183, [16]⟩,
  ⟨29, 17325313, [24]⟩,
  ⟨30, 28308493, [25]⟩,
  ⟨31, 33554167, [22]⟩,
  ⟨32, 56616991, [19]⟩,
  ⟨33, 67108351, [11]⟩,
  ⟨34, 116916223, [5]⟩
]
set_option maxRecDepth 10000 in
theorem ok0 : block0.all valid = true := by decide +kernel

def block1 : List Entry := [
  ⟨35, 116917561, [5, 14]⟩,
  ⟨36, 233803903, [5, 8]⟩,
  ⟨37, 259979263, [10]⟩,
  ⟨38, 277205023, [24]⟩,
  ⟨39, 452936191, [5, 7]⟩,
  ⟨40, 519962623, [7]⟩,
  ⟨41, 536866807, [33]⟩,
  ⟨42, 554410111, [5, 9]⟩,
  ⟨43, 616408327, [7, 9]⟩,
  ⟨44, 636452863, [9]⟩,
  ⟨45, 1039917313, [7, 11]⟩,
  ⟨46, 1073733343, [31]⟩,
  ⟨47, 1073758207, []⟩,
  ⟨48, 1108813087, [5, 12]⟩,
  ⟨49, 1272750343, [8, 9]⟩,
  ⟨50, 2079833983, [26]⟩,
  ⟨51, 2079874297, [7, 14]⟩,
  ⟨52, 2147205121, [8, 11]⟩,
  ⟨53, 2147477503, [18]⟩,
  ⟨54, 2147483647, []⟩,
  ⟨55, 3156397303, [5, 19]⟩,
  ⟨56, 3741361951, [35]⟩,
  ⟨57, 4159668223, [10]⟩,
  ⟨58, 4159700983, [40]⟩,
  ⟨59, 4159764463, [7]⟩
]
set_option maxRecDepth 10000 in
theorem ok1 : block1.all valid = true := by decide +kernel

def block2 : List Entry := [
  ⟨60, 4295032831, []⟩,
  ⟨61, 5091590143, [12]⟩,
  ⟨62, 7246974463, [25]⟩,
  ⟨63, 7482616927, [5, 18]⟩,
  ⟨64, 7482723967, [5, 14]⟩,
  ⟨65, 8588877823, [17]⟩,
  ⟨66, 8589017071, [8]⟩,
  ⟨67, 15454180087, [5, 24]⟩,
  ⟨68, 16636749061, [7, 21]⟩,
  ⟨69, 16636772863, [7, 8]⟩,
  ⟨70, 17180131327, []⟩,
  ⟨71, 25251176647, [5, 25]⟩,
  ⟨72, 25251178423, [55]⟩,
  ⟨73, 33277345663, [37]⟩,
  ⟨74, 34360131583, [14]⟩,
  ⟨75, 34360786951, []⟩,
  ⟨76, 39449568337, [10, 12]⟩,
  ⟨77, 57975799807, [19]⟩,
  ⟨78, 57975824383, [23]⟩,
  ⟨79, 59860992511, [5, 16]⟩,
  ⟨80, 61816720351, [5, 24]⟩,
  ⟨81, 68718952447, [11]⟩,
  ⟨82, 68719738873, [11, 14]⟩,
  ⟨83, 70955831677, [5, 8, 9]⟩,
  ⟨84, 115951599613, [77]⟩
]
set_option maxRecDepth 10000 in
theorem ok2 : block2.all valid = true := by decide +kernel

def block3 : List Entry := [
  ⟨85, 119721977887, [5, 28]⟩,
  ⟨86, 119723583487, [5, 14]⟩,
  ⟨87, 133110050911, [7, 18]⟩,
  ⟨88, 137422045183, [17]⟩,
  ⟨89, 137423224633, [13, 14]⟩,
  ⟨90, 137437872127, [22]⟩,
  ⟨91, 141911646973, [8, 24]⟩,
  ⟨92, 141928988671, [5, 9]⟩,
  ⟨93, 231874874353, [8, 25]⟩,
  ⟨94, 239447164927, [35]⟩,
  ⟨95, 266186015041, [10, 17]⟩,
  ⟨96, 266187984991, [7, 21]⟩,
  ⟨97, 266218004677, [10, 18]⟩,
  ⟨98, 274810540063, [8, 17]⟩,
  ⟨99, 274842255487, [52]⟩,
  ⟨100, 274842779647, [15]⟩,
  ⟨101, 274842779713, [13, 16]⟩,
  ⟨102, 274881314803, [18]⟩,
  ⟨103, 274918075441, [9, 23]⟩,
  ⟨104, 325863244831, [9, 16]⟩,
  ⟨105, 325865498407, [12, 14]⟩,
  ⟨106, 449199206593, [7, 32]⟩,
  ⟨107, 478830393343, [36]⟩,
  ⟨108, 478837701763, [5, 8]⟩,
  ⟨109, 515668616257, [10, 20]⟩
]
set_option maxRecDepth 10000 in
theorem ok3 : block3.all valid = true := by decide +kernel

def block4 : List Entry := [
  ⟨110, 532372030081, [95]⟩,
  ⟨111, 549686607871, [13]⟩,
  ⟨112, 567646652977, [5, 49]⟩,
  ⟨113, 567712300543, [48]⟩,
  ⟨114, 808037652703, [71]⟩,
  ⟨115, 834314167327, [5, 34]⟩,
  ⟨116, 927606013951, [5, 10]⟩,
  ⟨117, 927613313281, [7, 34]⟩,
  ⟨118, 927623412613, [14, 19]⟩,
  ⟨119, 957659420671, [5, 21]⟩,
  ⟨120, 1031345356927, [7, 20]⟩,
  ⟨121, 1064745010183, [8, 26]⟩,
  ⟨122, 1064883451903, [40]⟩,
  ⟨123, 1064887251871, [10, 14]⟩,
  ⟨124, 1099239014911, [8, 13]⟩,
  ⟨125, 1099374264577, [16, 17]⟩,
  ⟨126, 1099376361463, [88]⟩,
  ⟨127, 1099494588481, [11, 22]⟩,
  ⟨128, 1099500093463, [11, 18]⟩,
  ⟨129, 1099503239167, [11]⟩,
  ⟨130, 1099515821983, [11, 14]⟩,
  ⟨131, 1303294487647, [9, 21]⟩,
  ⟨132, 1303452979327, [9, 16]⟩,
  ⟨133, 1854985561591, [5, 8, 10]⟩,
  ⟨134, 1854993097207, [5, 7, 13]⟩
]
set_option maxRecDepth 10000 in
theorem ok4 : block4.all valid = true := by decide +kernel

def block5 : List Entry := [
  ⟨135, 1854999912223, [8, 23]⟩,
  ⟨136, 1855211913727, [5, 26]⟩,
  ⟨137, 1855212027901, [116]⟩,
  ⟨138, 1915306968823, [5, 8, 11]⟩,
  ⟨139, 1915540342783, [5, 22]⟩,
  ⟨140, 1978134937087, [5, 29]⟩,
  ⟨141, 2129487104791, [10, 21]⟩,
  ⟨142, 2129733881983, [10, 11]⟩,
  ⟨143, 2129762718751, [7, 28]⟩,
  ⟨144, 2198478029821, [124]⟩,
  ⟨145, 2198746432261, [17, 18]⟩,
  ⟨146, 2198771594143, [13, 14]⟩,
  ⟨147, 2198777885671, [14, 17]⟩,
  ⟨148, 2199006445567, [33]⟩,
  ⟨149, 2199031119673, [14, 22]⟩,
  ⟨150, 2199329516983, [12, 19]⟩,
  ⟨151, 2270846231293, [11, 24]⟩,
  ⟨152, 2606874264703, [11, 12]⟩,
  ⟨153, 2606940764671, [9, 14]⟩,
  ⟨154, 3232150610497, [5, 62]⟩,
  ⟨155, 3337294889281, [5, 64]⟩,
  ⟨156, 3956269874173, [140]⟩,
  ⟨157, 3956270102527, [5, 24]⟩,
  ⟨158, 4125381427711, [7, 20]⟩,
  ⟨159, 4258976240671, [10, 17]⟩
]
set_option maxRecDepth 10000 in
theorem ok5 : block5.all valid = true := by decide +kernel

def block6 : List Entry := [
  ⟨160, 4259007759871, [7, 21]⟩,
  ⟨161, 4259466748423, [10, 22]⟩,
  ⟨162, 4259499997183, [50]⟩,
  ⟨163, 4397534799583, [14, 15]⟩,
  ⟨164, 4398101036863, [18]⟩,
  ⟨165, 4398113619967, []⟩,
  ⟨166, 4398180729727, [75]⟩,
  ⟨167, 4398689820673, [7, 42]⟩,
  ⟨168, 4541173227391, [5, 8, 9]⟩,
  ⟨169, 4541698404343, [113]⟩,
  ⟨170, 4890583666417, [7, 43]⟩,
  ⟨171, 5049577244671, [9, 10]⟩,
  ⟨172, 5049584525311, [7, 12]⟩,
  ⟨173, 5213747286343, [12, 22]⟩,
  ⟨174, 5213778052177, [12, 28]⟩,
  ⟨175, 6464301221887, [5, 25]⟩,
  ⟨176, 6464301676543, [55]⟩,
  ⟨177, 6673698607231, [5, 36]⟩,
  ⟨178, 6674589778561, [155]⟩,
  ⟨179, 7419997044157, [5, 8, 20]⟩,
  ⟨180, 7420849945567, [5, 45]⟩,
  ⟨181, 7420885338343, [5, 7, 18]⟩,
  ⟨182, 7661286293503, [36]⟩,
  ⟨183, 7661373937207, [8, 35]⟩,
  ⟨184, 7662161135647, [5, 46]⟩
]
set_option maxRecDepth 10000 in
theorem ok6 : block6.all valid = true := by decide +kernel

def block7 : List Entry := [
  ⟨185, 7662309277663, [94]⟩,
  ⟨186, 8250762347647, [7, 27]⟩,
  ⟨187, 8518015519231, [68]⟩,
  ⟨188, 8519000605183, [7, 22]⟩,
  ⟨189, 8794949820703, [8, 31]⟩,
  ⟨190, 8795010891703, [126]⟩,
  ⟨191, 8796067856383, [18]⟩,
  ⟨192, 8796160130047, [11]⟩,
  ⟨193, 8797323032257, [7, 48]⟩,
  ⟨194, 8797374529543, [9, 32]⟩,
  ⟨195, 9082288003807, [5, 8, 12]⟩,
  ⟨196, 9083557654021, [14, 29]⟩,
  ⟨197, 10098001212913, [8, 43]⟩,
  ⟨198, 10099234045951, [7, 9]⟩,
  ⟨199, 10427556104353, [174]⟩,
  ⟨200, 10427623834591, [104]⟩,
  ⟨201, 10427695949023, [105]⟩,
  ⟨202, 12928601987071, [5, 30]⟩,
  ⟨203, 12928610635903, [5, 39]⟩,
  ⟨204, 14374260615367, [10, 25]⟩,
  ⟨205, 14841699891133, [180]⟩,
  ⟨206, 14841775393777, [16, 25]⟩,
  ⟨207, 14841803700223, [62]⟩,
  ⟨208, 14842030170223, [25]⟩,
  ⟨209, 14842030956667, [32]⟩
]
set_option maxRecDepth 10000 in
theorem ok7 : block7.all valid = true := by decide +kernel

def block8 : List Entry := [
  ⟨210, 15322528814311, [5, 8, 18]⟩,
  ⟨211, 15324322285567, [5, 31]⟩,
  ⟨212, 17037967499521, [16, 26]⟩,
  ⟨213, 17590239853567, [13]⟩,
  ⟨214, 17590290185983, [17]⟩,
  ⟨215, 17594617665271, [10, 29]⟩,
  ⟨216, 17594636135863, [150]⟩,
  ⟨217, 18164690747143, [8, 38]⟩,
  ⟨218, 18164692895263, [112]⟩,
  ⟨219, 18166910517247, [42]⟩,
  ⟨220, 20198178988543, [76]⟩,
  ⟨221, 20198326913671, [12, 27]⟩,
  ⟨222, 20198776296067, [7, 9]⟩,
  ⟨223, 20852622301183, [9, 15]⟩,
  ⟨224, 27570257275207, [5, 67]⟩,
  ⟨225, 29683383033727, [11, 19]⟩,
  ⟨226, 29683549738981, [16, 30]⟩,
  ⟨227, 29683626024991, [117]⟩,
  ⟨228, 30645495748831, [8, 35]⟩,
  ⟨229, 30649003275661, [11, 35]⟩,
  ⟨230, 30649237372927, [5, 14]⟩,
  ⟨231, 30649354287367, [5, 70]⟩,
  ⟨232, 33002791440511, [10, 20]⟩,
  ⟨233, 33002807681281, [7, 57]⟩,
  ⟨234, 33003067599121, [7, 58]⟩
]
set_option maxRecDepth 10000 in
theorem ok8 : block8.all valid = true := by decide +kernel

def block9 : List Entry := [
  ⟨235, 34071807828481, [17, 26]⟩,
  ⟨236, 35184036545023, [11, 16]⟩,
  ⟨237, 35184094183423, [46]⟩,
  ⟨238, 35189496253567, [9, 25]⟩,
  ⟨239, 36329385790591, [5, 49]⟩,
  ⟨240, 36333535232317, [5, 9, 22]⟩,
  ⟨241, 36333586956817, [12, 34]⟩,
  ⟨242, 36333747604471, [16, 24]⟩,
  ⟨243, 40396357978111, [10, 12]⟩,
  ⟨244, 40396656313471, [12, 20]⟩,
  ⟨245, 41709988235263, [11, 12]⟩,
  ⟨246, 43073225293831, [9, 38]⟩,
  ⟨247, 50085680572813, [19, 25]⟩,
  ⟨248, 57497495389441, [7, 62]⟩,
  ⟨249, 57497499459583, [7, 19]⟩,
  ⟨250, 59359534317757, [5, 8, 26]⟩,
  ⟨251, 59367252426751, [39]⟩,
  ⟨252, 61290115257247, [5, 8, 18]⟩,
  ⟨253, 61290992021887, [5, 8, 14]⟩,
  ⟨254, 61291225563643, [36]⟩,
  ⟨255, 61298007075607, [5, 11, 14]⟩,
  ⟨256, 61298357828293, [5, 14, 16]⟩,
  ⟨257, 61299175726933, [14, 35]⟩,
  ⟨258, 61299643920583, [5, 75]⟩,
  ⟨259, 66005615378431, [7, 10]⟩
]
set_option maxRecDepth 10000 in
theorem ok9 : block9.all valid = true := by decide +kernel

def block10 : List Entry := [
  ⟨260, 66006102843391, [7, 20]⟩,
  ⟨261, 68143619850751, [10, 17]⟩,
  ⟨262, 68144026688761, [7, 8, 18]⟩,
  ⟨263, 68144086413877, [21, 27]⟩,
  ⟨264, 68145001499671, [7, 8, 14]⟩,
  ⟨265, 68151467974783, [10, 22]⟩,
  ⟨266, 68151869998087, [16, 26]⟩,
  ⟨267, 68153043836923, [37]⟩,
  ⟨268, 70351498256383, [8, 17]⟩,
  ⟨269, 70359616389247, [8, 33]⟩,
  ⟨270, 70359751589887, [15]⟩,
  ⟨271, 70359885832351, [145]⟩,
  ⟨272, 70359915184837, [21, 28]⟩,
  ⟨273, 70360892341471, [147]⟩,
  ⟨274, 70367653662847, [11, 22]⟩,
  ⟨275, 70367987107381, [18, 31]⟩,
  ⟨276, 70368206127103, [41]⟩,
  ⟨277, 70368542818303, [53]⟩,
  ⟨278, 70368993732391, [14, 31]⟩,
  ⟨279, 70369549481983, [74]⟩,
  ⟨280, 70369817919487, []⟩,
  ⟨281, 70379037102343, [9, 39]⟩,
  ⟨282, 72658771581181, [239]⟩,
  ⟨283, 72667062076093, [22, 24]⟩,
  ⟨284, 72667495208941, [242]⟩
]
set_option maxRecDepth 10000 in
theorem ok10 : block10.all valid = true := by decide +kernel

def block11 : List Entry := [
  ⟨285, 80792715645457, [12, 37]⟩,
  ⟨286, 80792715956221, [243]⟩,
  ⟨287, 80793352404991, [7, 12]⟩,
  ⟨288, 80793872212231, [9, 40]⟩,
  ⟨289, 83420448834847, [12, 28]⟩,
  ⟨290, 83420490962047, [9, 31]⟩,
  ⟨291, 83422104469471, [153]⟩,
  ⟨292, 86145896177617, [12, 38]⟩,
  ⟨293, 86146450587661, [246]⟩,
  ⟨294, 98894591664391, [9, 44]⟩,
  ⟨295, 114994080860767, [10, 30]⟩,
  ⟨296, 118719489024007, [13, 32]⟩,
  ⟨297, 118733343319543, [5, 10, 16]⟩,
  ⟨298, 118733495437873, [22, 25]⟩,
  ⟨299, 118734927568183, [10, 35]⟩,
  ⟨300, 118735381516351, [5, 10]⟩,
  ⟨301, 118736249750527, [19]⟩,
  ⟨302, 122579645920441, [5, 15, 16]⟩,
  ⟨303, 122580230514487, [210]⟩,
  ⟨304, 122580347416447, [5, 8, 16]⟩,
  ⟨305, 122581516373527, [5, 13, 14]⟩,
  ⟨306, 122581983519481, [14, 36]⟩,
  ⟨307, 122581984043773, [253]⟩,
  ⟨308, 122596714608013, [16, 35]⟩,
  ⟨309, 122613464810257, [7, 67]⟩
]
set_option maxRecDepth 10000 in
theorem ok11 : block11.all valid = true := by decide +kernel

def block12 : List Entry := [
  ⟨310, 126585203711767, [5, 83]⟩,
  ⟨311, 132010223591101, [7, 10, 11]⟩,
  ⟨312, 132011222632447, [7, 26]⟩,
  ⟨313, 136287239701471, [159]⟩,
  ⟨314, 136288237823047, [17, 27]⟩,
  ⟨315, 136288248315871, [160]⟩,
  ⟨316, 136303748384767, [10, 16]⟩,
  ⟨317, 136304007839743, [37]⟩,
  ⟨318, 136304040149503, [7, 33]⟩,
  ⟨319, 136306641993727, [7, 14]⟩,
  ⟨320, 136307161948417, [7, 70]⟩,
  ⟨321, 140702593908607, [124]⟩,
  ⟨322, 140719232778493, [269]⟩,
  ⟨323, 140719234778623, [15, 16]⟩,
  ⟨324, 140735307325567, [127]⟩,
  ⟨325, 140738696310271, [14, 18]⟩,
  ⟨326, 140757168516127, [7, 48]⟩,
  ⟨327, 145316400158473, [5, 12, 21]⟩,
  ⟨328, 145334175317761, [11, 42]⟩,
  ⟨329, 145335259234303, [29]⟩,
  ⟨330, 161566746918391, [8, 9, 10]⟩,
  ⟨331, 161585431912447, [10, 12]⟩,
  ⟨332, 161586625253887, [12, 20]⟩,
  ⟨333, 161587744735231, [7, 9]⟩,
  ⟨334, 161590210329697, [9, 59]⟩
]
set_option maxRecDepth 10000 in
theorem ok12 : block12.all valid = true := by decide +kernel

def block13 : List Entry := [
  ⟨335, 166840907614207, [12, 16]⟩,
  ⟨336, 166841024188543, [9, 33]⟩,
  ⟨337, 197787910423057, [12, 44]⟩,
  ⟨338, 200342732906941, [19, 32]⟩,
  ⟨339, 206857639100383, [175]⟩,
  ⟨340, 206857653709591, [5, 84]⟩,
  ⟨341, 213586872913951, [178]⟩,
  ⟨342, 229989967943041, [23, 27]⟩,
  ⟨343, 229989981557767, [7, 62]⟩,
  ⟨344, 237439636482967, [17, 30]⟩,
  ⟨345, 237468509586481, [23, 28]⟩,
  ⟨346, 237469008200191, [7, 34]⟩,
  ⟨347, 237471727816711, [7, 64]⟩,
  ⟨348, 245159058038317, [5, 15, 18]⟩,
  ⟨349, 245159058178807, [5, 11, 17]⟩,
  ⟨350, 245159759504887, [5, 13, 16]⟩,
  ⟨351, 245163967038961, [306]⟩,
  ⟨352, 245163967959103, [5, 13]⟩,
  ⟨353, 245189156569087, [5, 31]⟩,
  ⟨354, 245190391382527, [5, 53]⟩,
  ⟨355, 245191092879871, [5, 54]⟩,
  ⟨356, 245193896886271, [35]⟩,
  ⟨357, 245226773708557, [24, 25]⟩,
  ⟨358, 272543223117301, [8, 68]⟩,
  ⟨359, 272573767089853, [7, 11, 13]⟩
]
set_option maxRecDepth 10000 in
theorem ok13 : block13.all valid = true := by decide +kernel

def block14 : List Entry := [
  ⟨360, 272574738333823, [8, 37]⟩,
  ⟨361, 272576496615391, [187]⟩,
  ⟨362, 272576496631807, [7, 21]⟩,
  ⟨363, 272576735627263, [8, 27]⟩,
  ⟨364, 272605920116863, [11, 26]⟩,
  ⟨365, 272607480520831, [10, 28]⟩,
  ⟨366, 272609384140831, [7, 53]⟩,
  ⟨367, 272612176142401, [10, 47]⟩,
  ⟨368, 272617443736051, [7, 14]⟩,
  ⟨369, 281443837804543, [8, 14]⟩,
  ⟨370, 281470539154513, [22, 31]⟩,
  ⟨371, 281470677565471, [11, 33]⟩,
  ⟨372, 281473886192671, [16, 28]⟩,
  ⟨373, 281474439839743, [16]⟩,
  ⟨374, 281476050427903, [11, 14]⟩,
  ⟨375, 281515960605421, [24, 27]⟩,
  ⟨376, 281516010428383, [5, 9, 20]⟩,
  ⟨377, 290668316557063, [11, 38]⟩,
  ⟨378, 300166539849223, [5, 9, 24]⟩,
  ⟨379, 323170843935871, [12, 26]⟩,
  ⟨380, 323173409619967, [7, 12]⟩,
  ⟨381, 323175330357247, [9, 20]⟩,
  ⟨382, 333688417353721, [14, 44]⟩,
  ⟨383, 344583584710471, [12, 38]⟩,
  ⟨384, 383119965930271, [9, 43]⟩
]
set_option maxRecDepth 10000 in
theorem ok14 : block14.all valid = true := by decide +kernel

def block15 : List Entry := [
  ⟨385, 400685430428263, [19, 30]⟩,
  ⟨386, 413715482797087, [5, 78]⟩,
  ⟨387, 413720042025397, [5, 118]⟩,
  ⟨388, 427116709036477, [5, 8, 34]⟩,
  ⟨389, 427168853671423, [115]⟩,
  ⟨390, 474875850833143, [5, 95]⟩,
  ⟨391, 474877093210297, [5, 15, 20]⟩,
  ⟨392, 474877325964421, [15, 39]⟩,
  ⟨393, 474877956096031, [13, 32]⟩,
  ⟨394, 474879742674943, [93]⟩,
  ⟨395, 474879776227327, [8, 19]⟩,
  ⟨396, 474880042598911, [7, 36]⟩,
  ⟨397, 474932920343767, [5, 97]⟩,
  ⟨398, 474934277316607, [5, 37]⟩,
  ⟨399, 474934279029247, [5, 57]⟩,
  ⟨400, 474937718472703, [25]⟩,
  ⟨401, 474937752018943, [77]⟩,
  ⟨402, 474938019414007, [251]⟩,
  ⟨403, 474944990613343, [209]⟩,
  ⟨404, 490260133044727, [5, 13, 17]⟩,
  ⟨405, 490318116357613, [349]⟩,
  ⟨406, 490320454221823, [5, 13]⟩,
  ⟨407, 490327000574143, [5, 15]⟩,
  ⟨408, 490327931981311, [8, 35]⟩,
  ⟨409, 490384052410591, [11, 35]⟩
]
set_option maxRecDepth 10000 in
theorem ok15 : block15.all valid = true := by decide +kernel

def block16 : List Entry := [
  ⟨410, 490453604034103, [5, 9, 25]⟩,
  ⟨411, 506398709578561, [5, 11, 24]⟩,
  ⟨412, 506410300213627, [5, 24]⟩,
  ⟨413, 528044922011911, [10, 40]⟩,
  ⟨414, 528048822746623, [120]⟩,
  ⟨415, 528052980353551, [7, 10]⟩,
  ⟨416, 545086446234601, [358]⟩,
  ⟨417, 545152733409247, [7, 8, 16]⟩,
  ⟨418, 545152993230847, [68]⟩,
  ⟨419, 545218466546527, [18, 27]⟩,
  ⟨420, 545219256000511, [7, 28]⟩,
  ⟨421, 545222270861287, [14, 37]⟩,
  ⟨422, 545222407964173, [11, 51]⟩,
  ⟨423, 562873718300671, [11, 15]⟩,
  ⟨424, 562879086460927, [13]⟩,
  ⟨425, 562884454346623, [163]⟩,
  ⟨426, 562889822830591, [8]⟩,
  ⟨427, 562941229302271, [127]⟩,
  ⟨428, 562956395855863, [279]⟩,
  ⟨429, 562963503545857, [7, 8, 24]⟩,
  ⟨430, 563031955861471, [20, 24]⟩,
  ⟨431, 581270106005503, [8, 24]⟩,
  ⟨432, 581270172649447, [282]⟩,
  ⟨433, 581344048635577, [14, 48]⟩,
  ⟨434, 625985750387383, [7, 10, 12]⟩
]
set_option maxRecDepth 10000 in
theorem ok16 : block16.all valid = true := by decide +kernel

def block17 : List Entry := [
  ⟨435, 646272078636097, [9, 69]⟩,
  ⟨436, 646340956090237, [9, 10, 11]⟩,
  ⟨437, 646345893572221, [7, 9, 22]⟩,
  ⟨438, 646346817996871, [12, 40]⟩,
  ⟨439, 646350977542471, [9, 58]⟩,
  ⟨440, 646360840425583, [43]⟩,
  ⟨441, 667202458082023, [8, 9, 15]⟩,
  ⟨442, 667359811764223, [11, 12]⟩,
  ⟨443, 667362993697297, [12, 53]⟩,
  ⟨444, 667363927074847, [9, 46]⟩,
  ⟨445, 667367925413887, [104]⟩,
  ⟨446, 667376835756031, [9, 14]⟩,
  ⟨447, 720769586211967, [5, 71]⟩,
  ⟨448, 791156733315127, [294]⟩,
  ⟨449, 827329595533303, [5, 8, 32]⟩,
  ⟨450, 827430614838367, [5, 84]⟩,
  ⟨451, 919959871772167, [23, 27]⟩,
  ⟨452, 919959975102463, [106]⟩,
  ⟨453, 919959991329541, [7, 84]⟩,
  ⟨454, 919960381325311, [7, 23]⟩,
  ⟨455, 919960509284863, [7, 39]⟩,
  ⟨456, 949752603472927, [10, 36]⟩,
  ⟨457, 949754186420593, [391]⟩,
  ⟨458, 949756331569663, [13, 23]⟩,
  ⟨459, 949861311364417, [5, 142]⟩
]
set_option maxRecDepth 10000 in
theorem ok17 : block17.all valid = true := by decide +kernel

def block18 : List Entry := [
  ⟨460, 949872685775647, [18, 30]⟩,
  ⟨461, 949875573260287, [5, 20]⟩,
  ⟨462, 949882993671811, [5, 26]⟩,
  ⟨463, 949883052130807, [300]⟩,
  ⟨464, 980524006948351, [5, 8, 17]⟩,
  ⟨465, 980639038019551, [5, 13, 16]⟩,
  ⟨466, 980643246768127, [5, 21]⟩,
  ⟨467, 980655863700511, [8, 56]⟩,
  ⟨468, 980655872350207, [5, 8, 14]⟩,
  ⟨469, 980658677868607, [5, 17]⟩,
  ⟨470, 980754960234877, [5, 11, 28]⟩,
  ⟨471, 980756872896511, [5, 41]⟩,
  ⟨472, 980767870986061, [22, 35]⟩,
  ⟨473, 980768104821181, [409]⟩,
  ⟨474, 980768113209727, [5, 11, 14]⟩,
  ⟨475, 980775587545087, [35]⟩,
  ⟨476, 980776531220671, [5, 18]⟩,
  ⟨477, 980794302729343, [5, 75]⟩,
  ⟨478, 980907094834231, [24, 25]⟩,
  ⟨479, 1012798744168711, [5, 113]⟩,
  ⟨480, 1012805254500733, [5, 9, 34]⟩,
  ⟨481, 1012816736882233, [5, 14, 24]⟩,
  ⟨482, 1056089780551807, [7, 50]⟩,
  ⟨483, 1056089843769937, [10, 58]⟩,
  ⟨484, 1056089846054911, [7, 10]⟩
]
set_option maxRecDepth 10000 in
theorem ok18 : block18.all valid = true := by decide +kernel

def block19 : List Entry := [
  ⟨485, 1056098163425791, [7, 40]⟩,
  ⟨486, 1090292650926463, [15, 26]⟩,
  ⟨487, 1090298188111357, [7, 11, 17]⟩,
  ⟨488, 1090305466818493, [417]⟩,
  ⟨489, 1090306504392961, [17, 40]⟩,
  ⟨490, 1090423731327103, [10, 33]⟩,
  ⟨491, 1090424017057783, [11, 45]⟩,
  ⟨492, 1090437534973957, [18, 40]⟩,
  ⟨493, 1090437536563327, [7, 53]⟩,
  ⟨494, 1090453133852647, [14, 40]⟩,
  ⟨495, 1090456691661823, [27]⟩,
  ⟨496, 1125623972102143, [8, 17]⟩,
  ⟨497, 1125761394137983, [190]⟩,
  ⟨498, 1125762467889151, [8]⟩,
  ⟨499, 1125771056644111, [8, 11]⟩,
  ⟨500, 1125888901005823, [16, 22]⟩,
  ⟨501, 1125891048464383, [90]⟩,
  ⟨502, 1125895544770687, [16, 28]⟩,
  ⟨503, 1126063846727647, [20, 29]⟩,
  ⟨504, 1126063879958791, [9, 62]⟩,
  ⟨505, 1162531201267783, [327]⟩,
  ⟨506, 1162535776730623, [13, 24]⟩,
  ⟨507, 1162671466123423, [5, 12, 18]⟩,
  ⟨508, 1162672993217503, [22, 24]⟩,
  ⟨509, 1292534606154733, [7, 12, 17]⟩
]
set_option maxRecDepth 10000 in
theorem ok19 : block19.all valid = true := by decide +kernel

def block20 : List Entry := [
  ⟨510, 1292701955850751, [7, 44]⟩,
  ⟨511, 1334411279915767, [8, 9, 17]⟩,
  ⟨512, 1334590737714271, [8, 9, 14]⟩,
  ⟨513, 1334719264282951, [12, 46]⟩,
  ⟨514, 1334727854149693, [444]⟩,
  ⟨515, 1334738396021791, [9, 54]⟩,
  ⟨516, 1334745081474943, [201]⟩,
  ⟨517, 1334745081479167, [12, 14]⟩,
  ⟨518, 1334753671511551, [153]⟩,
  ⟨519, 1378334264258047, [12, 29]⟩,
  ⟨520, 1378343214374911, [9, 24]⟩,
  ⟨521, 1378343371001983, [9, 42]⟩,
  ⟨522, 1441539273869311, [5, 55]⟩,
  ⟨523, 1582293102379537, [12, 61]⟩,
  ⟨524, 1602730001996953, [5, 10, 30]⟩,
  ⟨525, 1654659921703807, [5, 8, 23]⟩,
  ⟨526, 1654861112574463, [154]⟩,
  ⟨527, 1654861215565303, [19, 34]⟩,
  ⟨528, 1654880167579081, [14, 55]⟩,
  ⟨529, 1708694983311871, [155]⟩,
  ⟨530, 1839695253116701, [7, 93]⟩,
  ⟨531, 1839696162948151, [7, 8, 23]⟩,
  ⟨532, 1839905358513217, [10, 62]⟩,
  ⟨533, 1899494344687231, [5, 10, 15]⟩,
  ⟨534, 1899505098166471, [5, 121]⟩
]
set_option maxRecDepth 10000 in
theorem ok20 : block20.all valid = true := by decide +kernel

def block21 : List Entry := [
  ⟨535, 1899520170395647, [7, 36]⟩,
  ⟨536, 1899765987343621, [462]⟩,
  ⟨537, 1899766104261631, [5, 10]⟩,
  ⟨538, 1961040532178911, [5, 13, 17]⟩,
  ⟨539, 1961048013896701, [464]⟩,
  ⟨540, 1961281817577703, [5, 17, 18]⟩,
  ⟨541, 1961283679843351, [18, 36]⟩,
  ⟨542, 1961283688231807, [210]⟩,
  ⟨543, 1961285441744833, [8, 85]⟩,
  ⟨544, 1961289282750463, [8, 34]⟩,
  ⟨545, 1961509920469753, [470]⟩,
  ⟨546, 1961524985856031, [16, 34]⟩,
  ⟨547, 1961525002600447, [79]⟩,
  ⟨548, 1961551175090173, [475]⟩,
  ⟨549, 1961558672678911, [5, 47]⟩,
  ⟨550, 2111921857674751, [7, 8, 10]⟩,
  ⟨551, 2112178652192767, [10, 20]⟩,
  ⟨552, 2112180214103551, [7, 45]⟩,
  ⟨553, 2180590136718823, [359]⟩,
  ⟨554, 2180595336305401, [7, 11, 21]⟩,
  ⟨555, 2180595701022847, [17, 26]⟩,
  ⟨556, 2180595835224031, [261]⟩,
  ⟨557, 2180597906670583, [360]⟩,
  ⟨558, 2180610765244063, [263]⟩,
  ⟨559, 2180611973046271, [96]⟩
]
set_option maxRecDepth 10000 in
theorem ok21 : block21.all valid = true := by decide +kernel

def block22 : List Entry := [
  ⟨560, 2180858433288697, [18, 45]⟩,
  ⟨561, 2180859838890241, [16, 50]⟩,
  ⟨562, 2180863999606783, [26]⟩,
  ⟨563, 2180875069947913, [492]⟩,
  ⟨564, 2180908351647001, [7, 102]⟩,
  ⟨565, 2251262971462033, [8, 14, 15]⟩,
  ⟨566, 2251498562136583, [13, 46]⟩,
  ⟨567, 2251507154100223, [8, 31]⟩,
  ⟨568, 2251507724455903, [269]⟩,
  ⟨569, 2251507756457983, [15, 16]⟩,
  ⟨570, 2251507758006271, [8, 11]⟩,
  ⟨571, 2251512050876383, [270]⟩,
  ⟨572, 2251542112239631, [52]⟩,
  ⟨573, 2251542113026081, [11, 66]⟩,
  ⟨574, 2251764313236103, [370]⟩,
  ⟨575, 2252113186723327, [12, 30]⟩,
  ⟨576, 2252127684843367, [375]⟩,
  ⟨577, 2252128873982017, [9, 78]⟩,
  ⟨578, 2325346532456503, [377]⟩,
  ⟨579, 2325357897480703, [5, 9, 18]⟩,
  ⟨580, 2325376196328721, [12, 64]⟩,
  ⟨581, 2325376196632351, [5, 105]⟩,
  ⟨582, 2325390759429631, [14, 29]⟩,
  ⟨583, 2503977604389361, [20, 43]⟩,
  ⟨584, 2585071677926911, [7, 8, 12]⟩
]
set_option maxRecDepth 10000 in
theorem ok22 : block22.all valid = true := by decide +kernel

def block23 : List Entry := [
  ⟨585, 2585366910533503, [220]⟩,
  ⟨586, 2585366910599167, [10, 12]⟩,
  ⟨587, 2585383390158847, [9, 26]⟩,
  ⟨588, 2585383574288887, [7, 9, 22]⟩,
  ⟨589, 2585386004062207, [12, 20]⟩,
  ⟨590, 2585387276959231, [172]⟩,
  ⟨591, 2669113386530743, [12, 52]⟩,
  ⟨592, 2669135654551423, [223]⟩,
  ⟨593, 2669507343024127, [9, 14]⟩,
  ⟨594, 2756686428749821, [520]⟩,
  ⟨595, 3309294241878343, [5, 133]⟩,
  ⟨596, 3309316687008973, [5, 17, 23]⟩,
  ⟨597, 3309318426429943, [19, 36]⟩,
  ⟨598, 3309698054088967, [5, 136]⟩,
  ⟨599, 3309722225606143, [175]⟩,
  ⟨600, 3416516580739831, [5, 8, 36]⟩,
  ⟨601, 3416972775994321, [5, 183]⟩,
  ⟨602, 3417389967052927, [5, 86]⟩,
  ⟨603, 3679812523234801, [23, 37]⟩,
  ⟨604, 3679840233519103, [5, 7, 20]⟩,
  ⟨605, 3799011370893121, [5, 7, 52]⟩,
  ⟨606, 3799016200492543, [15, 25]⟩,
  ⟨607, 3799025854694431, [13, 39]⟩,
  ⟨608, 3799032506185087, [21, 25]⟩,
  ⟨609, 3799444339594207, [5, 10, 22]⟩
]
set_option maxRecDepth 10000 in
theorem ok23 : block23.all valid = true := by decide +kernel

def block24 : List Entry := [
  ⟨610, 3799475175784447, [5, 7, 11]⟩,
  ⟨611, 3799493292724351, [7, 63]⟩,
  ⟨612, 3799496690251783, [5, 143]⟩,
  ⟨613, 3799504155312127, [39]⟩,
  ⟨614, 3799547108698111, [14, 23]⟩,
  ⟨615, 3799559988478333, [19, 47]⟩,
  ⟨616, 3923071400580853, [5, 14, 31]⟩,
  ⟨617, 3923147279554297, [14, 64]⟩,
  ⟨618, 3923603788998637, [5, 12, 32]⟩,
  ⟨619, 3923603857056391, [12, 55]⟩,
  ⟨620, 3923628832117447, [9, 71]⟩,
  ⟨621, 3923629040176177, [5, 194]⟩,
  ⟨622, 3923630873928223, [309]⟩,
  ⟨623, 4050726518776543, [310]⟩,
  ⟨624, 4051189442797831, [5, 11, 29]⟩,
  ⟨625, 4051221052625023, [5, 92]⟩,
  ⟨626, 4051267380548551, [5, 9, 35]⟩,
  ⟨627, 4051282167873007, [5, 29]⟩,
  ⟨628, 4091314801383037, [7, 109]⟩,
  ⟨629, 4223827600697311, [7, 10, 13]⟩,
  ⟨630, 4223841635769277, [8, 10, 20]⟩,
  ⟨631, 4223843455399927, [7, 8, 26]⟩,
  ⟨632, 4224357044404351, [20, 26]⟩,
  ⟨633, 4224390581972983, [414]⟩,
  ⟨634, 4360691570122561, [8, 96]⟩
]
set_option maxRecDepth 10000 in
theorem ok24 : block24.all valid = true := by decide +kernel

def block25 : List Entry := [
  ⟨635, 4361171949905383, [15, 45]⟩,
  ⟨636, 4361189573838871, [21, 37]⟩,
  ⟨637, 4361191670447071, [313]⟩,
  ⟨638, 4361195561713663, [8, 26]⟩,
  ⟨639, 4361196847127293, [7, 8, 33]⟩,
  ⟨640, 4361213546848513, [7, 111]⟩,
  ⟨641, 4361694989254663, [11, 57]⟩,
  ⟨642, 4361777913132007, [14, 50]⟩,
  ⟨643, 4362398171888671, [7, 9, 19]⟩,
  ⟨644, 4502483005075423, [321]⟩,
  ⟨645, 4502997128466943, [13, 31]⟩,
  ⟨646, 4503032691679231, [111]⟩,
  ⟨647, 4503034571829631, [21, 28]⟩,
  ⟨648, 4503097109854207, [147]⟩,
  ⟨649, 4503556677762943, [236]⟩,
  ⟨650, 4503615733090303, [149]⟩,
  ⟨651, 4503633986322433, [11, 70]⟩,
  ⟨652, 4503668346847231, []⟩,
  ⟨653, 4503708028335127, [7, 91]⟩,
  ⟨654, 4503737066323951, [60]⟩,
  ⟨655, 4503805788946447, []⟩,
  ⟨656, 4504227174889921, [20, 48]⟩,
  ⟨657, 4504257747964033, [577]⟩,
  ⟨658, 4650113716940287, [5, 12, 13]⟩,
  ⟨659, 4650154178348311, [21, 38]⟩
]
set_option maxRecDepth 10000 in
theorem ok25 : block25.all valid = true := by decide +kernel

def block26 : List Entry := [
  ⟨660, 4650156412763647, [17, 24]⟩,
  ⟨661, 4650161381195647, [239]⟩,
  ⟨662, 4650693064913023, [11, 38]⟩,
  ⟨663, 4650699170250751, [5, 12]⟩,
  ⟨664, 4650782324136001, [9, 86]⟩,
  ⟨665, 4802633728916641, [12, 67]⟩,
  ⟨666, 4802663805972511, [24, 29]⟩,
  ⟨667, 5170143355853821, [584]⟩,
  ⟨668, 5170733821198303, [331]⟩,
  ⟨669, 5170759760214823, [7, 12, 18]⟩,
  ⟨670, 5170772008124383, [332]⟩,
  ⟨671, 5170774542731911, [12, 58]⟩,
  ⟨672, 5170807821582847, [9, 40]⟩,
  ⟨673, 5170807823403007, [7, 44]⟩,
  ⟨674, 5337585313502503, [8, 12, 15]⟩,
  ⟨675, 5337619664656183, [441]⟩,
  ⟨676, 5338286585836447, [8, 9, 18]⟩,
  ⟨677, 5338878494113663, [245]⟩,
  ⟨678, 5338909042606081, [16, 61]⟩,
  ⟨679, 5338909043654623, [335]⟩,
  ⟨680, 5338912764088831, [9, 41]⟩,
  ⟨681, 5338919226834943, [12]⟩,
  ⟨682, 5339700169051537, [5, 7, 9, 12]⟩,
  ⟨683, 5953734082477303, [5, 155]⟩,
  ⟨684, 6329195035458313, [9, 12, 18]⟩
]
set_option maxRecDepth 10000 in
theorem ok26 : block26.all valid = true := by decide +kernel

def block27 : List Entry := [
  ⟨685, 6329285575578583, [9, 12, 14]⟩,
  ⟨686, 6410920687386751, [5, 10, 19]⟩,
  ⟨687, 6410966886852223, [19, 30]⟩,
  ⟨688, 6410971076509567, [5, 7, 32]⟩,
  ⟨689, 6618601810031527, [5, 15, 23]⟩,
  ⟨690, 6618611627893063, [13, 55]⟩,
  ⟨691, 6618639686815231, [5, 8, 23]⟩,
  ⟨692, 6834779875676287, [5, 94]⟩,
  ⟨693, 6834779934105853, [602]⟩,
  ⟨694, 7359620982132511, [25, 26]⟩,
  ⟨695, 7359621435067903, [204]⟩,
  ⟨696, 7359625074778111, [10, 23]⟩,
  ⟨697, 7359680467036423, [5, 158]⟩,
  ⟨698, 7598022741786241, [605]⟩,
  ⟨699, 7598069843609863, [5, 160]⟩,
  ⟨700, 7598080649092861, [7, 8, 34]⟩,
  ⟨701, 7598890490918911, [5, 10, 11]⟩,
  ⟨702, 7598950344261631, [5, 45]⟩,
  ⟨703, 7598981754639871, [18, 25]⟩,
  ⟨704, 7598988548678431, [25, 28]⟩,
  ⟨705, 7598988733179391, [16, 30]⟩,
  ⟨706, 7844169576861823, [13, 36]⟩,
  ⟨707, 7845089856177733, [15, 63]⟩,
  ⟨708, 7845089861721823, [349]⟩,
  ⟨709, 7845134752021471, [5, 125]⟩
]
set_option maxRecDepth 10000 in
theorem ok27 : block27.all valid = true := by decide +kernel

def block28 : List Entry := [
  ⟨710, 7845149715399967, [5, 126]⟩,
  ⟨711, 7845202082456071, [5, 163]⟩,
  ⟨712, 7845246909604087, [467]⟩,
  ⟨713, 7845246945246751, [351]⟩,
  ⟨714, 7845265681572607, [5, 21]⟩,
  ⟨715, 7846032666951967, [5, 128]⟩,
  ⟨716, 7846053244043263, [5, 22]⟩,
  ⟨717, 7846055114588671, [5, 81]⟩,
  ⟨718, 7846092524240863, [354]⟩,
  ⟨719, 7846234697566207, [5, 70]⟩,
  ⟨720, 7846324423943167, [35]⟩,
  ⟨721, 7847258080353247, [5, 9, 32]⟩,
  ⟨722, 8447753977282687, [7, 69]⟩,
  ⟨723, 8448781147705351, [20, 40]⟩,
  ⟨724, 8448815456344513, [7, 123]⟩,
  ⟨725, 8721383139753631, [358]⟩,
  ⟨726, 8722341207411703, [486]⟩,
  ⟨727, 8722391660232703, [8, 10]⟩,
  ⟨728, 8722435416161407, [262]⟩,
  ⟨729, 8722443734547967, [7, 8, 16]⟩,
  ⟨730, 8722447892185087, [96]⟩,
  ⟨731, 8722560187764223, [8, 51]⟩,
  ⟨732, 8723387867218183, [22, 37]⟩,
  ⟨733, 8723431543734367, [18, 37]⟩,
  ⟨734, 8723433741535441, [7, 128]⟩
]
set_option maxRecDepth 10000 in
theorem ok28 : block28.all valid = true := by decide +kernel

def block29 : List Entry := [
  ⟨735, 8723438839796767, [26, 28]⟩,
  ⟨736, 8723439343112257, [28, 37]⟩,
  ⟨737, 8723454258384967, [20, 41]⟩,
  ⟨738, 8723589103607743, [50]⟩,
  ⟨739, 8724727614287617, [9, 10, 19]⟩,
  ⟨740, 8724796189675261, [7, 9, 32]⟩,
  ⟨741, 9004966010142721, [8, 111]⟩,
  ⟨742, 9004991776817143, [496]⟩,
  ⟨743, 9006005265563623, [8, 11, 18]⟩,
  ⟨744, 9006022441107463, [11, 65]⟩,
  ⟨745, 9006069680463871, [16, 21]⟩,
  ⟨746, 9006073438618111, [17, 28]⟩,
  ⟨747, 9006168453152887, [499]⟩,
  ⟨748, 9006185631776791, [8, 14, 16]⟩,
  ⟨749, 9006194219712511, [14, 17]⟩,
  ⟨750, 9006219986206753, [16, 66]⟩,
  ⟨751, 9006228573126913, [17, 60]⟩,
  ⟨752, 9007104631439743, [18, 33]⟩,
  ⟨753, 9007110671179903, [22, 28]⟩,
  ⟨754, 9007110939611647, [16, 31]⟩,
  ⟨755, 9007156300922887, [16, 53]⟩,
  ⟨756, 9007265817264193, [22, 47]⟩,
  ⟨757, 9007284617013247, [14, 28]⟩,
  ⟨758, 9007310923464703, [102]⟩,
  ⟨759, 9007336691597311, [60]⟩
]
set_option maxRecDepth 10000 in
theorem ok29 : block29.all valid = true := by decide +kernel

def block30 : List Entry := [
  ⟨760, 9007474134745087, []⟩,
  ⟨761, 9008445804493063, [5, 171]⟩,
  ⟨762, 9008453063874631, [12, 62]⟩,
  ⟨763, 9008458785032191, [7, 48]⟩,
  ⟨764, 9008511677210887, [9, 77]⟩,
  ⟨765, 9300285677041663, [13, 29]⟩,
  ⟨766, 9300464681362171, [5, 8, 9]⟩,
  ⟨767, 9301371720598807, [18, 48]⟩,
  ⟨768, 9301385487910903, [29, 33]⟩,
  ⟨769, 9301387220336767, [11, 42]⟩,
  ⟨770, 9301440460477471, [5, 132]⟩
]
set_option maxRecDepth 10000 in
theorem ok30 : block30.all valid = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in

def entries : List Entry := [block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30].flatten
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem every_valid : entries.all valid = true := by
  simp only [entries,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, ok14, ok15, ok16, ok17, ok18, ok19, ok20, ok21, ok22, ok23, ok24, ok25, ok26, ok27, ok28, ok29, ok30,Bool.true_and]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in

theorem actual_edges {v : Entry} (h : v ∈ entries) :
    number v.id = v.p ∧ 100000 ≤ v.p ∧ v.kids.Nodup ∧ ∀ j ∈ v.kids, j < v.id ∧ number j ∣ v.p+1 := by
  have hh := List.all_eq_true.mp every_valid v h
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hh
  exact ⟨hh.1.1,hh.1.2.1,hh.1.2.2,hh.2⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in

theorem placed : entries.map Entry.p = CodeWhale44.LowClosure.nodes.filter (fun x => !seeds.contains x) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem root_count : (entries.filter (fun v => v.kids.isEmpty)).length = 13 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem count : entries.length = 761 := by decide +kernel

end CodeWhale44.EdgeFacts

namespace CodeWhale44.ExactTriple

-- No new simple prime up to 10^16 has p+1 = 2^j * P or 2^j * 223 * P.
theorem no_low_root {j d : ℕ} (hj : 1 ≤ j) (hd : d = 1 ∨ d = 223)
    (bound : 2^j * 2478250459649 * d ≤ 10000000000000001) :
    ¬ Nat.Prime (2^j * 2478250459649 * d - 1) := by
  rcases hd with rfl | rfl
  · have upper : j ≤ 11 := by
      by_contra! h
      have hpow : (2:ℕ)^12 ≤ 2^j := Nat.pow_le_pow_right (by decide) h
      have hmul := Nat.mul_le_mul_right 2478250459649 hpow
      norm_num only [Nat.reducePow, Nat.reduceMul] at hmul
      omega
    interval_cases j
    · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 29) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · have upper : j ≤ 4 := by
      by_contra! h
      have hpow : (2:ℕ)^5 ≤ 2^j := Nat.pow_le_pow_right (by decide) h
      have hmul := Nat.mul_le_mul_right 552649852501727 hpow
      norm_num only [Nat.reducePow, Nat.reduceMul] at hmul
      omega
    interval_cases j
    · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 2742979) (by decide) (by decide) (by decide)

-- Among the smooth parts containing P or R, only P and 65537*P are below 10^18.
-- For these, every childless candidate through that cutoff is composite.
theorem no_small_childless {j d : ℕ} (hj : 1 ≤ j) (hd : d = 1 ∨ d = 65537)
    (bound : 2^j * 2478250459649 * d ≤ 10^18) :
    ¬ Nat.Prime (2^j * 2478250459649 * d - 1) := by
  rcases hd with rfl | rfl
  · have upper : j ≤ 18 := by
      by_contra! h
      have hpow : (2:ℕ)^19 ≤ 2^j := Nat.pow_le_pow_right (by decide) h
      have hmul := Nat.mul_le_mul_right 2478250459649 hpow
      norm_num only [Nat.reducePow, Nat.reduceMul] at hmul bound
      omega
    interval_cases j
    · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 29) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 19) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 571) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · have upper : j ≤ 2 := by
      by_contra! h
      have hpow : (2:ℕ)^3 ≤ 2^j := Nat.pow_le_pow_right (by decide) h
      have hmul := Nat.mul_le_mul_right 162417100374016513 hpow
      norm_num only [Nat.reducePow, Nat.reduceMul] at hmul bound
      omega
    interval_cases j
    · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
    · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)

-- Ratio arithmetic for the transfer to AlfredMelson's existing 161/T allowance.
theorem allowance :
    let Z : ℚ := 65537
    let P : ℚ := 2478250459649
    let R : ℚ := 9113387193240421672340993
    let H : ℚ := 10^18
    let T : ℚ := 5*10^16
    let mass := Z/(Z-1) * (P/(P-1)) * (R/(R-1)) - Z/(Z-1) - 1/P - 1/(Z*P)
    8/(H-2) + 2*H/(H-1)*mass + 1/P^32 + 1/R^32 +
      120/T^2 + 160/T*(T/(T-1))*(25000/24999)^2 < 161/T := by decide +kernel

-- If the only allowed small odd divisor of q+1 is 223, P cannot be supplied by q.
theorem no_low_supplier {q : ℕ} (hq : q.Prime) (oddq : Odd q)
    (below : q ≤ 10^16)
    (allowed : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≤ 2017 → r ∣ q+1 → r = 223) :
    ¬ 2478250459649 ∣ q+1 := by
  rintro ⟨b,hb⟩
  have bn : b ≠ 0 := by intro h; simp [h] at hb
  obtain ⟨j,d,hd,eq⟩ := Nat.exists_eq_two_pow_mul_odd bn
  have hf : q+1 = 2^j * 2478250459649 * d := by rw [hb,eq]; ac_rfl
  have hj : 1 ≤ j := by
    by_contra! zero
    have jz : j = 0 := by omega
    rw [jz] at hf
    simp only [pow_zero,one_mul] at hf
    have hodd : Odd (2478250459649*d) := (by decide : Odd (2478250459649 : ℕ)).mul hd
    rw [←hf] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) oddq.add_one
  have lower : (2:ℕ)^1 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj
  have dbound : d ≤ 2017 := by
    by_contra! big
    have impossible : (10000000000000001 : ℕ) < 2*2478250459649*2018 := by decide
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_right 2478250459649 lower) big
    have bound : q+1 ≤ 10000000000000001 := Nat.succ_le_succ below
    exact (not_lt_of_ge bound) (hf ▸ impossible.trans_le hmul)
  have only {r : ℕ} (hr : r.Prime) (hrd : r ∣ d) : r = 223 := by
    have ne : r ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr hrd)
    apply allowed r hr ne ((Nat.le_of_dvd hd.pos hrd).trans dbound)
    rw [hf]
    exact hrd.trans (dvd_mul_left _ _)
  have form : d = 1 ∨ d = 223 := by
    by_cases one : d = 1
    · exact Or.inl one
    obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd one
    obtain rfl := only hr hrd
    obtain ⟨v,hv⟩ := hrd
    by_cases v1 : v = 1
    · exact Or.inr (by simpa [v1] using hv)
    obtain ⟨s,hs,hsd⟩ := Nat.exists_prime_and_dvd v1
    have sv : s ∣ d := by rw [hv]; exact hsd.trans (dvd_mul_left _ _)
    have e := only hs sv
    rw [e] at hsd
    obtain ⟨u,hu⟩ := hsd
    have squared : (223*223) ∣ d := ⟨u, by rw [hv,hu,Nat.mul_assoc]⟩
    exact False.elim ((by decide : ¬ 223*223 ≤ (2017:ℕ)) ((Nat.le_of_dvd hd.pos squared).trans dbound))
  have small : 2^j*2478250459649*d ≤ 10000000000000001 := hf ▸ (Nat.succ_le_succ below)
  apply no_low_root hj form small
  simpa only [←hf, Nat.add_sub_cancel] using hq

end CodeWhale44.ExactTriple

namespace CodeWhale44.LogWeights

noncomputable def poly (x : ℝ) := x - x^2/2 + x^3/3 - x^4/4
def scale : Nat := 10^26
def weight (p : Nat) : Nat := scale * ((12*p^3-6*p^2) + 4*p-3) / (12*p^4)

theorem taylor {x : ℝ} (h0 : 0 ≤ x) (hh : x ≤ 1/2) :
    |Real.log (1+x) - poly x| ≤ 2*x^5 := by
  have habs : abs (-x) = x := by rw [abs_neg, abs_of_nonneg h0]
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [habs]; linarith) 4
  rw [habs, sub_neg_eq_add] at h
  have he : (∑ i ∈ Finset.range 4, (-x)^(i+1) / (↑i+1)) + Real.log (1+x) =
      Real.log (1+x) - poly x := by
    norm_num [Finset.sum_range_succ, poly]
    <;> ring
  rw [he] at h
  apply h.trans
  apply (div_le_iff₀ (by linarith : 0 < 1-x)).mpr
  have hx : 0 ≤ x^5 := by positivity
  calc
    x^(4+1) = x^5*1 := by ring
    _ ≤ x^5*(2*(1-x)) := mul_le_mul_of_nonneg_left (by linarith) hx
    _ = 2*x^5*(1-x) := by ring

theorem weight_floor {p : Nat} (hp : 1 ≤ p) :
    weight p = ⌊(scale:ℝ) * poly (1/(p:ℝ))⌋₊ := by
  have pre : 6*p^2 ≤ 12*p^3 := by nlinarith [Nat.mul_le_mul_left (6*p^2) hp, Nat.zero_le (p^3)]
  have post : 3 ≤ (12*p^3-6*p^2)+4*p := by omega
  rw [weight, ←Nat.floor_div_eq_div (K := ℝ)]
  congr 1
  push_cast [Nat.cast_sub pre, Nat.cast_sub post]
  dsimp [poly]
  have nz : (p:ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  field_simp
  <;> ring

theorem error {p : Nat} (hp : 100000 ≤ p) :
    |(weight p:ℝ) - (scale:ℝ)*Real.log (1+1/(p:ℝ))| ≤ 21 := by
  have px : (100000:ℝ) ≤ p := by exact_mod_cast hp
  have pn : 0 < (p:ℝ) := by linarith
  let x : ℝ := 1/(p:ℝ)
  have xpos : 0 ≤ x := by dsimp [x]; positivity
  have xs : x ≤ 1/100000 := by dsimp [x]; exact one_div_le_one_div_of_le (by norm_num) px
  have hlog := taylor xpos (by linarith : x ≤ 1/2)
  have x5 := pow_le_pow_left₀ xpos xs 5
  have scalePos : (0:ℝ) ≤ scale := by norm_num [scale]
  have ht : (scale:ℝ)*|(Real.log (1+x) - poly x)| ≤ 20 := by
    refine (mul_le_mul_of_nonneg_left hlog scalePos).trans ?_
    dsimp [scale]
    norm_num at x5 ⊢
    linarith
  have polypos : 0 ≤ poly x := by
    dsimp [poly]
    nlinarith [mul_nonneg xpos (show 0 ≤ 1-x by linarith), sq_nonneg x,
      mul_nonneg (show 0 ≤ x^3 by positivity) (show 0 ≤ 1-x by linarith)]
  have hf := Nat.floor_le (mul_nonneg scalePos polypos)
  have hg := Nat.lt_floor_add_one ((scale:ℝ)*poly x)
  rw [←weight_floor (by omega : 1 ≤ p)] at hf hg
  change |(weight p:ℝ) - (scale:ℝ)*Real.log (1+x)| ≤ 21
  apply (abs_le.mpr ?_)
  have wh : -(20:ℝ) ≤ (scale:ℝ)*(Real.log (1+x)-poly x) ∧
      (scale:ℝ)*(Real.log (1+x)-poly x) ≤ 20 := by
    apply abs_le.mp
    rw [abs_mul, abs_of_nonneg scalePos]; exact ht
  constructor <;> linarith [wh.1, wh.2]

end CodeWhale44.LogWeights

namespace CodeWhale44.LowClosure

/-- One coprimality check per label certifies all pairwise comparisons and
coprimality with the fixed possible repeated primes. -/
def coprimeScan : List ℕ → ℕ → Bool
  | [], _ => true
  | a::as, prefixProduct =>
      decide (a.Coprime prefixProduct) && coprimeScan as (prefixProduct*a)

theorem scan_sound {as : List ℕ} {z : ℕ} (h : coprimeScan as z = true) :
    as.Pairwise Nat.Coprime ∧ ∀ a ∈ as, a.Coprime z := by
  induction as generalizing z with
  | nil => simp
  | cons a as ih =>
    rw [coprimeScan,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨order,prev⟩ := ih h.2
    constructor
    · apply List.pairwise_cons.mpr
      refine ⟨?_,order⟩
      intro b hb
      exact ((Nat.coprime_mul_iff_right.mp (prev b hb)).2).symm
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h.1
      · exact (Nat.coprime_mul_iff_right.mp (prev b hb)).1

def kernels : Nat := 2*65537*2478250459649*9113387193240421672340993

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem node_certificate : nodes.Pairwise Nat.Coprime ∧ ∀ a ∈ nodes, a.Coprime kernels :=
  scan_sound (by decide +kernel : coprimeScan nodes kernels = true)

theorem different_coprime {as : List ℕ} (h : as.Pairwise Nat.Coprime)
    {a b : ℕ} (ma : a ∈ as) (mb : b ∈ as) (ne : a ≠ b) : a.Coprime b := by
  induction as with
  | nil => simp at ma
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ma with rfl | mat
    · exact head b ((List.mem_cons.mp mb).resolve_left ne.symm)
    · rcases List.mem_cons.mp mb with eq | mbt
      · rw [eq]
        exact (head a mat).symm
      · exact ih tail mat mbt

/-- Even if the finite enumeration merely retains probable primes, any retained
label dividing n is genuinely prime once all its possible prime factors are covered. -/
theorem prime_of_covered {n d : ℕ} (hd : d ∈ nodes) (two : 2 ≤ d) (dn : d ∣ n)
    (covered : ∀ p, p.Prime → p ∣ n → p ≤ d → p ∈ nodes ∨ p ∣ kernels) : d.Prime := by
  have cert := node_certificate
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  have hm := covered p hp (hpd.trans dn) (Nat.le_of_dvd (by omega) hpd)
  rcases hm with known | special
  · by_cases eq : d = p
    · simpa [eq] using hp
    · have cop := different_coprime cert.1 hd known eq
      exact False.elim ((hp.coprime_iff_not_dvd.mp cop.symm) hpd)
  · have cp := Nat.Coprime.of_dvd_left hpd (cert.2 d hd)
    exact False.elim ((hp.coprime_iff_not_dvd.mp cp) special)

end CodeWhale44.LowClosure

namespace CodeWhale44.SparseSuppliers

/-- Assign every nonroot a different child whose predecessor gap is at most half
the parent's gap. The whole reciprocal sum is paid by the roots. -/
theorem root_bound {H I : Finset ℕ} (sub : I ⊆ H) (large : ∀ x ∈ H, 2 ≤ x)
    (child : ℕ → ℕ) (mem : ∀ x ∈ I, child x ∈ H)
    (inj : Set.InjOn child (I : Set ℕ))
    (growth : ∀ x ∈ I, 2 * child x ≤ x+1) :
    ∑ q ∈ H, (1:ℚ)/q ≤ ∑ q ∈ H \ I, 2/((q:ℚ)-1) := by
  have bounds : ∑ q ∈ I, (2:ℚ)/((q:ℚ)-1) ≤ ∑ q ∈ H, 1/((q:ℚ)-1) := by
    calc
      _ ≤ ∑ q ∈ I, (1:ℚ)/((child q:ℚ)-1) := by
        apply Finset.sum_le_sum
        intro q hq
        have h₁ : (2:ℚ) ≤ q := by exact_mod_cast large q (sub hq)
        have h₂ : (2:ℚ) ≤ child q := by exact_mod_cast large _ (mem q hq)
        have hg : 2*(child q:ℚ) ≤ (q:ℚ)+1 := by exact_mod_cast growth q hq
        apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
        linarith
      _ = ∑ r ∈ I.image child, (1:ℚ)/((r:ℚ)-1) := by rw [Finset.sum_image inj]
      _ ≤ ∑ r ∈ H, (1:ℚ)/((r:ℚ)-1) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨y,hy,rfl⟩
          exact mem y hy
        · intro x hx _
          have h : (2:ℚ) ≤ x := by exact_mod_cast large _ hx
          exact div_nonneg (by norm_num) (by linarith)
  have small : ∑ q ∈ H, (1:ℚ)/q ≤ ∑ q ∈ H, 1/((q:ℚ)-1) := by
    apply Finset.sum_le_sum
    intro q hq
    have h : (2:ℚ) ≤ q := by exact_mod_cast large _ hq
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have twice : ∑ q ∈ H, (2:ℚ)/((q:ℚ)-1) = 2*(∑ q ∈ H, 1/((q:ℚ)-1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  have partition := Finset.sum_sdiff (f := fun q : ℕ => (2:ℚ)/((q:ℚ)-1)) sub
  linarith

/-- High roots that claim a low child and low vertices that claim a low child
draw from a common finite set. The unclaimed low vertices bound their number. -/
theorem crossing_count {low highCross lowInternal : Finset ℕ} (sub : lowInternal ⊆ low)
    (disj : Disjoint highCross lowInternal) (child : ℕ → ℕ)
    (dest : ∀ q ∈ highCross ∪ lowInternal, child q ∈ low)
    (inj : Set.InjOn child ((highCross ∪ lowInternal : Finset ℕ) : Set ℕ)) :
    highCross.card ≤ (low \ lowInternal).card := by
  have hs : (highCross ∪ lowInternal).image child ⊆ low := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    exact dest q hq
  have h := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn inj, Finset.card_union_of_disjoint disj] at h
  rw [Finset.card_sdiff_of_subset sub]
  omega

/-- Reciprocal mass beyond a cutoff when the ordered integers at least double. -/
theorem doubling_sum (V : Finset ℕ) (b : ℕ) (hb : 3 ≤ b)
    (floor : ∀ q ∈ V, b ≤ q)
    (gap : ∀ q ∈ V, ∀ r ∈ V, q < r → 2*q ≤ r) :
    ∑ q ∈ V, (2:ℚ)/((q:ℚ)-2) ≤ 4/((b:ℚ)-2) := by
  induction V using Finset.induction_on_min generalizing b with
  | empty =>
    have hb' : (3:ℚ) ≤ b := by exact_mod_cast hb
    simpa using (div_nonneg (by norm_num : (0:ℚ) ≤ 4) (by linarith : 0 ≤ (b:ℚ)-2))
  | insert a s least ih =>
    have ha := floor a (Finset.mem_insert_self _ _)
    have ha' : (b:ℚ) ≤ a := by exact_mod_cast ha
    have hb' : (3:ℚ) ≤ b := by exact_mod_cast hb
    have cutoff : ∀ x ∈ s, 2*a ≤ x := fun x hx =>
      gap a (Finset.mem_insert_self ..) x (Finset.mem_insert_of_mem hx) (least x hx)
    have upper := ih (2*a) (by omega) cutoff (fun q hq r hr =>
      gap q (Finset.mem_insert_of_mem hq) r (Finset.mem_insert_of_mem hr))
    push_cast at upper
    have notmem : a ∉ s := fun h => (Nat.lt_irrefl a) (least a h)
    rw [Finset.sum_insert notmem]
    have l : (4:ℚ)/(2*(a:ℚ)-2) ≤ 2/((a:ℚ)-2) := by
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      linarith
    calc
      _ ≤ 2/((a:ℚ)-2) + 2/((a:ℚ)-2) := add_le_add le_rfl (upper.trans l)
      _ = 4/((a:ℚ)-2) := by ring
      _ ≤ 4/((b:ℚ)-2) := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

theorem dyadic_gap {u a b : Nat} (ha : ∃ j : Nat, a = 2^j*u)
    (hb : ∃ k : Nat, b = 2^k*u) (hlt : a < b) : 2*a ≤ b := by
  obtain ⟨j,rfl⟩ := ha
  obtain ⟨k,rfl⟩ := hb
  have h : j < k := by
    by_contra! bad
    exact (not_lt_of_ge (Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bad))) hlt
  have hh := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h)
  simpa only [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

-- A coarse tail bound suffices for the exact triple. Only five kernel-smooth
-- multipliers are below the cutoff; larger ones have one of four fixed divisors.
theorem triple_budget :
    let M : ℚ := 10^16
    let Z : ℚ := 65537
    let P : ℚ := 2478250459649
    let R : ℚ := 9113387193240421672340993
    17*(2/(M-1)) + 5*(4/(M-2)) +
      8*(1/Z^4 + 1/(Z*P) + 1/P^2 + 1/R) +
      1/(2^80) + 1/Z^256 + 1/P^32 + 1/R^32 < 67/10^16 := by decide +kernel

end CodeWhale44.SparseSuppliers

namespace CodeWhale44.BitSelection

def mask (xs : List ℕ) (start : ℕ) := xs.foldl (fun m i => m ||| 2^i) start

theorem membership (xs : List ℕ) (start i : ℕ) :
    (mask xs start).testBit i = true ↔ start.testBit i = true ∨ i ∈ xs := by
  induction xs generalizing start with
  | nil => simp [mask]
  | cons x xs ih =>
    change (mask xs (start ||| 2^x)).testBit i = true ↔ _
    rw [ih]
    simp [Nat.testBit_or,Nat.testBit_two_pow,or_assoc]
    grind

theorem included {xs : List ℕ} {seen : ℕ}
    (present : ∀ i ∈ xs, seen.testBit i = true) : mask xs 0 &&& seen = mask xs 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases hx : (mask xs 0).testBit i with
  | false => simp
  | true =>
    have hi := (membership xs 0 i).mp hx
    have hs := present i (by simpa using hi)
    simp [hs]

theorem disjoint {xs : List ℕ} {spent : ℕ}
    (free : ∀ i ∈ xs, spent.testBit i = false) : mask xs 0 &&& spent = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases hx : (mask xs 0).testBit i with
  | false => simp
  | true =>
    have hi := (membership xs 0 i).mp hx
    have hs := free i (by simpa using hi)
    simp [hs]

end CodeWhale44.BitSelection

namespace CodeWhale44.CheckedEnclosure

open CodeWhale44

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem same_entries :
    EdgeFacts.entries.map (fun v => LowSearch.vertex v.id v.p v.kids) = LowSearch.rows := by
  rfl

end CodeWhale44.CheckedEnclosure

namespace CodeWhale44.Selector

open CodeWhale44 LowSearch EdgeFacts

def row (v : Entry) := vertex v.id v.p v.kids

def picked (choose : Nat → Bool) (v : Entry) := choose v.p

def ready (es : List Entry) (choose : Nat → Bool) (seen used : Nat) : Prop :=
  ∀ pre e rest, es = pre ++ e::rest → choose e.p = true → ∀ j ∈ e.kids,
    (seen.testBit j = true ∨ ∃ a ∈ pre, choose a.p = true ∧ a.id = j) ∧
    (used.testBit j = false ∧ ∀ a ∈ pre, choose a.p = true → j ∉ a.kids)

/-- The mathematical conditions on earlier simple prime factors suffice to
realize their score in the exhaustive search relation. -/
theorem realize (es : List Entry) (choose : Nat → Bool) (seen used : Nat)
    (h : ready es choose seen used) :
    Attains (es.map row) seen used (((es.filter (picked choose)).map (fun e => weight e.p)).sum) := by
  induction es generalizing seen used with
  | nil => simpa using Attains.nil seen used
  | cons v es ih =>
    cases hv : choose v.p with
    | false =>
      simp only [List.map_cons, List.filter_cons, picked, hv, Bool.false_eq_true, if_false]
      apply Attains.skip
      apply ih
      intro pre e rest he hp j hj
      have hh := h (v::pre) e rest (by simp [he]) hp j hj
      simpa [hv] using hh
    | true =>
      simp only [List.map_cons, List.filter_cons, picked, hv, if_true, List.sum_cons]
      have hh := h [] v es rfl hv
      apply Attains.take
      · apply BitSelection.included
        intro j hj
        simpa using (hh j hj).1
      · apply BitSelection.disjoint
        intro j hj
        exact (hh j hj).2.1
      · apply ih
        intro pre e rest he hp j hj
        obtain ⟨hc,hu,others⟩ := h (v::pre) e rest (by simp [he]) hp j hj
        constructor
        · change (seen ||| 2^v.id).testBit j = true ∨ _
          simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
          rcases hc with old | ⟨a,ha,pa,id⟩
          · exact Or.inl (Or.inl old)
          · rcases List.mem_cons.mp ha with eq | hpre
            · subst a
              exact Or.inl (Or.inr (by omega))
            · exact Or.inr ⟨_,hpre,pa,id⟩
        · have hfree : j ∉ v.kids := others v (by simp) hv
          have bit : (BitSelection.mask v.kids 0).testBit j = false := by
            cases hh' : (BitSelection.mask v.kids 0).testBit j with
            | false => rfl
            | true => exact False.elim (hfree (by simpa using (BitSelection.membership _ _ _).mp hh'))
          constructor
          · change (used ||| BitSelection.mask v.kids 0).testBit j = false
            simp [Nat.testBit_or,hu,bit]
          · exact fun a ha => others a (by simp [ha])

end CodeWhale44.Selector

namespace CodeWhale44.UnitarySources

def term (n q : ℕ) := 1 + q^(n.factorization q)

/-- An odd divisor of one component of the unitary product divides n. -/
theorem divides_number {n q d : ℕ}
    (balance : (∏ p ∈ n.primeFactors, term n p) = 2*n)
    (hq : q ∈ n.primeFactors) (child : d ∣ term n q) (odd : d.Coprime 2) : d ∣ n := by
  apply odd.dvd_of_dvd_mul_left
  rw [←balance]
  exact child.trans (Finset.dvd_prod_of_mem (term n) hq)

/-- An odd factor that occurs only once in n cannot occur in the components
of two different source primes. -/
theorem unique_source {n p q d : ℕ}
    (balance : (∏ s ∈ n.primeFactors, term n s) = 2*n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (dp : d ∣ term n p) (dq : d ∣ term n q)
    (odd : d.Coprime 2) (simple : ¬ d^2 ∣ n) : p = q := by
  by_contra ne
  have incl : ({p,q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hq
  have pair := Finset.prod_dvd_prod_of_subset {p,q} n.primeFactors (term n) incl
  rw [Finset.prod_insert (by simpa using ne),Finset.prod_singleton,balance] at pair
  apply simple
  apply (odd.pow_left 2).dvd_of_dvd_mul_left
  rw [pow_two]
  exact (Nat.mul_dvd_mul dp dq).trans pair

theorem simple_supplies {n q d : ℕ}
    (balance : (∏ p ∈ n.primeFactors, term n p) = 2*n)
    (hq : q ∈ n.primeFactors) (power : n.factorization q = 1)
    (child : d ∣ q+1) (odd : d.Coprime 2) : d ∣ n :=
  divides_number balance hq (by simpa [term,power,Nat.add_comm] using child) odd

/-- The factor of two in an odd prime's successor makes every odd child
strictly smaller and gives the gap used by the high-prime sum. -/
theorem child_size {q d : ℕ} (even : 2 ∣ q+1) (odd : d.Coprime 2) (child : d ∣ q+1) :
    2*d ≤ q+1 := by
  obtain ⟨t,ht⟩ := even
  have dt : d ∣ t := odd.dvd_of_dvd_mul_left (ht ▸ child)
  have pos : 0 < t := by omega
  have le := Nat.le_of_dvd pos dt
  omega

/-- Successors of actual simple primes cannot repeat a simple odd factor. -/
theorem child_squarefree {n q d : ℕ}
    (balance : (∏ p ∈ n.primeFactors, term n p) = 2*n)
    (hq : q ∈ n.primeFactors) (power : n.factorization q = 1)
    (odd : d.Coprime 2) (simple : ¬ d^2 ∣ n) : ¬ d^2 ∣ q+1 :=
  fun child => simple (simple_supplies balance hq power child (odd.pow_left 2))

end CodeWhale44.UnitarySources

namespace CodeWhale44.SuccessorFactor

/-- A prime divisor with square excluded occurs exactly once. -/
theorem valuation_one {n p : Nat} (n0 : n ≠ 0) (hp : p.Prime) (hd : p ∣ n)
    (sq : ¬p^2 ∣ n) : n.factorization p = 1 := by
  have h := hp.factorization_pos_of_dvd n0 hd
  have lt : ¬2 ≤ n.factorization p := fun le => sq ((hp.pow_dvd_iff_le_factorization n0).mpr le)
  omega

/-- For an ordered covering list, isolating the exceptional factors 2 and Z
leaves a product of a sublist, provided every other prime divisor is simple. -/
theorem split {w Z : Nat} (w0 : w ≠ 0) (z2 : Z ≠ 2) (ps : List Nat) (nd : ps.Nodup)
    (cover : ∀ p ∈ w.primeFactors, p ≠ 2 → p ≠ Z → p ∈ ps ∧ ¬p^2 ∣ w) :
    ∃ ds : List Nat, ds.Sublist ps ∧
      w = 2^(w.factorization 2) * Z^(w.factorization Z) * ds.prod := by
  let U := (w.primeFactors.erase 2).erase Z
  let ds := ps.filter (fun p => decide (p ∈ U))
  have dn : ds.Nodup := nd.filter _
  have eq : ds.toFinset = U := by
    ext p
    simp only [ds,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    constructor
    · exact And.right
    · intro hm
      obtain ⟨nz,nt,hs⟩ : p ≠ Z ∧ p ≠ 2 ∧ p ∈ w.primeFactors := by simpa [U] using hm
      exact ⟨(cover p hs nt nz).1,hm⟩
  have exps : ∀ p ∈ U, w.factorization p = 1 := by
    intro p hm
    obtain ⟨nz,nt,hs⟩ : p ≠ Z ∧ p ≠ 2 ∧ p ∈ w.primeFactors := by simpa [U] using hm
    exact valuation_one w0 (Nat.prime_of_mem_primeFactors hs) (Nat.dvd_of_mem_primeFactors hs) (cover p hs nt nz).2
  have tail : (∏ p ∈ U, p^(w.factorization p)) = ds.prod := by
    calc
      _ = ∏ p ∈ U, p := Finset.prod_congr rfl (fun p hp => by rw [exps p hp,pow_one])
      _ = ds.prod := by rw [←eq]; simpa using (List.prod_toFinset id dn)
  let A := insert 2 (insert Z U)
  have uf : w.primeFactors ⊆ A := by
    intro p hp
    by_cases c : p = 2
    · simp [A,c]
    by_cases h : p = Z
    · simp [A,h]
    simp [A,U,c,h,hp]
  have full : (∏ p ∈ A, p^(w.factorization p)) = w := by
    have extend := Finset.prod_subset (f := fun p => p^(w.factorization p)) uf (by
      intro p _ hp
      have hz : w.factorization p = 0 := by
        by_contra nz
        exact hp (Finsupp.mem_support_iff.mpr nz)
      simp [hz])
    rw [←extend]
    exact Nat.prod_factorization_pow_eq_self w0
  have t : 2 ∉ insert Z U := by simp [U,Ne.symm z2]
  have z : Z ∉ U := by simp [U]
  rw [show A = insert 2 (insert Z U) from rfl, Finset.prod_insert t,Finset.prod_insert z,tail] at full
  exact ⟨ds,List.filter_sublist,by simpa [Nat.mul_assoc] using full.symm⟩

end CodeWhale44.SuccessorFactor

namespace CodeWhale44.ActualLow

open LowClosure EdgeFacts UnitarySources

abbrev ordinary (q : Nat) := q ≠ 2 ∧ q ≠ 65537 ∧ q ≠ 2478250459649 ∧ q ≠ 9113387193240421672340993
def occupied : List Nat := [3,5,7,19,31,607]

/-- Hypotheses for low simple primes in the extra-prime case of the registered reduction. -/
structure Data (n : Nat) : Prop where
  nonzero : n ≠ 0
  balance : (∏ p ∈ n.primeFactors, term n p) = 2*n
  simple : ∀ p, p.Prime → ordinary p → p ≤ 10^16 → ¬ p^2 ∣ n
  seedsDivide : ∀ p ∈ seeds, p ∣ n
  low : ∀ p, p.Prime → p ∣ n → ¬p^2 ∣ n → p < 41348 → p = 2 ∨ p ∈ seeds
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in

theorem exponent {n p : Nat} (D : Data n) (hp : p.Prime) (hn : p ∣ n) (ho : ordinary p) (below : p ≤ 10^16) :
    n.factorization p = 1 :=
  SuccessorFactor.valuation_one D.nonzero hp hn (D.simple p hp ho below)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in

theorem seed_facts {p : Nat} (h : p ∈ seeds) : p.Prime ∧ ordinary p ∧ p < 41348 ∧ p ∈ nodes := by
  constructor
  · simp [seeds] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · have checked : seeds.all (fun s => decide (ordinary s ∧ s < 41348 ∧ s ∈ nodes)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp checked p h)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in

theorem occupies {r : Nat} (hr : r ∈ occupied) :
    ∃ s ∈ seeds, r ∣ s+1 ∧ r ∈ seeds := by
  have cert : occupied.all (fun r => seeds.any (fun s => decide (r ∣ s+1 ∧ r ∈ seeds))) = true := by decide +kernel
  simpa only [List.any_eq_true,decide_eq_true_eq] using List.all_eq_true.mp cert r hr
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in

theorem source {n q : Nat} (D : Data n) (hq : q.Prime) (hn : q ∣ n) (ho : ordinary q)
    (below : q ≤ 10^16) (floor : 41348 ≤ q) {r : Nat} (hr : r ∈ occupied) : ¬ r ∣ q+1 := by
  intro child
  obtain ⟨s,hs,dvd,rs⟩ := occupies hr
  obtain ⟨sp,so,slt,_⟩ := seed_facts hs
  obtain ⟨rp,ro,rlt,_⟩ := seed_facts rs
  have sm := Nat.mem_primeFactors.mpr ⟨sp,D.seedsDivide _ hs,D.nonzero⟩
  have qm := Nat.mem_primeFactors.mpr ⟨hq,hn,D.nonzero⟩
  have eq := unique_source D.balance sm qm
    (by simpa [term,exponent D sp (D.seedsDivide _ hs) so (by omega),Nat.add_comm] using dvd)
    (by simpa [term,exponent D hq hn ho below,Nat.add_comm] using child)
    ((rp.odd_of_ne_two ro.1).coprime_two_right) (D.simple _ rp ro (by omega))
  omega
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in

theorem seed_or_223 {r : Nat} (seed : r ∈ seeds) (small : r ≤ 2017) (available : r ∉ occupied) : r = 223 := by
  simp [seeds] at seed
  simp [occupied] at available
  omega
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in

theorem covers {n : Nat} (D : Data n) (q : Nat) (pq : q.Prime) (nq : q ∣ n)
    (oq : ordinary q) (below : q ≤ 10^16) : q ∈ nodes := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases little : q < 41348
    · exact (seed_facts ((D.low q pq nq (D.simple _ pq oq below) little).resolve_left oq.1)).2.2.2
    have fl : 41348 ≤ q := by omega
    have qodd := pq.odd_of_ne_two oq.1
    have even : 2 ∣ q+1 := by obtain ⟨a,h⟩ := qodd; omega
    have e := exponent D pq nq oq below
    have qm := Nat.mem_primeFactors.mpr ⟨pq,nq,D.nonzero⟩
    have supplies {r : Nat} (pr : r.Prime) (two : r ≠ 2) (rd : r ∣ q+1) : r ∣ n :=
      simple_supplies D.balance qm e rd (pr.odd_of_ne_two two).coprime_two_right
    have free {r : Nat} (rd : r ∣ q+1) : r ∉ occupied := fun oc => source D pq nq oq below fl oc rd
    have noP := ExactTriple.no_low_supplier pq qodd below (by
      intro r pr two sm rd
      have ord : ordinary r := ⟨two,by omega,by omega,by omega⟩
      exact seed_or_223 ((D.low _ pr (supplies pr two rd) (D.simple _ pr ord (by omega)) (by omega)).resolve_left two) sm (free rd))
    have parentsNodup : parents.Nodup :=
      (List.isChain_iff_pairwise.mp (by decide +kernel : parents.IsChain (· < ·))).imp (fun h => Nat.ne_of_lt h)
    have factors := SuccessorFactor.split (w := q+1) (Z := 65537) (by omega) (by decide) parents parentsNodup (by
      intro r hm two notZ
      have pr := Nat.prime_of_mem_primeFactors hm
      have rd := Nat.dvd_of_mem_primeFactors hm
      have rn := supplies pr two rd
      have odd := (pr.odd_of_ne_two two).coprime_two_right
      have half := child_size even odd rd
      have ord : ordinary r := ⟨two,notZ,fun eq => noP (eq ▸ rd),by omega⟩
      have label := ih r (by omega) pr rn ord (by omega)
      exact ⟨by simpa [parents,occupied] using And.intro label (free rd),
        child_squarefree D.balance qm e odd (D.simple _ pr ord (by omega))⟩)
    obtain ⟨ds,hs,eq⟩ := factors
    let j := (q+1).factorization 2
    let k := (q+1).factorization 65537
    have jpos : 1 ≤ j := Nat.prime_two.factorization_pos_of_dvd (by omega) even
    have jb : 2^j ≤ q+1 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (q+1) 2)
    have kb : 65537^k ≤ q+1 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (q+1) 65537)
    have jcap : j ≤ 53 := by
      by_contra! more
      have hi := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show 54 ≤ j by omega)
      norm_num at hi
      omega
    have kcap : k < 4 := by
      by_contra! more
      have hi := Nat.pow_le_pow_right (by decide : 0 < (65537:Nat)) more
      norm_num at hi
      omega
    have size : ds.prod ≤ cap/2 := by
      have two : 2 ≤ 2^j := by simpa using Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) jpos
      have pos : 0 < 65537^k := by positivity
      have coeff : 2 ≤ 2^j * 65537^k := two.trans (Nat.le_mul_of_pos_right _ pos)
      have hd := Nat.mul_le_mul_right ds.prod coeff
      change q+1 = 2^j * 65537^k * ds.prod at eq
      rw [←eq] at hd
      unfold cap
      omega
    have mod3 : q % 3 ≠ 2 := by
      intro mod
      exact free (show 3 ∣ q+1 by omega) (by decide)
    exact captures pq fl mod3 oq.2.1 oq.2.2.1 oq.2.2.2 hs rfl size jpos jcap kcap
      (by unfold cap; omega) eq

end CodeWhale44.ActualLow

namespace CodeWhale44.ActualSelector

open LowClosure EdgeFacts ActualLow UnitarySources
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in

theorem label_manifest {p : Nat} (hm : p ∈ nodes) :
    3 ≤ p ∧ p ≤ 10^16 ∧ p%2 = 1 ∧ ordinary p := by
  have cert : nodes.all (fun p => decide (3 ≤ p ∧ p ≤ 10^16 ∧ p%2 = 1 ∧ ordinary p)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp cert p hm)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in

theorem id_label {j : Nat} (h : j < 771) : number j ∈ nodes := by
  have bound : j < nodeArray.size := by simpa only [show nodeArray.size = 771 by decide +kernel] using h
  have b : j < nodes.length := by simpa [nodeArray] using bound
  change (nodes.toArray[j]?).getD 0 ∈ _
  simpa [List.getElem?_eq_getElem b] using nodes.getElem_mem b
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in

theorem label_prime {n p : Nat} (D : Data n) (hm : p ∈ nodes) (hd : p ∣ n) : p.Prime := by
  obtain ⟨lo,hi,-,-⟩ := label_manifest hm
  apply prime_of_covered hm (by omega) hd
  intro r hr rn rp
  by_cases reg : ordinary r
  · exact Or.inl (covers D r hr rn reg (by omega))
  · right
    simp only [ordinary,not_and_or,not_not] at reg
    rcases reg with rfl | rfl | rfl | rfl <;> decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in

theorem entry_label {e : Entry} (he : e ∈ entries) : e.p ∈ nodes := by
  have h : e.p ∈ entries.map Entry.p := List.mem_map_of_mem he
  rw [placed] at h
  exact (List.mem_filter.mp h).1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in

theorem order_id : entries.Pairwise (fun a b => a.id < b.id) :=
  List.isChain_iff_pairwise.mp (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in

theorem order_p : entries.Pairwise (fun a b => a.p < b.p) :=
  List.isChain_iff_pairwise.mp (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in

theorem ids : entries.map Entry.id = List.range' 10 761 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in

theorem early {j : Nat} {pre tail : List Entry} {e : Entry}
    (s : entries = pre ++ e::tail) (lo : 10 ≤ j) (hi : j < e.id) : ∃ a ∈ pre, a.id = j := by
  have hE : e ∈ entries := by simp [s]
  have eId : e.id ∈ List.range' 10 761 := ids ▸ (List.mem_map_of_mem hE : e.id ∈ entries.map Entry.id)
  obtain ⟨i,ile,ei⟩ := List.mem_range'.mp eId
  have je : j ∈ List.range' 10 761 := List.mem_range'.mpr ⟨j-10,by omega,by omega⟩
  rw [←ids,List.mem_map] at je
  obtain ⟨a,ha,aj⟩ := je
  have ordered := order_id
  rw [s,List.pairwise_append,List.pairwise_cons] at ordered
  rcases List.mem_append.mp (s ▸ ha) with hpre | hrest
  · exact ⟨a,hpre,aj⟩
  · rcases List.mem_cons.mp hrest with rfl | ht
    · omega
    · have := ordered.2.1.1 a ht
      omega
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in

theorem select_ready {n : Nat} (D : Data n) : Selector.ready entries (fun p => decide (p ∣ n)) 1023 95 := by
  intro pre e rest split chosen j child
  have dn := of_decide_eq_true chosen
  have cur : e ∈ entries := by simp [split]
  have edges := actual_edges cur
  obtain ⟨je,div⟩ := edges.2.2.2 j child
  have ep := label_prime D (entry_label cur) dn
  have eo := (label_manifest (entry_label cur)).2.2.2
  have ee := exponent D ep dn eo (label_manifest (entry_label cur)).2.1
  have em := Nat.mem_primeFactors.mpr ⟨ep,dn,D.nonzero⟩
  have bound : entries.all (fun a => decide (a.id < 771)) = true := by decide +kernel
  have el : e.id < 771 := of_decide_eq_true (List.all_eq_true.mp bound _ cur)
  have jm := id_label (lt_trans je el)
  have mf := label_manifest jm
  have odd : (number j).Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr mf.2.2.1)
  have jd := simple_supplies D.balance em ee div odd
  have jp := label_prime D jm jd
  constructor
  · by_cases small : j < 10
    · left
      interval_cases j <;> decide
    · right
      obtain ⟨a,ha,id⟩ := early split (by omega) je
      have al := actual_edges (show a ∈ entries by simp [split,ha])
      exact ⟨a,ha,decide_eq_true (by simpa [←al.1,id] using jd),id⟩
  · constructor
    · by_contra! bad
      have jt : j < 7 := by
        by_contra! ge
        exact bad (Nat.testBit_lt_two_pow ((by decide : 95 < 2^7).trans_le (Nat.pow_le_pow_right (by decide) ge)))
      have occ : number j ∈ occupied := by
        interval_cases j <;> first | decide +kernel | exact False.elim (bad (by decide))
      exact source D ep dn eo (label_manifest (entry_label cur)).2.1 (by have := edges.2.1; omega) occ div
    · intro a ha sel ac
      have an := of_decide_eq_true sel
      have ae : a ∈ entries := by simp [split,ha]
      have ad := ((actual_edges ae).2.2.2 j ac).2
      have ap := label_prime D (entry_label ae) an
      have ao := (label_manifest (entry_label ae)).2.2.2
      have am := Nat.mem_primeFactors.mpr ⟨ap,an,D.nonzero⟩
      have eq := unique_source D.balance am em
        (by simpa [term,exponent D ap an ao (label_manifest (entry_label ae)).2.1,Nat.add_comm] using ad)
        (by simpa [term,ee,Nat.add_comm] using div) odd (D.simple _ jp mf.2.2.2 mf.2.1)
      have op := order_p
      rw [split,List.pairwise_append] at op
      have lt := op.2.2 a ha e (by simp)
      omega

end CodeWhale44.ActualSelector

namespace CodeWhale44.ActualEnclosure

open ActualLow ActualSelector EdgeFacts LowClosure

def chosen (n : Nat) := entries.filter (fun e => decide (e.p ∣ n))

def low (n : Nat) := ((chosen n).map Entry.p).toFinset

theorem members {p n : Nat} : p ∈ low n ↔ p ∈ nodes ∧ p ∉ seeds ∧ p ∣ n := by
  change p ∈ ((entries.filter _).map Entry.p).toFinset ↔ _
  rw [List.mem_toFinset]
  have rows : p ∈ entries.map Entry.p ↔ p ∈ nodes ∧ p ∉ seeds := by rw [placed]; simp
  simp only [List.mem_map,List.mem_filter,decide_eq_true_eq] at rows ⊢
  constructor
  · rintro ⟨e,⟨hm,hd⟩,rfl⟩
    have h := rows.mp ⟨_,hm,rfl⟩
    exact ⟨h.1,h.2,hd⟩
  · rintro ⟨hm,ns,hd⟩
    obtain ⟨e,he,rfl⟩ := rows.mpr ⟨hm,ns⟩
    exact ⟨_,⟨he,hd⟩,rfl⟩

theorem actual {p n : Nat} (D : Data n) : p ∈ low n ↔
    p.Prime ∧ p ∣ n ∧ ordinary p ∧ p ∉ seeds ∧ p ≤ 10^16 := by
  rw [members]
  constructor
  · rintro ⟨hm,ns,hd⟩
    have mf := label_manifest hm
    exact ⟨label_prime D hm hd,hd,mf.2.2.2,ns,mf.2.1⟩
  · rintro ⟨hp,hd,ho,ns,sm⟩
    exact ⟨covers D _ hp hd ho sm,ns,hd⟩

theorem large {p n : Nat} (h : p ∈ low n) : 100000 ≤ p := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  exact (actual_edges (List.mem_filter.mp he).1).2.1

theorem low_nodup (n : Nat) : ((chosen n).map Entry.p).Nodup := by
  apply List.pairwise_map.mpr
  exact (order_p.sublist (by apply List.filter_sublist)).imp (fun h => Nat.ne_of_lt h)

theorem card (n : Nat) : (low n).card ≤ 761 := by
  rw [low,List.toFinset_card_of_nodup (low_nodup _),List.length_map,←count]
  exact List.length_filter_le ..

theorem attains {n : Nat} (D : Data n) : LowSearch.Attains LowSearch.rows 1023 95
    (∑ p ∈ low n, LowSearch.weight p) := by
  have sel := Selector.realize entries (fun p => decide (p ∣ n)) 1023 95 (select_ready D)
  rw [←CheckedEnclosure.same_entries]
  unfold low
  rw [List.sum_toFinset _ (low_nodup n),List.map_map]
  exact sel

end CodeWhale44.ActualEnclosure

namespace CodeWhale44.SmoothMass

abbrev Z : Nat := 65537
abbrev P : Nat := 2478250459649
abbrev R : Nat := 9113387193240421672340993
abbrev M : Nat := 10^16

def core : Finset Nat := {Z,P,R}
def small : Finset Nat := {1,Z,Z^2,Z^3,P}
def marks : Finset Nat := {Z^4,Z*P,P^2,R}
def Smooth (u : Nat) : Prop := u ≠ 0 ∧ ∀ r : Nat, r.Prime → r ∣ u → r ∈ core
def Budget := ∀ U : Finset Nat, (∀ u ∈ U, Smooth u) → ∑ u ∈ U, (1:ℚ)/u ≤ 2
set_option maxRecDepth 10000 in

theorem product {u : Nat} (hu : Smooth u) :
    u = Z^(u.factorization Z) * P^(u.factorization P) * R^(u.factorization R) := by
  have sub : u.primeFactors ⊆ core := fun p hp => hu.2 _ (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have eq := Finset.prod_subset (f := fun p => p^(u.factorization p)) sub (by
    intro p _ hp
    have zero : u.factorization p = 0 := by by_contra h; exact hp (Finsupp.mem_support_iff.mpr h)
    simp [zero])
  have factor : (∏ p ∈ u.primeFactors, p^(u.factorization p)) = u := Nat.prod_factorization_pow_eq_self hu.1
  calc
    u = _ := factor.symm.trans eq
    _ = _ := by simp [core,Nat.mul_assoc]
set_option maxRecDepth 10000 in

theorem classify {u : Nat} (hu : Smooth u) : u ∈ small ∨ ∃ b ∈ marks, b ∣ u := by
  by_cases rr : R ∣ u
  · exact Or.inr ⟨R,by decide,rr⟩
  by_cases zz : Z^4 ∣ u
  · exact Or.inr ⟨Z^4,by decide,zz⟩
  by_cases pp : P^2 ∣ u
  · exact Or.inr ⟨P^2,by decide,pp⟩
  by_cases zp : Z*P ∣ u
  · exact Or.inr ⟨Z*P,by decide,zp⟩
  left
  have zr := Nat.factorization_eq_zero_of_not_dvd rr
  have kz : u.factorization Z ≤ 3 := by
    by_contra! h
    exact zz ((pow_dvd_pow Z h).trans (Nat.ordProj_dvd u Z))
  have kp : u.factorization P ≤ 1 := by
    by_contra! h
    exact pp ((pow_dvd_pow P h).trans (Nat.ordProj_dvd u P))
  have h := product hu
  rw [zr,pow_zero,mul_one] at h
  interval_cases a : u.factorization Z <;> interval_cases b : u.factorization P <;>
    subst u <;> first | decide +kernel | exact False.elim (zp (by decide +kernel))
set_option maxRecDepth 10000 in

theorem multiples {T : Finset Nat} {b : Nat} (b0 : 0 < b)
    (sm : ∀ u ∈ T, Smooth u) (div : ∀ u ∈ T, b ∣ u) (budget : Budget) :
    ∑ u ∈ T, (1:ℚ)/u ≤ 2/b := by
  let f u := u/b
  have prod {u : Nat} (hu : u ∈ T) : f u*b = u := Nat.div_mul_cancel (div u hu)
  have inj : Set.InjOn f (T : Set Nat) := by
    intro x hx y hy h
    rw [←prod hx,←prod hy,h]
  have mass := budget (T.image f) (by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    constructor
    · intro z
      exact (sm u hu).1 ((prod hu).symm.trans (by simp [z]))
    · intro r pr d
      apply (sm u hu).2 r pr
      exact d.trans ⟨b,(prod hu).symm⟩)
  rw [Finset.sum_image inj] at mass
  have bq : (0:ℚ) < b := by exact_mod_cast b0
  apply (le_div_iff₀ bq).mpr
  rw [Finset.sum_mul]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) mass
  intro u hu
  have up := (sm u hu).1
  have f0 : f u ≠ 0 := by intro h; exact up ((prod hu).symm.trans (by simp [h]))
  have eq : (f u:ℚ)*(b:ℚ) = (u:ℚ) := by exact_mod_cast prod hu
  rw [←eq]
  field_simp
set_option maxRecDepth 10000 in

theorem large_mass (T : Finset Nat) (sm : ∀ u ∈ T, Smooth u)
    (big : ∀ u ∈ T, u ∉ small) (budget : Budget) :
    ∑ u ∈ T, (1:ℚ)/u ≤ 2*(1/(Z:ℚ)^4 + 1/((Z:ℚ)*P) + 1/(P:ℚ)^2 + 1/(R:ℚ)) := by
  classical
  choose b hb using fun u (hu : u ∈ T) => (classify (sm u hu)).resolve_left (big u hu)
  let tag (u : Nat) := if hu : u ∈ T then b u hu else 1
  have hm : ∀ u ∈ T, tag u ∈ marks := fun u hu => by simpa [tag,hu] using (hb u hu).1
  have dt : ∀ u ∈ T, tag u ∣ u := fun u hu => by simpa [tag,hu] using (hb u hu).2
  rw [←Finset.sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ k ∈ marks, (2:ℚ)/k := by
      apply Finset.sum_le_sum
      intro k hk
      have pos : 0 < k := by simp [marks] at hk; rcases hk with rfl | rfl | rfl | rfl <;> decide
      apply multiples pos (fun u hu => sm u (Finset.mem_filter.mp hu).1) _ budget
      intro u hu
      obtain ⟨h,eq⟩ := Finset.mem_filter.mp hu
      exact eq ▸ dt u h
    _ = _ := by norm_num [marks,Z,P,R]

end CodeWhale44.SmoothMass

namespace CodeWhale44.DyadicRoots

open SparseSuppliers SmoothMass

theorem fibre (F : Finset Nat) (u b : Nat) (floor : ∀ q ∈ F, b ≤ q+1) (hb : 3 ≤ b)
    (power : ∀ q ∈ F, ∃ j : Nat, q+1=2^j*u) :
    ∑ q ∈ F, (2:ℚ)/((q:ℚ)-1) ≤ 4/((b:ℚ)-2) := by
  let W := F.image (fun q => q+1)
  have h := doubling_sum W b hb (by
    intro w hw
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
    exact floor _ hq) (by
    intro w hw y hy lt
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hy
    exact dyadic_gap (power q hq) (power r hr) lt)
  unfold W at h
  rw [Finset.sum_image (by intro a _ b _ eq; simp at eq; exact eq)] at h
  simpa only [Nat.cast_add,Nat.cast_one,show ∀ q : ℚ, q+1-2=q-1 by intro q; ring] using h

theorem smooth_bound (F : Finset Nat) (large : ∀ q ∈ F, M < q)
    (part : Nat → Nat) (pow : ∀ q ∈ F, ∃ j : Nat, q+1=2^(j+1)*part q)
    (sm : ∀ q ∈ F, Smooth (part q)) (budget : Budget) :
    ∑ q ∈ F, (2:ℚ)/((q:ℚ)-1) ≤ 5*(4/((M:ℚ)-2)) +
      8*(1/(Z:ℚ)^4 + 1/((Z:ℚ)*P) + 1/(P:ℚ)^2 + 1/(R:ℚ)) := by
  let U := F.image part
  have usable : ∀ u ∈ U, Smooth u := by
    intro u hu
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hu
    exact sm q hq
  have ub : ∑ q ∈ F, (2:ℚ)/((q:ℚ)-1) ≤
      ∑ u ∈ U, if u ∈ small then 4/((M:ℚ)-2) else 4/(u:ℚ) := by
    rw [←Finset.sum_fiberwise_of_maps_to (fun q hq => (Finset.mem_image_of_mem part hq : part q ∈ U))]
    apply Finset.sum_le_sum
    intro u hu
    let V := F.filter (fun q => part q = u)
    have div : ∀ q ∈ V, ∃ j : Nat, q+1 = 2^(j+1)*u := by
      intro q hq
      obtain ⟨h,eq⟩ := Finset.mem_filter.mp hq
      simpa only [eq] using pow q h
    have dyad : ∀ q ∈ V, ∃ k : Nat, q+1 = 2^k*u := by
      intro q hq
      obtain ⟨j,hh⟩ := div q hq
      exact ⟨j+1,hh⟩
    by_cases us : u ∈ small
    · rw [if_pos us]
      exact fibre V u M (fun q hq => by have := large _ (Finset.mem_filter.mp hq).1; omega) (by decide) dyad
    · rw [if_neg us]
      have un := (usable _ hu).1
      have u1 : u ≠ 1 := fun eq => us (eq ▸ (by decide : 1 ∈ small))
      have u2 : 2 ≤ u := by omega
      have h := fibre V u (2*u) (by
        intro q hq
        obtain ⟨j,eq⟩ := div q hq
        have two : 2 ≤ (2:Nat)^(j+1) := by
          simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 1≤j+1 by omega))
        rw [eq]
        exact Nat.mul_le_mul_right u two) (by omega) dyad
      apply h.trans
      push_cast
      have uq : (2:ℚ) ≤ u := by exact_mod_cast u2
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  apply ub.trans
  rw [Finset.sum_ite]
  have hc : (U.filter (fun u => u ∈ small)).card ≤ 5 :=
    (Finset.card_le_card (show U.filter (fun u => u ∈ small) ⊆ small from fun _ h => (Finset.mem_filter.mp h).2)).trans (by decide)
  have left : ∑ _u ∈ U.filter (fun u => u ∈ small), (4:ℚ)/((M:ℚ)-2) ≤ 5*(4/((M:ℚ)-2)) := by
    rw [Finset.sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by norm_num [M])
  have right := large_mass (U.filter (fun u => u ∉ small)) (fun u hu => usable u (Finset.mem_filter.mp hu).1)
    (fun _ hu => (Finset.mem_filter.mp hu).2) budget
  have mult := mul_le_mul_of_nonneg_left right (by norm_num : (0:ℚ) ≤ 4)
  rw [Finset.mul_sum] at mult
  simp only [←mul_div_assoc,mul_one] at mult
  rw [←mul_assoc] at mult
  exact add_le_add left (by simpa only [show (4:ℚ)*2=8 by norm_num] using mult)

end CodeWhale44.DyadicRoots

namespace CodeWhale44.PrimePartition

open LowClosure EdgeFacts ActualLow ActualSelector UnitarySources

def L (n : Nat) := nodes.toFinset.filter (fun q => q ∣ n)
def H (n : Nat) := n.primeFactors.filter (fun q => 10^16 < q ∧ ordinary q ∧ ¬q^2 ∣ n)

theorem mem_L {n p : Nat} : p ∈ L n ↔ p ∈ nodes ∧ p ∣ n := by simp [L]

theorem low_actual {n p : Nat} (D : Data n) : p ∈ L n ↔
    p.Prime ∧ p ∣ n ∧ ordinary p ∧ p ≤ 10^16 := by
  rw [mem_L]
  constructor
  · rintro ⟨hm,hd⟩
    have mf := label_manifest hm
    exact ⟨label_prime D hm hd,hd,mf.2.2.2,mf.2.1⟩
  · rintro ⟨hp,hd,o,sm⟩
    exact ⟨covers D p hp hd o sm,hd⟩

theorem high_actual {n p : Nat} (D : Data n) : p ∈ H n ↔
    p.Prime ∧ p ∣ n ∧ ordinary p ∧ ¬p^2 ∣ n ∧ 10^16 < p := by
  simp only [H,Finset.mem_filter,Nat.mem_primeFactors]
  have := D.nonzero
  tauto

def lowInternal (n : Nat) := (L n).filter (fun q => ∃ r ∈ L n, r ∣ q+1)

def seedRoots : Finset Nat := {3,7,31,8191}
def emptyRows := entries.filter (fun v => v.kids.isEmpty)
def leafLabels := seedRoots ∪ (emptyRows.map Entry.p).toFinset

theorem leaf_count : leafLabels.card ≤ 17 := by
  have m := Finset.card_union_le seedRoots (emptyRows.map Entry.p).toFinset
  apply m.trans
  have a : seedRoots.card = 4 := by decide
  have b : (emptyRows.map Entry.p).toFinset.card ≤ 13 := by
    refine ((emptyRows.map Entry.p).toFinset_card_le).trans ?_
    rw [List.length_map]
    exact le_of_eq root_count
  omega

theorem seed_leaf {q : Nat} (hq : q ∈ seeds) (no : ∀ r ∈ seeds, ¬r ∣ q+1) : q ∈ seedRoots := by
  have cert : seeds.all (fun s => decide (s ∈ seedRoots) || seeds.any (fun r => decide (r ∣ s+1))) = true := by decide +kernel
  have h := List.all_eq_true.mp cert q hq
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at h
  exact h.elim id (fun ⟨_,hm,div⟩ => False.elim (no _ hm div))

theorem low_leaf_count {n : Nat} (D : Data n) : ((L n) \ lowInternal n).card ≤ 17 := by
  apply (Finset.card_le_card (show (L n) \ lowInternal n ⊆ leafLabels from ?_)).trans leaf_count
  intro q h
  obtain ⟨qm,not⟩ := Finset.mem_sdiff.mp h
  have no (r : Nat) (hm : r ∈ L n) : ¬r ∣ q+1 := fun d => not (Finset.mem_filter.mpr ⟨qm,r,hm,d⟩)
  obtain ⟨qn,qd⟩ := mem_L.mp qm
  by_cases seed : q ∈ seeds
  · apply Finset.mem_union_left
    exact seed_leaf seed (fun r hr => no r (mem_L.mpr ⟨(seed_facts hr).2.2.2,D.seedsDivide _ hr⟩))
  · apply Finset.mem_union_right
    have yes : q ∈ entries.map Entry.p := by rw [placed]; simpa [qn] using seed
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp yes
    have kids : e.kids = [] := by
      by_contra k
      obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ k
      have ed := actual_edges he
      obtain ⟨lt,rd⟩ := ed.2.2.2 j hj
      have bound : entries.all (fun a => decide (a.id < 771)) = true := by decide +kernel
      have el : e.id < 771 := of_decide_eq_true (List.all_eq_true.mp bound _ he)
      have jm := id_label (lt_trans lt el)
      have mf := label_manifest jm
      have pr := label_prime D qn qd
      have simple := exponent D pr qd (label_manifest qn).2.2.2 (label_manifest qn).2.1
      have odd : (number j).Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr mf.2.2.1)
      have dn := simple_supplies D.balance (Nat.mem_primeFactors.mpr ⟨pr,qd,D.nonzero⟩) simple rd odd
      exact no _ (mem_L.mpr ⟨jm,dn⟩) rd
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (f := Entry.p) (List.mem_filter.mpr ⟨he,by simp [kids]⟩))

end CodeWhale44.PrimePartition

namespace CodeWhale44.ActualHigh

open ActualLow PrimePartition UnitarySources SmoothMass DyadicRoots SparseSuppliers

def Active (n p : Nat) := p.Prime ∧ p ∣ n ∧ ordinary p ∧ ¬p^2 ∣ n

theorem validL {n p : Nat} (D : Data n) (h : p ∈ L n) : Active n p := by
  obtain ⟨a,b,c,sm⟩ := (low_actual D).mp h
  exact ⟨a,b,c,D.simple _ a c sm⟩

theorem validH {n p : Nat} (D : Data n) (h : p ∈ H n) : Active n p := by
  obtain ⟨a,b,c,sq,_⟩ := (high_actual D).mp h
  exact ⟨a,b,c,sq⟩

theorem single {n p q d : Nat} (D : Data n) (pa : Active n p) (qa : Active n q) (da : Active n d)
    (dp : d ∣ p+1) (dq : d ∣ q+1) : p = q := by
  have pm := Nat.mem_primeFactors.mpr ⟨pa.1,pa.2.1,D.nonzero⟩
  have qm := Nat.mem_primeFactors.mpr ⟨qa.1,qa.2.1,D.nonzero⟩
  exact unique_source D.balance pm qm
    (by simpa [term,SuccessorFactor.valuation_one D.nonzero pa.1 pa.2.1 pa.2.2.2,Nat.add_comm] using dp)
    (by simpa [term,SuccessorFactor.valuation_one D.nonzero qa.1 qa.2.1 qa.2.2.2,Nat.add_comm] using dq)
    (da.1.odd_of_ne_two da.2.2.1.1).coprime_two_right da.2.2.2

def I (n : Nat) := (H n).filter (fun q => ∃ r ∈ H n, r ∣ q+1)
def roots (n : Nat) := (H n) \ I n
def cross (n : Nat) := (roots n).filter (fun q => ∃ r ∈ L n, r ∣ q+1)
def pure (n : Nat) := (roots n) \ cross n

theorem root_sum {n : Nat} (D : Data n) :
    ∑ q ∈ H n, (1:ℚ)/q ≤ ∑ q ∈ roots n, 2/((q:ℚ)-1) := by
  classical
  choose c hc using fun q (hq : q ∈ I n) => (Finset.mem_filter.mp hq).2
  let child (q : Nat) := if h : q ∈ I n then c q h else 1
  have props : ∀ q ∈ I n, child q ∈ H n ∧ child q ∣ q+1 := fun q h => by simpa [child,h] using hc q h
  have sub : I n ⊆ H n := Finset.filter_subset ..
  apply root_bound sub (fun _ h => (validH D h).1.two_le) child (fun q h => (props q h).1)
  · intro x hx y hy eq
    exact single D (validH D (sub hx)) (validH D (sub hy)) (validH D (props x hx).1)
      (props x hx).2 (eq ▸ (props y hy).2)
  · intro q hq
    have p := validH D (sub hq)
    have odd := p.1.odd_of_ne_two p.2.2.1.1
    have r := validH D (props q hq).1
    exact child_size (by obtain ⟨k,h⟩ := odd; omega) (r.1.odd_of_ne_two r.2.2.1.1).coprime_two_right (props q hq).2

theorem cross_card {n : Nat} (D : Data n) : (cross n).card ≤ 17 := by
  classical
  let A := cross n ∪ lowInternal n
  have avail : ∀ q ∈ A, ∃ r ∈ L n, r ∣ q+1 := by
    intro q hq
    rcases Finset.mem_union.mp hq with h | h <;> exact (Finset.mem_filter.mp h).2
  choose c hc using avail
  let f q := if h : q ∈ A then c q h else 1
  have props : ∀ q ∈ A, f q ∈ L n ∧ f q ∣ q+1 := fun q h => by simpa [f,h] using hc q h
  have ch {q} (hq : q ∈ cross n) : q ∈ H n := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
  have internal {q} (hq : q ∈ lowInternal n) : q ∈ L n := (Finset.mem_filter.mp hq).1
  have act {q} (hq : q ∈ A) : Active n q := by
    rcases Finset.mem_union.mp hq with h | h
    · exact validH D (ch h)
    · exact validL D (internal h)
  refine (crossing_count (fun _ h => internal h) ?_ f (fun q h => (props q h).1) ?_).trans (low_leaf_count D)
  · apply Finset.disjoint_left.mpr
    intro q a b
    exact (Nat.not_lt_of_ge ((low_actual D).mp (internal b)).2.2.2) (((high_actual D).mp (ch a)).2.2.2.2)
  · intro x hx y hy eq
    exact single D (act hx) (act hy) (validL D (props x hx).1)
      (props x hx).2 (eq ▸ (props y hy).2)

end CodeWhale44.ActualHigh

namespace CodeWhale44.ExtraMass

open SmoothMass ActualLow

def extra (n : Nat) := n.primeFactors.filter (fun p => ordinary p ∧ p^2 ∣ n)
def full (n : Nat) := core ∪ extra n
def reciprocal (E : Finset Nat) : ℚ := ∑ e ∈ E, 1/(e:ℚ)
def smoothOn (S : Finset Nat) (u : Nat) := u ≠ 0 ∧ ∀ p, p.Prime → p ∣ u → p ∈ S
def fullBudget (n : Nat) := ∀ U : Finset Nat, (∀ u ∈ U, smoothOn (full n) u) →
  ∑ u ∈ U, (1:ℚ)/u ≤ 5001/5000

theorem extra_large {n p : Nat} (D : Data n) (hp : p ∈ extra n) : M < p := by
  obtain ⟨pm,ord,sq⟩ := Finset.mem_filter.mp hp
  exact Nat.lt_of_not_ge (fun le => D.simple _ (Nat.prime_of_mem_primeFactors pm) ord le sq)

theorem core_budget {n : Nat} (budget : fullBudget n) : Budget := by
  intro U sm
  apply (budget U (fun u hu => ⟨(sm u hu).1,fun p pr du => Finset.mem_union_left _ ((sm u hu).2 p pr du)⟩)).trans
  norm_num

theorem one_divisor {n b : Nat} {T : Finset Nat} (b0 : 0 < b)
    (sm : ∀ u ∈ T, smoothOn (full n) u) (div : ∀ u ∈ T, b ∣ u) (budget : fullBudget n) :
    ∑ u ∈ T, (1:ℚ)/u ≤ (5001/5000)/b := by
  let f u := u/b
  have prod {u : Nat} (hu : u ∈ T) : f u*b = u := Nat.div_mul_cancel (div u hu)
  have inj : Set.InjOn f (T : Set Nat) := by
    intro x hx y hy h
    rw [←prod hx,←prod hy,h]
  have mass := budget (T.image f) (by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    constructor
    · intro z
      exact (sm u hu).1 ((prod hu).symm.trans (by simp [z]))
    · intro r pr d
      apply (sm u hu).2 r pr
      exact d.trans ⟨b,(prod hu).symm⟩)
  rw [Finset.sum_image inj] at mass
  have bq : (0:ℚ) < b := by exact_mod_cast b0
  apply (le_div_iff₀ bq).mpr
  rw [Finset.sum_mul]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) mass
  intro u hu
  have up := (sm u hu).1
  have f0 : f u ≠ 0 := by intro h; exact up ((prod hu).symm.trans (by simp [h]))
  have eq : (f u:ℚ)*(b:ℚ) = (u:ℚ) := by exact_mod_cast prod hu
  rw [←eq]
  field_simp

theorem marked_sum {n : Nat} (D : Data n) (budget : fullBudget n) (U : Finset Nat)
    (sm : ∀ u ∈ U, smoothOn (full n) u) (marked : ∀ u ∈ U, ∃ e ∈ extra n, e ∣ u) :
    ∑ u ∈ U, (1:ℚ)/u ≤ (5001/5000)*reciprocal (extra n) := by
  classical
  choose b hb using marked
  let tag u := if h : u ∈ U then b u h else 1
  have mem : ∀ u ∈ U, tag u ∈ extra n := fun u hu => by simpa [tag,hu] using (hb u hu).1
  have dd : ∀ u ∈ U, tag u ∣ u := fun u hu => by simpa [tag,hu] using (hb u hu).2
  rw [←Finset.sum_fiberwise_of_maps_to mem, reciprocal, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he
  have pos := extra_large D he
  simp only [←mul_div_assoc,mul_one]
  apply one_divisor (Nat.zero_le M |>.trans_lt pos) (fun u hu => sm u (Finset.mem_filter.mp hu).1) _ budget
  intro u hu
  obtain ⟨hm,eq⟩ := Finset.mem_filter.mp hu
  exact eq ▸ dd u hm

theorem marked_roots {n : Nat} (D : Data n) (budget : fullBudget n) (F : Finset Nat) (part : Nat → Nat)
    (power : ∀ q ∈ F, ∃ j : Nat, q+1=2^(j+1)*part q)
    (sm : ∀ q ∈ F, smoothOn (full n) (part q)) (marked : ∀ q ∈ F, ∃ e ∈ extra n, e ∣ part q) :
    ∑ q ∈ F, (2:ℚ)/((q:ℚ)-1) ≤ (201/100)*(5001/5000)*reciprocal (extra n) := by
  let U := F.image part
  have lift {a : Nat → Prop} (h : ∀ q ∈ F, a (part q)) : ∀ u ∈ U, a u := by
    intro u hu
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hu
    exact h q hq
  have tagged := lift (a := fun u => ∃ e ∈ extra n, e ∣ u) marked
  have smoothU := lift (a := smoothOn (full n)) sm
  have hmass := marked_sum D budget U smoothU tagged
  have ub : ∑ q ∈ F, (2:ℚ)/((q:ℚ)-1) ≤ ∑ u ∈ U, (201/100)/(u:ℚ) := by
    rw [←Finset.sum_fiberwise_of_maps_to (fun q hq => (Finset.mem_image_of_mem part hq : part q ∈ U))]
    apply Finset.sum_le_sum
    intro u hu
    obtain ⟨e,he,du⟩ := tagged u hu
    have up : 0 < u := Nat.pos_of_ne_zero ((smoothU u hu).1)
    have floor := (extra_large D he).trans_le (Nat.le_of_dvd up du)
    have floor200 : 202 ≤ u := (by decide : 202 ≤ M).trans floor.le
    let V := F.filter (fun q => part q = u)
    have div : ∀ q ∈ V, ∃ j : Nat, q+1 = 2^(j+1)*u := by
      intro q hq
      obtain ⟨hq,eq⟩ := Finset.mem_filter.mp hq
      simpa only [eq] using power q hq
    have h := DyadicRoots.fibre V u (2*u) (by
      intro q hq
      obtain ⟨j,eq⟩ := div q hq
      have two : 2 ≤ (2:Nat)^(j+1) := by
        simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 1≤j+1 by omega))
      rw [eq]
      exact Nat.mul_le_mul_right u two) (by omega) (fun q hq => by
        obtain ⟨j,eq⟩ := div q hq
        exact ⟨j+1,eq⟩)
    apply h.trans
    push_cast
    have uq : (202:ℚ) ≤ u := by exact_mod_cast floor200
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  apply ub.trans
  rw [mul_assoc]
  have mult := mul_le_mul_of_nonneg_left hmass (by norm_num : (0:ℚ) ≤ 201/100)
  rw [Finset.mul_sum] at mult
  simpa only [←mul_div_assoc,mul_one] using mult

end CodeWhale44.ExtraMass

namespace CodeWhale44.GeneralRoots

open ActualLow PrimePartition UnitarySources SmoothMass ExtraMass ActualHigh

theorem supply {n q : Nat} (D : Data n) (hq : q ∈ CodeWhale44.ActualHigh.pure n) :
    ∃ u : Nat, smoothOn (full n) u ∧ ∃ j : Nat, q+1 = 2^(j+1)*u := by
  obtain ⟨root,nc⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨high,ni⟩ := Finset.mem_sdiff.mp root
  have qa := validH D high
  obtain ⟨k,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : q+1≠0)
  have qodd := qa.1.odd_of_ne_two qa.2.2.1.1
  have even : 2 ∣ q+1 := by obtain ⟨a,h⟩ := qodd; omega
  have pos : 0 < k := by
    by_contra! h
    have k0 : k=0 := by omega
    rw [k0,pow_zero,one_mul] at eq
    obtain ⟨a,h⟩ := odd
    omega
  refine ⟨u,⟨by intro h; simp [h] at eq,?_⟩,k-1,by simpa [show k-1+1=k by omega] using eq⟩
  intro r pr du
  have nt : r ≠ 2 := by rintro rfl; obtain ⟨t,h⟩ := odd; omega
  have d : r ∣ q+1 := eq ▸ (du.trans (dvd_mul_left u (2^k)))
  have rd := simple_supplies D.balance (Nat.mem_primeFactors.mpr ⟨qa.1,qa.2.1,D.nonzero⟩)
    (SuccessorFactor.valuation_one D.nonzero qa.1 qa.2.1 qa.2.2.2) d (pr.odd_of_ne_two nt).coprime_two_right
  by_cases coreM : r ∈ core
  · exact Finset.mem_union_left _ coreM
  have a : ordinary r := by simpa [ordinary,core] using And.intro nt coreM
  by_cases sq : r^2 ∣ n
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,rd,D.nonzero⟩,a,sq⟩)
  exfalso
  by_cases lo : r ≤ M
  · exact nc (Finset.mem_filter.mpr ⟨root,r,(low_actual D).mpr ⟨pr,rd,a,lo⟩,d⟩)
  · exact ni (Finset.mem_filter.mpr ⟨high,r,(high_actual D).mpr ⟨pr,rd,a,sq,Nat.lt_of_not_ge lo⟩,d⟩)

abbrev smoothAllowance : ℚ := 5*(4/((M:ℚ)-2)) +
  8*(1/(Z:ℚ)^4 + 1/((Z:ℚ)*P) + 1/(P:ℚ)^2 + 1/(R:ℚ))
abbrev baseAllowance : ℚ := 17*(2/((M:ℚ)-1)) + smoothAllowance

theorem high_mass {n : Nat} (D : Data n) (budget : fullBudget n) :
    ∑ q ∈ H n, (1:ℚ)/q ≤ baseAllowance + (201/100)*(5001/5000)*reciprocal (extra n) := by
  classical
  have cross_sub : cross n ⊆ roots n := Finset.filter_subset ..
  have roots_high : roots n ⊆ H n := Finset.sdiff_subset
  have hi {q} (hq : q ∈ roots n) := ((high_actual D).mp (roots_high hq)).2.2.2.2
  have csum : ∑ q ∈ cross n, (2:ℚ)/((q:ℚ)-1) ≤ 17*(2/((M:ℚ)-1)) := by
    calc
      _ ≤ ∑ _q ∈ cross n, (2:ℚ)/((M:ℚ)-1) := by
        apply Finset.sum_le_sum
        intro q hq
        have le : (M:ℚ) ≤ q := by exact_mod_cast Nat.le_of_lt (hi (cross_sub hq))
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num [M]) (by linarith)
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast cross_card D) (by norm_num [M])
  choose b hb using fun q (h : q ∈ CodeWhale44.ActualHigh.pure n) => supply D h
  let f q := if h : q ∈ CodeWhale44.ActualHigh.pure n then b q h else 1
  have pow : ∀ q ∈ CodeWhale44.ActualHigh.pure n, ∃ j : Nat, q+1 = 2^(j+1)*f q := fun q h => by simpa [f,h] using (hb q h).2
  have sm : ∀ q ∈ CodeWhale44.ActualHigh.pure n, smoothOn (full n) (f q) := fun q h => by simpa [f,h] using (hb q h).1
  let bad := (CodeWhale44.ActualHigh.pure n).filter (fun q => ∃ e ∈ extra n, e ∣ f q)
  let good := (CodeWhale44.ActualHigh.pure n) \ bad
  have bd : bad ⊆ CodeWhale44.ActualHigh.pure n := Finset.filter_subset ..
  have gd : good ⊆ CodeWhale44.ActualHigh.pure n := Finset.sdiff_subset
  have marked := marked_roots D budget bad f (fun q h => pow q (bd h))
    (fun q h => sm q (bd h)) (fun q h => (Finset.mem_filter.mp h).2)
  have old := DyadicRoots.smooth_bound good (fun q h => hi (Finset.mem_sdiff.mp (gd h)).1) f
    (fun q h => pow q (gd h)) (by
      intro q hq
      have hh := sm q (gd hq)
      refine ⟨hh.1,fun p hp dv => ?_⟩
      rcases Finset.mem_union.mp (hh.2 p hp dv) with h | h
      · exact h
      · exact False.elim ((Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨gd hq,p,h,dv⟩))) (core_budget budget)
  have sep := Finset.sum_sdiff (f := fun q : Nat => (2:ℚ)/((q:ℚ)-1)) cross_sub
  change (∑ q ∈ CodeWhale44.ActualHigh.pure n, _) + _ = _ at sep
  have sep2 := Finset.sum_sdiff (f := fun q : Nat => (2:ℚ)/((q:ℚ)-1)) bd
  change (∑ q ∈ good, _) + _ = _ at sep2
  change _ ≤ _ + (5*_ + 8*_) + _ 
  linarith [root_sum D]

end CodeWhale44.GeneralRoots

namespace CodeWhale44.MassBalance

open ActualLow ActualSelector PrimePartition ActualEnclosure UnitarySources SmoothMass ActualHigh ExtraMass
open EdgeFacts

noncomputable def abundance (n p : Nat) := 1 + 1 / ((p:ℝ)^(n.factorization p))
noncomputable def A (n p : Nat) := Real.log (abundance n p)

theorem total {n : Nat} (D : Data n) : ∑ p ∈ n.primeFactors, A n p = Real.log 2 := by
  have n0 : (n:ℝ) ≠ 0 := by exact_mod_cast D.nonzero
  have identity : (∏ p ∈ n.primeFactors, ((term n p:Nat):ℝ)) = 2*(n:ℝ) := by exact_mod_cast D.balance
  have f : (∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p)) = n := by
    exact_mod_cast (Nat.prod_factorization_pow_eq_self D.nonzero :
      (∏ p ∈ n.primeFactors, p^(n.factorization p)) = n)
  have ratio : (∏ p ∈ n.primeFactors, abundance n p) = 2 := by
    calc
      _ = ∏ p ∈ n.primeFactors, (term n p:ℝ) / (p:ℝ)^(n.factorization p) := by
        apply Finset.prod_congr rfl
        intro p hp
        have pp := (Nat.prime_of_mem_primeFactors hp).pos
        have p0 : (p:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt pp)
        simp only [abundance,term,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
        field_simp
        <;> ring
      _ = _ := by rw [Finset.prod_div_distrib,identity,f]; field_simp
  rw [←ratio,Real.log_prod]
  · rfl
  · intro p hp
    unfold abundance
    positivity

theorem simple_A {n p : Nat} (D : Data n) (h : Active n p) :
    A n p = Real.log (1+1/(p:ℝ)) := by
  simp [A,abundance,SuccessorFactor.valuation_one D.nonzero h.1 h.2.1 h.2.2.2]

theorem nonnegative (n p : Nat) : 0 ≤ A n p := by
  apply Real.log_nonneg
  unfold abundance
  have : (0:ℝ) ≤ 1/(p:ℝ)^(n.factorization p) := by positivity
  linarith

theorem term_le {p e : Nat} (n : Nat) (hp : 1 ≤ p) (he : e ≤ n.factorization p) :
    A n p ≤ 1/(p:ℝ)^e := by
  have p1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have pos : (0:ℝ) < p := by linarith
  have cut := Real.log_le_sub_one_of_pos (x := abundance n p) (by unfold abundance; positivity)
  simp only [A,abundance] at cut ⊢
  apply cut.trans
  rw [add_sub_cancel_left]
  exact one_div_le_one_div_of_le (pow_pos pos _) (pow_le_pow_right₀ p1 he)

def K : Finset Nat := {2,Z,P,R}
def B := seeds.toFinset

theorem seed_value {n : Nat} (D : Data n) : ∑ p ∈ B, A n p =
    Real.log (281474976710656 / 140740892133313) := by
  have calcP : (∏ p ∈ B, (1+1/(p:ℚ))) = 281474976710656/140740892133313 := by decide +kernel
  have calcR := congrArg (fun x : ℚ => (x:ℝ)) calcP
  push_cast at calcR
  rw [←calcR,Real.log_prod (by intro p _; positivity)]
  apply Finset.sum_congr rfl
  intro p hp
  have h : p ∈ seeds := List.mem_toFinset.mp hp
  have m := seed_facts h
  exact simple_A D ⟨m.1,D.seedsDivide p h,m.2.1,D.simple p m.1 m.2.1 (m.2.2.1.le.trans (by decide))⟩

end CodeWhale44.MassBalance

namespace CodeWhale44.MassIdentity

open ActualLow ActualSelector PrimePartition ActualEnclosure UnitarySources SmoothMass ActualHigh ExtraMass MassBalance
open EdgeFacts

theorem partition {n : Nat} (D : Data n) (kern : K ⊆ n.primeFactors) :
    (∑ p ∈ n.primeFactors, A n p) = (∑ p ∈ B, A n p) + (∑ p ∈ low n, A n p) +
      (∑ p ∈ K, A n p) + (∑ p ∈ extra n, A n p) + ∑ p ∈ H n, A n p := by
  have reg {p : Nat} : p ∉ K ↔ ordinary p := by simp [K,ordinary,Z,P,R]
  have eq : n.primeFactors = (((B ∪ low n) ∪ K) ∪ extra n) ∪ H n := by
    ext p
    simp only [Finset.mem_union]
    constructor
    · intro hm
      by_cases k : p ∈ K
      · exact Or.inl (Or.inl (Or.inr k))
      have pr := Nat.prime_of_mem_primeFactors hm
      have dv := Nat.dvd_of_mem_primeFactors hm
      by_cases s : p ∈ seeds
      · exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_toFinset.mpr s))))
      by_cases sm : p ≤ 10^16
      · exact Or.inl (Or.inl (Or.inl (Or.inr ((actual D).mpr ⟨pr,dv,reg.mp k,s,sm⟩))))
      by_cases sq : p^2 ∣ n
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hm,reg.mp k,sq⟩))
      · exact Or.inr ((high_actual D).mpr ⟨pr,dv,reg.mp k,sq,Nat.lt_of_not_ge sm⟩)
    · rintro ((((b | l) | k) | e) | h)
      · have s : p ∈ seeds := List.mem_toFinset.mp b
        exact Nat.mem_primeFactors.mpr ⟨(seed_facts s).1,D.seedsDivide _ s,D.nonzero⟩
      · have a := (actual D).mp l
        exact Nat.mem_primeFactors.mpr ⟨a.1,a.2.1,D.nonzero⟩
      · exact kern k
      · exact (Finset.mem_filter.mp e).1
      · exact (Finset.mem_filter.mp h).1
  have dbl : Disjoint B (low n) := Finset.disjoint_left.mpr (fun p h l => ((actual D).mp l).2.2.2.1 (List.mem_toFinset.mp h))
  have dk : Disjoint (B ∪ low n) K := by
    apply Finset.disjoint_left.mpr
    intro p hp hk
    rcases Finset.mem_union.mp hp with b | l
    · exact reg.mpr (seed_facts (List.mem_toFinset.mp b)).2.1 hk
    · exact reg.mpr ((actual D).mp l).2.2.1 hk
  have lower {p} (h : p ∈ B ∪ low n) : p ≤ M := by
    rcases Finset.mem_union.mp h with b | l
    · exact (seed_facts (List.mem_toFinset.mp b)).2.2.1.le.trans (by decide)
    · exact ((actual D).mp l).2.2.2.2
  have de : Disjoint ((B ∪ low n) ∪ K) (extra n) := by
    apply Finset.disjoint_left.mpr
    intro p hp he
    rcases Finset.mem_union.mp hp with bl | k
    · exact (Nat.not_lt_of_ge (lower bl)) (extra_large D he)
    · exact reg.mpr (Finset.mem_filter.mp he).2.1 k
  have dh : Disjoint (((B ∪ low n) ∪ K) ∪ extra n) (H n) := by
    apply Finset.disjoint_left.mpr
    intro p hp hh
    obtain ⟨_,_,o,sq,hi⟩ := (high_actual D).mp hh
    rcases Finset.mem_union.mp hp with kbl | e
    · rcases Finset.mem_union.mp kbl with bl | k
      · exact (Nat.not_lt_of_ge (lower bl)) hi
      · exact reg.mpr o k
    · exact sq (Finset.mem_filter.mp e).2.2
  rw [eq,Finset.sum_union dh,Finset.sum_union de,Finset.sum_union dk,Finset.sum_union dbl]

theorem residual {n : Nat} (D : Data n) (kern : K ⊆ n.primeFactors) :
    Real.log (140740892133313/140737488355328) - (∑ p ∈ low n, Real.log (1+1/(p:ℝ))) =
    (∑ p ∈ K, A n p) + (∑ p ∈ extra n, A n p) + ∑ p ∈ H n, A n p := by
  have h := partition D kern
  rw [total D,seed_value D] at h
  have simple : (∑ p ∈ low n, A n p) = ∑ p ∈ low n, Real.log (1+1/(p:ℝ)) :=
    Finset.sum_congr rfl (fun p hp => by
      obtain ⟨pr,hd,ho,_,le⟩ := (actual D).mp hp
      exact simple_A D ⟨pr,hd,ho,D.simple _ pr ho le⟩)
  rw [simple] at h
  have logid : Real.log (140740892133313/140737488355328) +
      Real.log (281474976710656/140740892133313) = Real.log 2 := by
    rw [←Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  linarith

end CodeWhale44.MassIdentity

namespace CodeWhale44.ManyBound

open ActualLow ActualEnclosure PrimePartition SmoothMass ActualHigh MassBalance ExtraMass GeneralRoots

abbrev kernelWeight : ℚ := 1/(2:ℚ)^80 + 1/(Z:ℚ)^256 + 1/(P:ℚ)^32 + 1/(R:ℚ)^32
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in

theorem thin_euler (S : Finset Nat) (pr : ∀ z ∈ S, z.Prime) :
    (∏ z ∈ S, ((z:ℚ)/((z:ℚ)-1))) ≤ ∏ z ∈ S, (1+5/(z:ℚ)) := by
  apply Finset.prod_le_prod
  · intro z hz
    have h : (2:ℚ) ≤ z := by exact_mod_cast (pr z hz).two_le
    exact div_nonneg (by linarith) (by linarith)
  · intro z hz
    have h : (2:ℚ) ≤ z := by exact_mod_cast (pr z hz).two_le
    have pos : (0:ℚ) < z := by linarith
    apply (div_le_iff₀ (by linarith)).mpr
    field_simp
    nlinarith

end CodeWhale44.ManyBound

namespace CodeWhale44.ProfileSearch

open LowSearch EdgeFacts

structure Slot where
  data : Row
  must : Bool
  allowed : Bool
  deriving Inhabited

def valueSum : List Slot → Nat
  | [] => 0
  | x::xs => x.data.weight + valueSum xs

inductive Run : List Slot → Nat → Nat → Nat → Bool → Prop where
  | nil (s u : Nat) : Run [] s u 0 false
  | skip {x xs s u v bad} (rest : Run xs s u v bad) : Run (x::xs) s u v (x.must || bad)
  | take {x xs s u v bad} (included : x.data.children &&& s = x.data.children)
      (available : x.data.children &&& u = 0)
      (rest : Run xs (s ||| x.data.key) (u ||| x.data.children) v bad) :
      Run (x::xs) s u (x.data.weight+v) (!x.allowed || bad)

theorem bounded {xs s u v b} (run : Run xs s u v b) : v ≤ valueSum xs := by
  induction run with
  | nil => simp [valueSum]
  | skip _ ih => simp only [valueSum]; omega
  | take _ _ _ ih => simp only [valueSum]; omega

def search (lo hi : Nat) : List Slot → Nat → Nat → Nat → Nat → Bool → Bool
  | [], _, v, _, _, bad => bad && decide (lo ≤ v ∧ v ≤ hi)
  | x::xs, c, v, s, u, bad =>
      if hi < v ∨ v+c < lo then false else
        search lo hi xs (c-x.data.weight) v s u (bad || x.must) ||
        (decide (x.data.children &&& s = x.data.children ∧ x.data.children &&& u = 0) &&
         search lo hi xs (c-x.data.weight) (v+x.data.weight) (s ||| x.data.key)
           (u ||| x.data.children) (bad || !x.allowed))

theorem complete {xs s u v b} (run : Run xs s u v b) (lo hi : Nat) :
    ∀ value bad, (bad || b) = true → lo ≤ value+v → value+v ≤ hi →
      search lo hi xs (valueSum xs) value s u bad = true := by
  induction run with
  | nil s u =>
    intro value bad flag h1 h2
    have hb : bad = true := by simpa using flag
    simpa [search,hb] using And.intro h1 h2
  | @skip x xs s u v b rest ih =>
    intro value bad flag hlo hhi
    have le := bounded rest
    have live : ¬(hi < value ∨ value+valueSum (x::xs)<lo) := by simp only [valueSum]; omega
    rw [search,if_neg live,valueSum,Nat.add_sub_cancel_left]
    have f : ((bad || x.must) || b) = true := by simpa [Bool.or_assoc] using flag
    simp [ih value (bad || x.must) f hlo hhi]
  | @take x xs s u v b included available rest ih =>
    intro value bad flag hlo hhi
    have le := bounded rest
    have live : ¬(hi < value ∨ value+valueSum (x::xs)<lo) := by simp only [valueSum]; omega
    rw [search,if_neg live,valueSum,Nat.add_sub_cancel_left]
    have f : ((bad || !x.allowed) || b) = true := by simpa [Bool.or_assoc] using flag
    have val := ih (value+x.data.weight) (bad || !x.allowed) f (by omega) (by omega)
    simp [included,available,val]

def slot (must allowed : Nat → Bool) (e : Entry) : Slot :=
  ⟨Selector.row e,must e.p,allowed e.p⟩

def mismatch (must allowed choose : Nat → Bool) : List Entry → Bool
  | [] => false
  | x::xs => (if choose x.p then !allowed x.p else must x.p) || mismatch must allowed choose xs

theorem agreement {must allowed choose : Nat → Bool} {xs : List Entry}
    (ok : mismatch must allowed choose xs = false) :
    ∀ x ∈ xs, (must x.p = true → choose x.p = true) ∧ (choose x.p = true → allowed x.p = true) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [mismatch,Bool.or_eq_false_iff] at ok
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ht
    · cases h : choose a.p <;> simp_all
    · exact ih ok.2 a ht

end CodeWhale44.ProfileSearch

namespace CodeWhale44.ProfileSearch
open Selector LowSearch EdgeFacts
theorem realize (must allowed : Nat → Bool) (es : List Entry) (choose : Nat → Bool) (seen used : Nat)
    (h : ready es choose seen used) :
    Run (es.map (slot must allowed)) seen used (((es.filter (picked choose)).map (fun e => weight e.p)).sum) (mismatch must allowed choose es) := by
  induction es generalizing seen used with
  | nil => simpa [mismatch] using Run.nil seen used
  | cons v es ih =>
    cases hv : choose v.p with
    | false =>
      simp only [mismatch,List.map_cons, List.filter_cons, picked, hv, Bool.false_eq_true, if_false]
      apply Run.skip (x := slot must allowed v)
      apply ih
      intro pre e rest he hp j hj
      have hh := h (v::pre) e rest (by simp [he]) hp j hj
      simpa [hv] using hh
    | true =>
      simp only [mismatch,List.map_cons, List.filter_cons, picked, hv, if_true, List.sum_cons]
      have hh := h [] v es rfl hv
      apply Run.take (x := slot must allowed v)
      · apply BitSelection.included
        intro j hj
        simpa using (hh j hj).1
      · apply BitSelection.disjoint
        intro j hj
        exact (hh j hj).2.1
      · apply ih
        intro pre e rest he hp j hj
        obtain ⟨hc,hu,others⟩ := h (v::pre) e rest (by simp [he]) hp j hj
        constructor
        · change (seen ||| 2^v.id).testBit j = true ∨ _
          simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
          rcases hc with old | ⟨a,ha,pa,id⟩
          · exact Or.inl (Or.inl old)
          · rcases List.mem_cons.mp ha with eq | hpre
            · subst a
              exact Or.inl (Or.inr (by omega))
            · exact Or.inr ⟨_,hpre,pa,id⟩
        · have hfree : j ∉ v.kids := others v (by simp) hv
          have bit : (BitSelection.mask v.kids 0).testBit j = false := by
            cases hh' : (BitSelection.mask v.kids 0).testBit j with
            | false => rfl
            | true => exact False.elim (hfree (by simpa using (BitSelection.membership _ _ _).mp hh'))
          constructor
          · change (used ||| BitSelection.mask v.kids 0).testBit j = false
            simp [Nat.testBit_or,hu,bit]
          · exact fun a ha => others a (by simp [ha])

end CodeWhale44.ProfileSearch

namespace CodeWhale44.ProfileSearch

theorem both {lo hi : Nat} {x : Slot} {xs : List Slot} {c v s u : Nat} {b : Bool}
    (no : search lo hi xs (c-x.data.weight) v s u (b || x.must) = false)
    (yes : search lo hi xs (c-x.data.weight) (v+x.data.weight) (s ||| x.data.key)
      (u ||| x.data.children) (b || !x.allowed) = false) :
    search lo hi (x::xs) c v s u b = false := by simp [search,no,yes]

theorem single {lo hi : Nat} {x : Slot} {xs : List Slot} {c v s u : Nat} {b : Bool}
    (no : search lo hi xs (c-x.data.weight) v s u (b || x.must) = false)
    (impossible : ¬(x.data.children &&& s = x.data.children ∧ x.data.children &&& u = 0)) :
    search lo hi (x::xs) c v s u b = false := by simp [search,no,impossible]

end CodeWhale44.ProfileSearch

namespace CodeWhale44.Profile
open ActualLow ActualEnclosure PrimePartition SmoothMass ActualHigh MassBalance ExtraMass GeneralRoots ManyBound
theorem allowance :
    kernelWeight + (1/100:ℚ)*(120/M) + (baseAllowance + (201/100)*(5001/5000)*(120/M))
      < 300/10^16 := by decide +kernel

theorem profile_residual {n : Nat} (D : Data n) (kern : K ⊆ n.primeFactors) (budget : fullBudget n)
    (a : 80 ≤ n.factorization 2) (z : 256 ≤ n.factorization Z)
    (p : 32 ≤ n.factorization P) (r : 32 ≤ n.factorization R) 
    (light : reciprocal (extra n) ≤ (120:ℚ)/M) :
    0 ≤ Real.log (140740892133313 / 140737488355328) -
      ∑ q ∈ ActualEnclosure.low n, Real.log (1+1/(q:ℝ)) ∧
    Real.log (140740892133313 / 140737488355328) -
      (∑ q ∈ ActualEnclosure.low n, Real.log (1+1/(q:ℝ))) ≤ 300/10^16 := by
  have h := MassIdentity.residual D kern
  constructor
  · rw [h]
    apply add_nonneg (add_nonneg ?_ ?_) <;> exact Finset.sum_nonneg (fun q _ => nonnegative n q)
  rw [h]
  have high_log : ∑ q ∈ H n, A n q ≤ ∑ q ∈ H n, (1:ℝ)/q := by
    apply Finset.sum_le_sum
    intro q hq
    have prime := (validH D hq).1
    have pow := prime.factorization_pos_of_dvd D.nonzero (validH D hq).2.1
    simpa using term_le n (by have := prime.two_le; omega : 1 ≤ q) pow
  have core_log : (∑ q ∈ K, A n q) ≤ (kernelWeight:ℝ) := by
    have t := term_le n (by decide : 1 ≤ 2) a
    have hZ := term_le n (by decide : 1 ≤ Z) z
    have hP := term_le n (by decide : 1 ≤ P) p
    have hR := term_le n (by decide : 1 ≤ R) r
    simp only [K,Finset.sum_insert (by decide : 2 ∉ ({Z,P,R} : Finset Nat)),
      Finset.sum_insert (by decide : Z ∉ ({P,R} : Finset Nat)),
      Finset.sum_insert (by decide : P ∉ ({R} : Finset Nat)),Finset.sum_singleton]
    unfold kernelWeight
    push_cast
    simpa only [add_assoc,Nat.cast_ofNat] using add_le_add t (add_le_add hZ (add_le_add hP hR))
  have extras : (∑ q ∈ extra n, A n q) ≤ (1/100:ℝ)*(reciprocal (extra n):ℝ) := by
    unfold reciprocal
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨qm,_,sq⟩ := Finset.mem_filter.mp hq
    have pr := Nat.prime_of_mem_primeFactors qm
    have e := (pr.pow_dvd_iff_le_factorization D.nonzero).mp sq
    have upper := term_le n pr.one_le e
    apply upper.trans
    have hundred : 100 ≤ q := (by decide : 100 ≤ M).trans (extra_large D hq).le
    have hq : (100:ℝ) ≤ q := by exact_mod_cast hundred
    have pos : (0:ℝ) < q := by linarith
    rw [pow_two,one_div_mul_one_div]
    exact one_div_le_one_div_of_le (mul_pos (by norm_num : (0:ℝ)<100) pos) (mul_le_mul_of_nonneg_right hq pos.le)
  have extra_cap := mul_le_mul_of_nonneg_left light (by norm_num : (0:ℚ) ≤ 1/100)
  have high_cap := add_le_add (le_refl baseAllowance) (mul_le_mul_of_nonneg_left light (by norm_num : (0:ℚ) ≤ (201/100)*(5001/5000)))
  have high_real := (Rat.cast_le (K := ℝ)).mpr ((GeneralRoots.high_mass D budget).trans high_cap)
  have extra_real := (Rat.cast_le (K := ℝ)).mpr extra_cap
  have allow_real := (Rat.cast_lt (K := ℝ)).mpr allowance
  push_cast at high_real extra_real allow_real core_log
  exact (add_le_add (add_le_add core_log (extras.trans extra_real)) (high_log.trans high_real)).trans allow_real.le


open LogWeights
theorem wide_score {F : Finset ℕ} (large : ∀ p ∈ F, 100000 ≤ p) (card : F.card ≤ 761)
    (needed : Real.log (140740892133313 / 140737488355328) - 300/10^16 ≤
      ∑ p ∈ F, Real.log (1+1/(p:ℝ)))
    (ceiling : ∑ p ∈ F, Real.log (1+1/(p:ℝ)) ≤ Real.log (140740892133313 / 140737488355328)) :
    2418500472420000000000 ≤ ∑ p ∈ F, weight p ∧ ∑ p ∈ F, weight p ≤ 2418500475430000000000 := by
  let x : ℝ := 3403777985 / 140737488355328
  have ratio : (140740892133313 / 140737488355328 : ℝ) = 1+x := by norm_num [x]
  rw [ratio] at needed ceiling
  have approx := abs_le.mp (taylor (x := x) (by norm_num [x]) (by norm_num [x]))
  have lb : ∑ p ∈ F, ((scale:ℝ)*Real.log (1+1/(p:ℝ))-21) ≤ ∑ p ∈ F, (weight p:ℝ) := by
    apply Finset.sum_le_sum
    intro p hp
    linarith [(abs_le.mp (error (large p hp))).1]
  have ub : ∑ p ∈ F, (weight p:ℝ) ≤ ∑ p ∈ F, ((scale:ℝ)*Real.log (1+1/(p:ℝ))+21) := by
    apply Finset.sum_le_sum
    intro p hp
    linarith [(abs_le.mp (error (large p hp))).2]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum] at lb
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at ub
  simp only [Finset.sum_const,nsmul_eq_mul] at lb ub
  have size : (F.card:ℝ) ≤ 761 := by exact_mod_cast card
  norm_num [scale] at lb ub
  norm_num [poly,x] at approx needed ceiling
  have low : (2418500472420000000000:ℝ) ≤ ∑ p ∈ F, (weight p:ℝ) := by linarith [approx.1]
  have high : (∑ p ∈ F, (weight p:ℝ)) ≤ 2418500475430000000000 := by linarith [approx.2]
  exact_mod_cast And.intro low high


end CodeWhale44.Profile

namespace CodeWhale44.ProfileCertificate
open ProfileSearch EdgeFacts LowSearch

def required : List Nat := [131071, 155383, 262111, 262147, 524221, 1769281, 67108351, 536866807, 2147483647, 34360786951, 57975799807, 274842779647, 325865498407, 10427695949023]
def permitted : List Nat := [131071, 155383, 262111, 262147, 524221, 1769281, 67108351, 536866807, 2147483647, 34360786951, 57975799807, 274842779647, 325865498407, 4398113619967, 4398180729727, 10427695949023, 474937752018943, 1334745081474943, 4503668346847231, 4503805788946447, 9007474134745087]
def slots : List Slot := entries.map (slot (fun q => required.contains q) (fun q => permitted.contains q))
abbrev lowerScore : Nat := 2418500472420000000000
abbrev upperScore : Nat := 2418500475430000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem prepared : entries.map (slot (fun q => required.contains q) (fun q => permitted.contains q)) = slots := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem capacity : valueSum slots = 3778299969779922026799 := by decide +kernel
end CodeWhale44.ProfileCertificate

namespace CodeWhale44.ProfileCertificate
open LowSearch ProfileSearch
set_option maxRecDepth 100000 in
theorem cut0 : ProfileSearch.search lowerScore upperScore (slots.drop 2) 2227605574837448598100 0 1023 95 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut1 : ProfileSearch.search lowerScore upperScore (slots.drop 3) 1584036598721289862740 762942363522848731735 3071 95 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut2 : ProfileSearch.search lowerScore upperScore (slots.drop 4) 1202519572569742540191 1406511339639007467095 7167 607 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut3 : ProfileSearch.search lowerScore upperScore (slots.drop 5) 821054939109109641834 1788028365790554789644 15359 863 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut4 : ProfileSearch.search lowerScore upperScore (slots.drop 7) 439560835019371367268 2169492999251187688001 31743 863 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut5 : ProfileSearch.search lowerScore upperScore (slots.drop 10) 192293937447112803192 2360228044431609339380 97279 863 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut6 : ProfileSearch.search lowerScore upperScore (slots.drop 24) 4978982726948973040 2416748162909083196481 621567 1023 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut7 : ProfileSearch.search lowerScore upperScore (slots.drop 32) 1495898084499370169 2418238290408340870868 8590556159 3071 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut8 : ProfileSearch.search lowerScore upperScore (slots.drop 45) 309128242010629265 2418424556347309355150 2207613811711 8589937663 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut9 : ProfileSearch.search lowerScore upperScore (slots.drop 51) 155315217545366044 2418471122476050971097 18016606123293695 8589937663 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut10 : ProfileSearch.search lowerScore upperScore (slots.drop 65) 33713150903824340 2418494405185153121530 1170938110730140671 8589937663 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut11 : ProfileSearch.search lowerScore upperScore (slots.drop 66) 30802856673917753 2418497315534892527672 18890636869589310995455 8589954047 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut12 : ProfileSearch.search lowerScore upperScore (slots.drop 102) 4357328350112710 2418500225829122434259 56669568732546472705023 8589954047 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut13 : ProfileSearch.search lowerScore upperScore (slots.drop 156) 862444373838739 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut14 : ProfileSearch.search lowerScore upperScore (slots.drop 157) 839707700167261 2418500430487984626738 46768052394588895978666343971004439626784478690303 8589962239 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut15 : ProfileSearch.search lowerScore upperScore (slots.drop 157) 839707700167261 2418500453224658298216 140304157183766682743702173264846552884764161440767 37778931862965751671807 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut16 : ProfileSearch.search lowerScore upperScore (slots.drop 156) 862444373838739 2418500430487984626738 46768052394588895978666343971004439626784478690303 8589962239 true = false := both (x := (⟨vertex 166 4398180729727 [75], false, true⟩ : Slot)) (xs := slots.drop 157) (c := 862444373838739) (v := 2418500430487984626738) (s := 46768052394588895978666343971004439626784478690303) (u := 8589962239) (b := true) cut14 cut15
set_option maxRecDepth 100000 in
theorem cut17 : ProfileSearch.search lowerScore upperScore (slots.drop 155) 885181394443663 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := both (x := (⟨vertex 165 4398113619967 [], false, true⟩ : Slot)) (xs := slots.drop 156) (c := 885181394443663) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut13 cut16
set_option maxRecDepth 100000 in
theorem cut18 : ProfileSearch.search lowerScore upperScore (slots.drop 154) 907918480099911 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 164 4398101036863 [18], false, false⟩ : Slot)) (xs := slots.drop 155) (c := 907918480099911) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut17 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut19 : ProfileSearch.search lowerScore upperScore (slots.drop 153) 930658493438627 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 163 4397534799583 [14, 15], false, false⟩ : Slot)) (xs := slots.drop 154) (c := 930658493438627) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut18 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut20 : ProfileSearch.search lowerScore upperScore (slots.drop 152) 954135427366581 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 162 4259499997183 [50], false, false⟩ : Slot)) (xs := slots.drop 153) (c := 954135427366581) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut19 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut21 : ProfileSearch.search lowerScore upperScore (slots.drop 151) 977612544551968 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 161 4259466748423 [10, 22], false, false⟩ : Slot)) (xs := slots.drop 152) (c := 977612544551968) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut20 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut22 : ProfileSearch.search lowerScore upperScore (slots.drop 150) 1001092191840287 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 160 4259007759871 [7, 21], false, false⟩ : Slot)) (xs := slots.drop 151) (c := 1001092191840287) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut21 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut23 : ProfileSearch.search lowerScore upperScore (slots.drop 149) 1024572012893299 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 159 4258976240671 [10, 17], false, false⟩ : Slot)) (xs := slots.drop 150) (c := 1024572012893299) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut22 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut24 : ProfileSearch.search lowerScore upperScore (slots.drop 148) 1048812195710884 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 158 4125381427711 [7, 20], false, false⟩ : Slot)) (xs := slots.drop 149) (c := 1048812195710884) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut23 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut25 : ProfileSearch.search lowerScore upperScore (slots.drop 147) 1074088528572008 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 157 3956270102527 [5, 24], false, false⟩ : Slot)) (xs := slots.drop 148) (c := 1074088528572008) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut24 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut26 : ProfileSearch.search lowerScore upperScore (slots.drop 146) 1099364862892070 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 156 3956269874173 [140], false, false⟩ : Slot)) (xs := slots.drop 147) (c := 1099364862892070) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut25 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut27 : ProfileSearch.search lowerScore upperScore (slots.drop 145) 1129329251211835 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 155 3337294889281 [5, 64], false, false⟩ : Slot)) (xs := slots.drop 146) (c := 1129329251211835) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut26 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut28 : ProfileSearch.search lowerScore upperScore (slots.drop 144) 1160268403513468 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 154 3232150610497 [5, 62], false, false⟩ : Slot)) (xs := slots.drop 145) (c := 1160268403513468) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut27 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut29 : ProfileSearch.search lowerScore upperScore (slots.drop 143) 1198627541302546 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 153 2606940764671 [9, 14], false, false⟩ : Slot)) (xs := slots.drop 144) (c := 1198627541302546) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut28 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut30 : ProfileSearch.search lowerScore upperScore (slots.drop 142) 1236987657612710 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 152 2606874264703 [11, 12], false, false⟩ : Slot)) (xs := slots.drop 143) (c := 1236987657612710) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut29 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut31 : ProfileSearch.search lowerScore upperScore (slots.drop 141) 1281024104740633 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 151 2270846231293 [11, 24], false, false⟩ : Slot)) (xs := slots.drop 142) (c := 1281024104740633) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut30 (by decide +kernel)
end CodeWhale44.ProfileCertificate

namespace CodeWhale44.ProfileCertificate
open LowSearch ProfileSearch
set_option maxRecDepth 100000 in
theorem cut32 : ProfileSearch.search lowerScore upperScore (slots.drop 141) 1281024104740633 2418500453219366654428 1427247692708556029487610052832492931020061695 8590490623 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut33 : ProfileSearch.search lowerScore upperScore (slots.drop 140) 1326492507373247 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := both (x := (⟨vertex 150 2199329516983 [12, 19], false, false⟩ : Slot)) (xs := slots.drop 141) (c := 1326492507373247) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut31 cut32
set_option maxRecDepth 100000 in
theorem cut34 : ProfileSearch.search lowerScore upperScore (slots.drop 139) 1371967079836254 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 149 2199031119673 [14, 22], false, false⟩ : Slot)) (xs := slots.drop 140) (c := 1371967079836254) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut33 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut35 : ProfileSearch.search lowerScore upperScore (slots.drop 138) 1417442162549889 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 148 2199006445567 [33], false, false⟩ : Slot)) (xs := slots.drop 139) (c := 1417442162549889) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut34 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut36 : ProfileSearch.search lowerScore upperScore (slots.drop 137) 1462921972334978 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 147 2198777885671 [14, 17], false, false⟩ : Slot)) (xs := slots.drop 138) (c := 1462921972334978) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut35 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut37 : ProfileSearch.search lowerScore upperScore (slots.drop 136) 1508401912255228 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 146 2198771594143 [13, 14], false, false⟩ : Slot)) (xs := slots.drop 137) (c := 1508401912255228) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut36 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut38 : ProfileSearch.search lowerScore upperScore (slots.drop 135) 1553882372636075 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 145 2198746432261 [17, 18], false, false⟩ : Slot)) (xs := slots.drop 136) (c := 1553882372636075) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut37 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut39 : ProfileSearch.search lowerScore upperScore (slots.drop 134) 1599368385524782 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 144 2198478029821 [124], false, false⟩ : Slot)) (xs := slots.drop 135) (c := 1599368385524782) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut38 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut40 : ProfileSearch.search lowerScore upperScore (slots.drop 133) 1646321972945366 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 143 2129762718751 [7, 28], false, false⟩ : Slot)) (xs := slots.drop 134) (c := 1646321972945366) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut39 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut41 : ProfileSearch.search lowerScore upperScore (slots.drop 132) 1693276196121299 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 142 2129733881983 [10, 11], false, false⟩ : Slot)) (xs := slots.drop 133) (c := 1693276196121299) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut40 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut42 : ProfileSearch.search lowerScore upperScore (slots.drop 131) 1740235860622198 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 141 2129487104791 [10, 21], false, false⟩ : Slot)) (xs := slots.drop 132) (c := 1740235860622198) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut41 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut43 : ProfileSearch.search lowerScore upperScore (slots.drop 130) 1790788529262303 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 140 1978134937087 [5, 29], false, false⟩ : Slot)) (xs := slots.drop 131) (c := 1790788529262303) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut42 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut44 : ProfileSearch.search lowerScore upperScore (slots.drop 129) 1842993120189732 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 139 1915540342783 [5, 22], false, false⟩ : Slot)) (xs := slots.drop 130) (c := 1842993120189732) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut43 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut45 : ProfileSearch.search lowerScore upperScore (slots.drop 128) 1895204072077734 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 138 1915306968823 [5, 8, 11], false, false⟩ : Slot)) (xs := slots.drop 129) (c := 1895204072077734) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut44 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut46 : ProfileSearch.search lowerScore upperScore (slots.drop 127) 1949106266811299 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 137 1855212027901 [116], false, false⟩ : Slot)) (xs := slots.drop 128) (c := 1949106266811299) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut45 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut47 : ProfileSearch.search lowerScore upperScore (slots.drop 126) 2003008464862129 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 136 1855211913727 [5, 26], false, false⟩ : Slot)) (xs := slots.drop 127) (c := 2003008464862129) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut46 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut48 : ProfileSearch.search lowerScore upperScore (slots.drop 125) 2056916823208159 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 135 1854999912223 [8, 23], false, false⟩ : Slot)) (xs := slots.drop 126) (c := 2056916823208159) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut47 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut49 : ProfileSearch.search lowerScore upperScore (slots.drop 124) 2110825379606853 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 134 1854993097207 [5, 7, 13], false, false⟩ : Slot)) (xs := slots.drop 125) (c := 2110825379606853) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut48 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut50 : ProfileSearch.search lowerScore upperScore (slots.drop 123) 2164734155001419 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 133 1854985561591 [5, 8, 10], false, false⟩ : Slot)) (xs := slots.drop 124) (c := 2164734155001419) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut49 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut51 : ProfileSearch.search lowerScore upperScore (slots.drop 122) 2241453454881030 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 132 1303452979327 [9, 16], false, false⟩ : Slot)) (xs := slots.drop 123) (c := 2241453454881030) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut50 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut52 : ProfileSearch.search lowerScore upperScore (slots.drop 121) 2318182084479167 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 131 1303294487647 [9, 21], false, false⟩ : Slot)) (xs := slots.drop 122) (c := 2318182084479167) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut51 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut53 : ProfileSearch.search lowerScore upperScore (slots.drop 120) 2409131207721070 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 130 1099515821983 [11, 14], false, false⟩ : Slot)) (xs := slots.drop 121) (c := 2409131207721070) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut52 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut54 : ProfileSearch.search lowerScore upperScore (slots.drop 119) 2500081371793088 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 129 1099503239167 [11], false, false⟩ : Slot)) (xs := slots.drop 120) (c := 2500081371793088) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut53 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut55 : ProfileSearch.search lowerScore upperScore (slots.drop 118) 2591031796076357 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 128 1099500093463 [11, 18], false, false⟩ : Slot)) (xs := slots.drop 119) (c := 2591031796076357) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut54 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut56 : ProfileSearch.search lowerScore upperScore (slots.drop 117) 2681982675732898 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 127 1099494588481 [11, 22], false, false⟩ : Slot)) (xs := slots.drop 118) (c := 2681982675732898) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut55 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut57 : ProfileSearch.search lowerScore upperScore (slots.drop 116) 2772943336253994 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 126 1099376361463 [88], false, false⟩ : Slot)) (xs := slots.drop 117) (c := 2772943336253994) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut56 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut58 : ProfileSearch.search lowerScore upperScore (slots.drop 115) 2863904170268451 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 125 1099374264577 [16, 17], false, false⟩ : Slot)) (xs := slots.drop 116) (c := 2863904170268451) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut57 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut59 : ProfileSearch.search lowerScore upperScore (slots.drop 114) 2954876196045803 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 124 1099239014911 [8, 13], false, false⟩ : Slot)) (xs := slots.drop 115) (c := 2954876196045803) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut58 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut60 : ProfileSearch.search lowerScore upperScore (slots.drop 113) 3048782851256721 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 123 1064887251871 [10, 14], false, false⟩ : Slot)) (xs := slots.drop 114) (c := 3048782851256721) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut59 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut61 : ProfileSearch.search lowerScore upperScore (slots.drop 112) 3142689841567489 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 122 1064883451903 [40], false, false⟩ : Slot)) (xs := slots.drop 113) (c := 3142689841567489) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut60 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut62 : ProfileSearch.search lowerScore upperScore (slots.drop 111) 3236609041980333 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 121 1064745010183 [8, 26], false, false⟩ : Slot)) (xs := slots.drop 112) (c := 3236609041980333) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut61 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut63 : ProfileSearch.search lowerScore upperScore (slots.drop 110) 3333569773250711 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 120 1031345356927 [7, 20], false, false⟩ : Slot)) (xs := slots.drop 111) (c := 3333569773250711) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut62 (by decide +kernel)
end CodeWhale44.ProfileCertificate

namespace CodeWhale44.ProfileCertificate
open LowSearch ProfileSearch
set_option maxRecDepth 100000 in
theorem cut64 : ProfileSearch.search lowerScore upperScore (slots.drop 109) 3437991029744884 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 119 957659420671 [5, 21], false, false⟩ : Slot)) (xs := slots.drop 110) (c := 3437991029744884) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut63 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut65 : ProfileSearch.search lowerScore upperScore (slots.drop 108) 3545793397214521 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 118 927623412613 [14, 19], false, false⟩ : Slot)) (xs := slots.drop 109) (c := 3545793397214521) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut64 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut66 : ProfileSearch.search lowerScore upperScore (slots.drop 107) 3653596938375700 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 117 927613313281 [7, 34], false, false⟩ : Slot)) (xs := slots.drop 108) (c := 3653596938375700) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut65 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut67 : ProfileSearch.search lowerScore upperScore (slots.drop 106) 3761401327842744 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 116 927606013951 [5, 10], false, false⟩ : Slot)) (xs := slots.drop 107) (c := 3761401327842744) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut66 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut68 : ProfileSearch.search lowerScore upperScore (slots.drop 105) 3881260253791853 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 115 834314167327 [5, 34], false, false⟩ : Slot)) (xs := slots.drop 106) (c := 3881260253791853) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut67 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut69 : ProfileSearch.search lowerScore upperScore (slots.drop 104) 4005016862986268 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 114 808037652703 [71], false, false⟩ : Slot)) (xs := slots.drop 105) (c := 4005016862986268) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut68 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut70 : ProfileSearch.search lowerScore upperScore (slots.drop 103) 4181162421051972 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 113 567712300543 [48], false, false⟩ : Slot)) (xs := slots.drop 104) (c := 4181162421051972) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut69 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut71 : ProfileSearch.search lowerScore upperScore (slots.drop 102) 4357328350112710 2418500407750964021814 2596148429324083382997794637315071 8589962239 true = false := single (x := (⟨vertex 112 567646652977 [5, 49], false, false⟩ : Slot)) (xs := slots.drop 103) (c := 4357328350112710) (v := 2418500407750964021814) (s := 2596148429324083382997794637315071) (u := 8589962239) (b := true) cut70 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut72 : ProfileSearch.search lowerScore upperScore (slots.drop 101) 4539250191700265 2418500225829122434259 56669568732546472705023 8589954047 true = false := both (x := (⟨vertex 111 549686607871 [13], false, false⟩ : Slot)) (xs := slots.drop 102) (c := 4539250191700265) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut12 cut71
set_option maxRecDepth 100000 in
theorem cut73 : ProfileSearch.search lowerScore upperScore (slots.drop 100) 4727088760125227 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 110 532372030081 [95], false, false⟩ : Slot)) (xs := slots.drop 101) (c := 4727088760125227) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut72 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut74 : ProfileSearch.search lowerScore upperScore (slots.drop 99) 4921011750292355 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 109 515668616257 [10, 20], false, false⟩ : Slot)) (xs := slots.drop 100) (c := 4921011750292355) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut73 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut75 : ProfileSearch.search lowerScore upperScore (slots.drop 98) 5129850777862056 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 108 478837701763 [5, 8], false, false⟩ : Slot)) (xs := slots.drop 99) (c := 5129850777862056) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut74 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut76 : ProfileSearch.search lowerScore upperScore (slots.drop 97) 5338692992955663 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 107 478830393343 [36], false, false⟩ : Slot)) (xs := slots.drop 98) (c := 5338692992955663) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut75 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut77 : ProfileSearch.search lowerScore upperScore (slots.drop 96) 5561311373692239 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 106 449199206593 [7, 32], false, false⟩ : Slot)) (xs := slots.drop 97) (c := 5561311373692239) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut76 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut78 : ProfileSearch.search lowerScore upperScore (slots.drop 95) 5868186450951717 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 105 325865498407 [12, 14], true, true⟩ : Slot)) (xs := slots.drop 96) (c := 5868186450951717) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut77 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut79 : ProfileSearch.search lowerScore upperScore (slots.drop 94) 6175063650470517 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 104 325863244831 [9, 16], false, false⟩ : Slot)) (xs := slots.drop 95) (c := 6175063650470517) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut78 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut80 : ProfileSearch.search lowerScore upperScore (slots.drop 93) 6538808376383524 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 103 274918075441 [9, 23], false, false⟩ : Slot)) (xs := slots.drop 94) (c := 6538808376383524) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut79 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut81 : ProfileSearch.search lowerScore upperScore (slots.drop 92) 6902601746884117 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 102 274881314803 [18], false, false⟩ : Slot)) (xs := slots.drop 93) (c := 6902601746884117) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut80 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut82 : ProfileSearch.search lowerScore upperScore (slots.drop 92) 6902601746884117 2418500589673499587777 2535301257126027535539879115775 8590027775 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut83 : ProfileSearch.search lowerScore upperScore (slots.drop 91) 7266446124037635 2418500225829122434259 56669568732546472705023 8589954047 true = false := both (x := (⟨vertex 101 274842779713 [13, 16], false, false⟩ : Slot)) (xs := slots.drop 92) (c := 7266446124037635) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut81 cut82
set_option maxRecDepth 100000 in
theorem cut84 : ProfileSearch.search lowerScore upperScore (slots.drop 90) 7630290501278525 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 100 274842779647 [15], true, true⟩ : Slot)) (xs := slots.drop 91) (c := 7630290501278525) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut83 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut85 : ProfileSearch.search lowerScore upperScore (slots.drop 89) 7994135572418061 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 99 274842255487 [52], false, false⟩ : Slot)) (xs := slots.drop 90) (c := 7994135572418061) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut84 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut86 : ProfileSearch.search lowerScore upperScore (slots.drop 88) 8358022634307656 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 98 274810540063 [8, 17], false, false⟩ : Slot)) (xs := slots.drop 89) (c := 8358022634307656) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut85 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut87 : ProfileSearch.search lowerScore upperScore (slots.drop 87) 8733654628549147 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 97 266218004677 [10, 18], false, false⟩ : Slot)) (xs := slots.drop 88) (c := 8733654628549147) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut86 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut88 : ProfileSearch.search lowerScore upperScore (slots.drop 86) 9109328985162925 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 96 266187984991 [7, 21], false, false⟩ : Slot)) (xs := slots.drop 87) (c := 9109328985162925) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut87 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut89 : ProfileSearch.search lowerScore upperScore (slots.drop 85) 9485006122011791 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 95 266186015041 [10, 17], false, false⟩ : Slot)) (xs := slots.drop 86) (c := 9485006122011791) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut88 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut90 : ProfileSearch.search lowerScore upperScore (slots.drop 84) 9902634787735513 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 94 239447164927 [35], false, false⟩ : Slot)) (xs := slots.drop 85) (c := 9902634787735513) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut89 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut91 : ProfileSearch.search lowerScore upperScore (slots.drop 83) 10333901867788123 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 93 231874874353 [8, 25], false, false⟩ : Slot)) (xs := slots.drop 84) (c := 10333901867788123) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut90 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut92 : ProfileSearch.search lowerScore upperScore (slots.drop 82) 11038479564959303 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 92 141928988671 [5, 9], false, false⟩ : Slot)) (xs := slots.drop 83) (c := 11038479564959303) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut91 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut93 : ProfileSearch.search lowerScore upperScore (slots.drop 81) 11743143361995451 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 91 141911646973 [8, 24], false, false⟩ : Slot)) (xs := slots.drop 82) (c := 11743143361995451) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut92 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut94 : ProfileSearch.search lowerScore upperScore (slots.drop 80) 12470744848048951 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 90 137437872127 [22], false, false⟩ : Slot)) (xs := slots.drop 81) (c := 12470744848048951) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut93 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut95 : ProfileSearch.search lowerScore upperScore (slots.drop 79) 13198423886775442 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 89 137423224633 [13, 14], false, false⟩ : Slot)) (xs := slots.drop 80) (c := 13198423886775442) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut94 (by decide +kernel)
end CodeWhale44.ProfileCertificate

namespace CodeWhale44.ProfileCertificate
open LowSearch ProfileSearch
set_option maxRecDepth 100000 in
theorem cut96 : ProfileSearch.search lowerScore upperScore (slots.drop 78) 13926109170941237 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 88 137422045183 [17], false, false⟩ : Slot)) (xs := slots.drop 79) (c := 13926109170941237) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut95 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut97 : ProfileSearch.search lowerScore upperScore (slots.drop 77) 14677367241351609 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 87 133110050911 [7, 18], false, false⟩ : Slot)) (xs := slots.drop 78) (c := 14677367241351609) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut96 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut98 : ProfileSearch.search lowerScore upperScore (slots.drop 76) 15512624565656813 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 86 119723583487 [5, 14], false, false⟩ : Slot)) (xs := slots.drop 77) (c := 15512624565656813) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut97 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut99 : ProfileSearch.search lowerScore upperScore (slots.drop 75) 16347893091657675 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 85 119721977887 [5, 28], false, false⟩ : Slot)) (xs := slots.drop 76) (c := 16347893091657675) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut98 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut100 : ProfileSearch.search lowerScore upperScore (slots.drop 74) 17210321901034421 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 84 115951599613 [77], false, false⟩ : Slot)) (xs := slots.drop 75) (c := 17210321901034421) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut99 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut101 : ProfileSearch.search lowerScore upperScore (slots.drop 73) 18619649332421711 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 83 70955831677 [5, 8, 9], false, false⟩ : Slot)) (xs := slots.drop 74) (c := 18619649332421711) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut100 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut102 : ProfileSearch.search lowerScore upperScore (slots.drop 72) 20074835304302090 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 82 68719738873 [11, 14], false, false⟩ : Slot)) (xs := slots.drop 73) (c := 20074835304302090) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut101 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut103 : ProfileSearch.search lowerScore upperScore (slots.drop 71) 21530037929464313 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 81 68718952447 [11], false, false⟩ : Slot)) (xs := slots.drop 72) (c := 21530037929464313) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut102 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut104 : ProfileSearch.search lowerScore upperScore (slots.drop 70) 23147723232589157 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 80 61816720351 [5, 24], false, false⟩ : Slot)) (xs := slots.drop 71) (c := 23147723232589157) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut103 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut105 : ProfileSearch.search lowerScore upperScore (slots.drop 69) 24818260185025901 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 79 59860992511 [5, 16], false, false⟩ : Slot)) (xs := slots.drop 70) (c := 24818260185025901) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut104 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut106 : ProfileSearch.search lowerScore upperScore (slots.drop 68) 26543117072588506 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 78 57975824383 [23], false, false⟩ : Slot)) (xs := slots.drop 69) (c := 26543117072588506) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut105 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut107 : ProfileSearch.search lowerScore upperScore (slots.drop 68) 26543117072588506 2418501950686741165438 207785296184375119543295 8590478335 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut108 : ProfileSearch.search lowerScore upperScore (slots.drop 67) 28267974691319685 2418500225829122434259 56669568732546472705023 8589954047 true = false := both (x := (⟨vertex 77 57975799807 [19], true, true⟩ : Slot)) (xs := slots.drop 68) (c := 28267974691319685) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut106 cut107
set_option maxRecDepth 100000 in
theorem cut109 : ProfileSearch.search lowerScore upperScore (slots.drop 66) 30802856673917753 2418500225829122434259 56669568732546472705023 8589954047 true = false := single (x := (⟨vertex 76 39449568337 [10, 12], false, false⟩ : Slot)) (xs := slots.drop 67) (c := 30802856673917753) (v := 2418500225829122434259) (s := 56669568732546472705023) (u := 8589954047) (b := true) cut108 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut110 : ProfileSearch.search lowerScore upperScore (slots.drop 65) 33713150903824340 2418497315534892527672 18890636869589310995455 8589954047 true = false := both (x := (⟨vertex 75 34360786951 [], true, true⟩ : Slot)) (xs := slots.drop 66) (c := 33713150903824340) (v := 2418497315534892527672) (s := 18890636869589310995455) (u := 8589954047) (b := true) cut11 cut109
set_option maxRecDepth 100000 in
theorem cut111 : ProfileSearch.search lowerScore upperScore (slots.drop 64) 36623500643230482 2418494405185153121530 1170938110730140671 8589937663 true = false := both (x := (⟨vertex 74 34360131583 [14], false, false⟩ : Slot)) (xs := slots.drop 65) (c := 36623500643230482) (v := 2418494405185153121530) (s := 1170938110730140671) (u := 8589937663) (b := true) cut10 cut110
set_option maxRecDepth 100000 in
theorem cut112 : ProfileSearch.search lowerScore upperScore (slots.drop 63) 39628548011226668 2418494405185153121530 1170938110730140671 8589937663 true = false := single (x := (⟨vertex 73 33277345663 [37], false, false⟩ : Slot)) (xs := slots.drop 64) (c := 39628548011226668) (v := 2418494405185153121530) (s := 1170938110730140671) (u := 8589937663) (b := true) cut111 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut113 : ProfileSearch.search lowerScore upperScore (slots.drop 62) 43588759226832155 2418494405185153121530 1170938110730140671 8589937663 true = false := single (x := (⟨vertex 72 25251178423 [55], false, false⟩ : Slot)) (xs := slots.drop 63) (c := 43588759226832155) (v := 2418494405185153121530) (s := 1170938110730140671) (u := 8589937663) (b := true) cut112 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut114 : ProfileSearch.search lowerScore upperScore (slots.drop 61) 47548970720972588 2418494405185153121530 1170938110730140671 8589937663 true = false := single (x := (⟨vertex 71 25251176647 [5, 25], false, false⟩ : Slot)) (xs := slots.drop 62) (c := 47548970720972588) (v := 2418494405185153121530) (s := 1170938110730140671) (u := 8589937663) (b := true) cut113 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut115 : ProfileSearch.search lowerScore upperScore (slots.drop 61) 47548970720972588 2418500225862428150934 1181762558828141444095 8589937663 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut116 : ProfileSearch.search lowerScore upperScore (slots.drop 60) 53369647996001992 2418494405185153121530 1170938110730140671 8589937663 true = false := both (x := (⟨vertex 70 17180131327 [], false, false⟩ : Slot)) (xs := slots.drop 61) (c := 53369647996001992) (v := 2418494405185153121530) (s := 1170938110730140671) (u := 8589937663) (b := true) cut114 cut115
set_option maxRecDepth 100000 in
theorem cut117 : ProfileSearch.search lowerScore upperScore (slots.drop 59) 59380429102438415 2418494405185153121530 1170938110730140671 8589937663 true = false := single (x := (⟨vertex 69 16636772863 [7, 8], false, false⟩ : Slot)) (xs := slots.drop 60) (c := 59380429102438415) (v := 2418494405185153121530) (s := 1170938110730140671) (u := 8589937663) (b := true) cut116 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut118 : ProfileSearch.search lowerScore upperScore (slots.drop 58) 65391218808428235 2418494405185153121530 1170938110730140671 8589937663 true = false := single (x := (⟨vertex 68 16636749061 [7, 21], false, false⟩ : Slot)) (xs := slots.drop 59) (c := 65391218808428235) (v := 2418494405185153121530) (s := 1170938110730140671) (u := 8589937663) (b := true) cut117 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut119 : ProfileSearch.search lowerScore upperScore (slots.drop 57) 71861960021084625 2418494405185153121530 1170938110730140671 8589937663 true = false := single (x := (⟨vertex 67 15454180087 [5, 24], false, false⟩ : Slot)) (xs := slots.drop 58) (c := 71861960021084625) (v := 2418494405185153121530) (s := 1170938110730140671) (u := 8589937663) (b := true) cut118 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut120 : ProfileSearch.search lowerScore upperScore (slots.drop 56) 83504735808761087 2418494405185153121530 1170938110730140671 8589937663 true = false := single (x := (⟨vertex 66 8589017071 [8], false, false⟩ : Slot)) (xs := slots.drop 57) (c := 83504735808761087) (v := 2418494405185153121530) (s := 1170938110730140671) (u := 8589937663) (b := true) cut119 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut121 : ProfileSearch.search lowerScore upperScore (slots.drop 55) 95147700356049247 2418494405185153121530 1170938110730140671 8589937663 true = false := single (x := (⟨vertex 65 8588877823 [17], false, false⟩ : Slot)) (xs := slots.drop 56) (c := 95147700356049247) (v := 2418494405185153121530) (s := 1170938110730140671) (u := 8589937663) (b := true) cut120 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut122 : ProfileSearch.search lowerScore upperScore (slots.drop 54) 108511817545769702 2418494405185153121530 1170938110730140671 8589937663 true = false := single (x := (⟨vertex 64 7482723967 [5, 14], false, false⟩ : Slot)) (xs := slots.drop 55) (c := 108511817545769702) (v := 2418494405185153121530) (s := 1170938110730140671) (u := 8589937663) (b := true) cut121 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut123 : ProfileSearch.search lowerScore upperScore (slots.drop 53) 121876125911267008 2418494405185153121530 1170938110730140671 8589937663 true = false := single (x := (⟨vertex 63 7482616927 [5, 18], false, false⟩ : Slot)) (xs := slots.drop 54) (c := 121876125911267008) (v := 2418494405185153121530) (s := 1170938110730140671) (u := 8589937663) (b := true) cut122 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut124 : ProfileSearch.search lowerScore upperScore (slots.drop 52) 135674987836841392 2418494405185153121530 1170938110730140671 8589937663 true = false := single (x := (⟨vertex 62 7246974463 [25], false, false⟩ : Slot)) (xs := slots.drop 53) (c := 135674987836841392) (v := 2418494405185153121530) (s := 1170938110730140671) (u := 8589937663) (b := true) cut123 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut125 : ProfileSearch.search lowerScore upperScore (slots.drop 52) 135674987836841392 2418514045414861646182 3476781119943834623 8589941759 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut126 : ProfileSearch.search lowerScore upperScore (slots.drop 51) 155315217545366044 2418494405185153121530 1170938110730140671 8589937663 true = false := both (x := (⟨vertex 61 5091590143 [12], false, false⟩ : Slot)) (xs := slots.drop 52) (c := 155315217545366044) (v := 2418494405185153121530) (s := 1170938110730140671) (u := 8589937663) (b := true) cut124 cut125
set_option maxRecDepth 100000 in
theorem cut127 : ProfileSearch.search lowerScore upperScore (slots.drop 50) 178597926647516477 2418471122476050971097 18016606123293695 8589937663 true = false := both (x := (⟨vertex 60 4295032831 [], false, false⟩ : Slot)) (xs := slots.drop 51) (c := 178597926647516477) (v := 2418471122476050971097) (s := 18016606123293695) (u := 8589937663) (b := true) cut9 cut126
end CodeWhale44.ProfileCertificate

namespace CodeWhale44.ProfileCertificate
open LowSearch ProfileSearch
set_option maxRecDepth 100000 in
theorem cut128 : ProfileSearch.search lowerScore upperScore (slots.drop 49) 202637749305134120 2418471122476050971097 18016606123293695 8589937663 true = false := single (x := (⟨vertex 59 4159764463 [7], false, false⟩ : Slot)) (xs := slots.drop 50) (c := 202637749305134120) (v := 2418471122476050971097) (s := 18016606123293695) (u := 8589937663) (b := true) cut127 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut129 : ProfileSearch.search lowerScore upperScore (slots.drop 48) 226677938827569296 2418471122476050971097 18016606123293695 8589937663 true = false := single (x := (⟨vertex 58 4159700983 [40], false, false⟩ : Slot)) (xs := slots.drop 49) (c := 226677938827569296) (v := 2418471122476050971097) (s := 18016606123293695) (u := 8589937663) (b := true) cut128 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut130 : ProfileSearch.search lowerScore upperScore (slots.drop 47) 250718317681596907 2418471122476050971097 18016606123293695 8589937663 true = false := single (x := (⟨vertex 57 4159668223 [10], false, false⟩ : Slot)) (xs := slots.drop 48) (c := 250718317681596907) (v := 2418471122476050971097) (s := 18016606123293695) (u := 8589937663) (b := true) cut129 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut131 : ProfileSearch.search lowerScore upperScore (slots.drop 46) 277446552291431341 2418471122476050971097 18016606123293695 8589937663 true = false := single (x := (⟨vertex 56 3741361951 [35], false, false⟩ : Slot)) (xs := slots.drop 47) (c := 277446552291431341) (v := 2418471122476050971097) (s := 18016606123293695) (u := 8589937663) (b := true) cut130 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut132 : ProfileSearch.search lowerScore upperScore (slots.drop 45) 309128242010629265 2418471122476050971097 18016606123293695 8589937663 true = false := single (x := (⟨vertex 55 3156397303 [5, 19], false, false⟩ : Slot)) (xs := slots.drop 46) (c := 309128242010629265) (v := 2418471122476050971097) (s := 18016606123293695) (u := 8589937663) (b := true) cut131 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut133 : ProfileSearch.search lowerScore upperScore (slots.drop 44) 355694370752245212 2418424556347309355150 2207613811711 8589937663 true = false := both (x := (⟨vertex 54 2147483647 [], true, true⟩ : Slot)) (xs := slots.drop 45) (c := 355694370752245212) (v := 2418424556347309355150) (s := 2207613811711) (u := 8589937663) (b := true) cut8 cut132
set_option maxRecDepth 100000 in
theorem cut134 : ProfileSearch.search lowerScore upperScore (slots.drop 43) 402260632721005342 2418424556347309355150 2207613811711 8589937663 true = false := single (x := (⟨vertex 53 2147477503 [18], false, false⟩ : Slot)) (xs := slots.drop 44) (c := 402260632721005342) (v := 2418424556347309355150) (s := 2207613811711) (u := 8589937663) (b := true) cut133 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut135 : ProfileSearch.search lowerScore upperScore (slots.drop 42) 448832801815936405 2418424556347309355150 2207613811711 8589937663 true = false := single (x := (⟨vertex 52 2147205121 [8, 11], false, false⟩ : Slot)) (xs := slots.drop 43) (c := 448832801815936405) (v := 2418424556347309355150) (s := 2207613811711) (u := 8589937663) (b := true) cut134 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut136 : ProfileSearch.search lowerScore upperScore (slots.drop 41) 496912630544143475 2418424556347309355150 2207613811711 8589937663 true = false := single (x := (⟨vertex 51 2079874297 [7, 14], false, false⟩ : Slot)) (xs := slots.drop 42) (c := 496912630544143475) (v := 2418424556347309355150) (s := 2207613811711) (u := 8589937663) (b := true) cut135 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut137 : ProfileSearch.search lowerScore upperScore (slots.drop 40) 544993391217030133 2418424556347309355150 2207613811711 8589937663 true = false := single (x := (⟨vertex 50 2079833983 [26], false, false⟩ : Slot)) (xs := slots.drop 41) (c := 544993391217030133) (v := 2418424556347309355150) (s := 2207613811711) (u := 8589937663) (b := true) cut136 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut138 : ProfileSearch.search lowerScore upperScore (slots.drop 39) 623563395547184140 2418424556347309355150 2207613811711 8589937663 true = false := single (x := (⟨vertex 49 1272750343 [8, 9], false, false⟩ : Slot)) (xs := slots.drop 40) (c := 623563395547184140) (v := 2418424556347309355150) (s := 2207613811711) (u := 8589937663) (b := true) cut137 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut139 : ProfileSearch.search lowerScore upperScore (slots.drop 38) 713749921236077580 2418424556347309355150 2207613811711 8589937663 true = false := single (x := (⟨vertex 48 1108813087 [5, 12], false, false⟩ : Slot)) (xs := slots.drop 39) (c := 713749921236077580) (v := 2418424556347309355150) (s := 2207613811711) (u := 8589937663) (b := true) cut138 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut140 : ProfileSearch.search lowerScore upperScore (slots.drop 38) 713749921236077580 2418517687183750481957 142945102167039 8589937663 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut141 : ProfileSearch.search lowerScore upperScore (slots.drop 37) 806880757677204387 2418424556347309355150 2207613811711 8589937663 true = false := both (x := (⟨vertex 47 1073758207 [], false, false⟩ : Slot)) (xs := slots.drop 38) (c := 806880757677204387) (v := 2418424556347309355150) (s := 2207613811711) (u := 8589937663) (b := true) cut139 cut140
set_option maxRecDepth 100000 in
theorem cut142 : ProfileSearch.search lowerScore upperScore (slots.drop 36) 900013750710683746 2418424556347309355150 2207613811711 8589937663 true = false := single (x := (⟨vertex 46 1073733343 [31], false, false⟩ : Slot)) (xs := slots.drop 37) (c := 900013750710683746) (v := 2418424556347309355150) (s := 2207613811711) (u := 8589937663) (b := true) cut141 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut143 : ProfileSearch.search lowerScore upperScore (slots.drop 35) 996175242304120900 2418424556347309355150 2207613811711 8589937663 true = false := single (x := (⟨vertex 45 1039917313 [7, 11], false, false⟩ : Slot)) (xs := slots.drop 36) (c := 996175242304120900) (v := 2418424556347309355150) (s := 2207613811711) (u := 8589937663) (b := true) cut142 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut144 : ProfileSearch.search lowerScore upperScore (slots.drop 34) 1153296068896175348 2418424556347309355150 2207613811711 8589937663 true = false := single (x := (⟨vertex 44 636452863 [9], false, false⟩ : Slot)) (xs := slots.drop 35) (c := 1153296068896175348) (v := 2418424556347309355150) (s := 2207613811711) (u := 8589937663) (b := true) cut143 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut145 : ProfileSearch.search lowerScore upperScore (slots.drop 33) 1315526193861513360 2418424556347309355150 2207613811711 8589937663 true = false := single (x := (⟨vertex 43 616408327 [7, 9], false, false⟩ : Slot)) (xs := slots.drop 34) (c := 1315526193861513360) (v := 2418424556347309355150) (s := 2207613811711) (u := 8589937663) (b := true) cut144 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut146 : ProfileSearch.search lowerScore upperScore (slots.drop 32) 1495898084499370169 2418424556347309355150 2207613811711 8589937663 true = false := single (x := (⟨vertex 42 554410111 [5, 9], false, false⟩ : Slot)) (xs := slots.drop 33) (c := 1495898084499370169) (v := 2418424556347309355150) (s := 2207613811711) (u := 8589937663) (b := true) cut145 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut147 : ProfileSearch.search lowerScore upperScore (slots.drop 31) 1682164023467854451 2418238290408340870868 8590556159 3071 true = false := both (x := (⟨vertex 41 536866807 [33], true, true⟩ : Slot)) (xs := slots.drop 32) (c := 1682164023467854451) (v := 2418238290408340870868) (s := 8590556159) (u := 3071) (b := true) cut7 cut146
set_option maxRecDepth 100000 in
theorem cut148 : ProfileSearch.search lowerScore upperScore (slots.drop 30) 1874485539439280808 2418238290408340870868 8590556159 3071 true = false := single (x := (⟨vertex 40 519962623 [7], false, false⟩ : Slot)) (xs := slots.drop 31) (c := 1874485539439280808) (v := 2418238290408340870868) (s := 8590556159) (u := 3071) (b := true) cut147 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut149 : ProfileSearch.search lowerScore upperScore (slots.drop 29) 2095267190092604676 2418238290408340870868 8590556159 3071 true = false := single (x := (⟨vertex 39 452936191 [5, 7], false, false⟩ : Slot)) (xs := slots.drop 30) (c := 2095267190092604676) (v := 2418238290408340870868) (s := 8590556159) (u := 3071) (b := true) cut148 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut150 : ProfileSearch.search lowerScore upperScore (slots.drop 28) 2456011013337207601 2418238290408340870868 8590556159 3071 true = false := single (x := (⟨vertex 38 277205023 [24], false, false⟩ : Slot)) (xs := slots.drop 29) (c := 2456011013337207601) (v := 2418238290408340870868) (s := 8590556159) (u := 3071) (b := true) cut149 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut151 : ProfileSearch.search lowerScore upperScore (slots.drop 27) 2840657075695177163 2418238290408340870868 8590556159 3071 true = false := single (x := (⟨vertex 37 259979263 [10], false, false⟩ : Slot)) (xs := slots.drop 28) (c := 2840657075695177163) (v := 2418238290408340870868) (s := 8590556159) (u := 3071) (b := true) cut150 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut152 : ProfileSearch.search lowerScore upperScore (slots.drop 26) 3268365931291764754 2418238290408340870868 8590556159 3071 true = false := single (x := (⟨vertex 36 233803903 [5, 8], false, false⟩ : Slot)) (xs := slots.drop 27) (c := 3268365931291764754) (v := 2418238290408340870868) (s := 8590556159) (u := 3071) (b := true) cut151 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut153 : ProfileSearch.search lowerScore upperScore (slots.drop 25) 4123669435034442457 2418238290408340870868 8590556159 3071 true = false := single (x := (⟨vertex 35 116917561 [5, 14], false, false⟩ : Slot)) (xs := slots.drop 26) (c := 4123669435034442457) (v := 2418238290408340870868) (s := 8590556159) (u := 3071) (b := true) cut152 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut154 : ProfileSearch.search lowerScore upperScore (slots.drop 24) 4978982726948973040 2418238290408340870868 8590556159 3071 true = false := single (x := (⟨vertex 34 116916223 [5], false, false⟩ : Slot)) (xs := slots.drop 25) (c := 4978982726948973040) (v := 2418238290408340870868) (s := 8590556159) (u := 3071) (b := true) cut153 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut155 : ProfileSearch.search lowerScore upperScore (slots.drop 23) 6469110226206647427 2416748162909083196481 621567 1023 true = false := both (x := (⟨vertex 33 67108351 [11], true, true⟩ : Slot)) (xs := slots.drop 24) (c := 6469110226206647427) (v := 2416748162909083196481) (s := 621567) (u := 1023) (b := true) cut6 cut154
set_option maxRecDepth 100000 in
theorem cut156 : ProfileSearch.search lowerScore upperScore (slots.drop 23) 6469110226206647427 2418514417126246960871 4295588863 525311 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut157 : ProfileSearch.search lowerScore upperScore (slots.drop 22) 8235364443370411817 2416748162909083196481 621567 1023 true = false := both (x := (⟨vertex 32 56616991 [19], false, false⟩ : Slot)) (xs := slots.drop 23) (c := 8235364443370411817) (v := 2416748162909083196481) (s := 621567) (u := 1023) (b := true) cut155 cut156
set_option maxRecDepth 100000 in
theorem cut158 : ProfileSearch.search lowerScore upperScore (slots.drop 21) 11215620174644329055 2416748162909083196481 621567 1023 true = false := single (x := (⟨vertex 31 33554167 [22], false, false⟩ : Slot)) (xs := slots.drop 22) (c := 11215620174644329055) (v := 2416748162909083196481) (s := 621567) (u := 1023) (b := true) cut157 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut159 : ProfileSearch.search lowerScore upperScore (slots.drop 20) 14748128889740736795 2416748162909083196481 621567 1023 true = false := single (x := (⟨vertex 30 28308493 [25], false, false⟩ : Slot)) (xs := slots.drop 21) (c := 14748128889740736795) (v := 2416748162909083196481) (s := 621567) (u := 1023) (b := true) cut158 (by decide +kernel)
end CodeWhale44.ProfileCertificate

namespace CodeWhale44.ProfileCertificate
open LowSearch ProfileSearch
set_option maxRecDepth 100000 in
theorem cut160 : ProfileSearch.search lowerScore upperScore (slots.drop 19) 20520030217817716629 2416748162909083196481 621567 1023 true = false := single (x := (⟨vertex 29 17325313 [24], false, false⟩ : Slot)) (xs := slots.drop 20) (c := 20520030217817716629) (v := 2416748162909083196481) (s := 621567) (u := 1023) (b := true) cut159 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut161 : ProfileSearch.search lowerScore upperScore (slots.drop 19) 20520030217817716629 2422708638932964083854 269057023 66559 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut162 : ProfileSearch.search lowerScore upperScore (slots.drop 18) 26480506241698604002 2416748162909083196481 621567 1023 true = false := both (x := (⟨vertex 28 16777183 [16], false, false⟩ : Slot)) (xs := slots.drop 19) (c := 26480506241698604002) (v := 2416748162909083196481) (s := 621567) (u := 1023) (b := true) cut160 cut161
set_option maxRecDepth 100000 in
theorem cut163 : ProfileSearch.search lowerScore upperScore (slots.drop 17) 32634797966265618442 2416748162909083196481 621567 1023 true = false := single (x := (⟨vertex 27 16248823 [20], false, false⟩ : Slot)) (xs := slots.drop 18) (c := 32634797966265618442) (v := 2416748162909083196481) (s := 621567) (u := 1023) (b := true) cut162 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut164 : ProfileSearch.search lowerScore upperScore (slots.drop 16) 38789135141536250438 2416748162909083196481 621567 1023 true = false := single (x := (⟨vertex 26 16248703 [10], false, false⟩ : Slot)) (xs := slots.drop 17) (c := 38789135141536250438) (v := 2416748162909083196481) (s := 621567) (u := 1023) (b := true) cut163 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut165 : ProfileSearch.search lowerScore upperScore (slots.drop 16) 38789135141536250438 2423813179964917499335 34175999 525311 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut166 : ProfileSearch.search lowerScore upperScore (slots.drop 15) 45854152197370553292 2416748162909083196481 621567 1023 true = false := both (x := (⟨vertex 25 14154247 [19], false, false⟩ : Slot)) (xs := slots.drop 16) (c := 45854152197370553292) (v := 2416748162909083196481) (s := 621567) (u := 1023) (b := true) cut164 cut165
set_option maxRecDepth 100000 in
theorem cut167 : ProfileSearch.search lowerScore upperScore (slots.drop 14) 57397953854079260873 2416748162909083196481 621567 1023 true = false := single (x := (⟨vertex 24 8662657 [5, 9], false, false⟩ : Slot)) (xs := slots.drop 15) (c := 57397953854079260873) (v := 2416748162909083196481) (s := 621567) (u := 1023) (b := true) cut166 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut168 : ProfileSearch.search lowerScore upperScore (slots.drop 13) 71527980478581951601 2416748162909083196481 621567 1023 true = false := single (x := (⟨vertex 23 7077127 [5, 7], false, false⟩ : Slot)) (xs := slots.drop 14) (c := 71527980478581951601) (v := 2416748162909083196481) (s := 621567) (u := 1023) (b := true) cut167 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut169 : ProfileSearch.search lowerScore upperScore (slots.drop 13) 71527980478581951601 2440590205561782353820 4815871 3071 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut170 : ProfileSearch.search lowerScore upperScore (slots.drop 12) 95370023131281108940 2416748162909083196481 621567 1023 true = false := both (x := (⟨vertex 22 4194271 [11], false, false⟩ : Slot)) (xs := slots.drop 13) (c := 95370023131281108940) (v := 2416748162909083196481) (s := 621567) (u := 1023) (b := true) cut168 cut169
set_option maxRecDepth 100000 in
theorem cut171 : ProfileSearch.search lowerScore upperScore (slots.drop 11) 143059617285682319706 2416748162909083196481 621567 1023 true = false := single (x := (⟨vertex 21 2096893 [17], false, false⟩ : Slot)) (xs := slots.drop 12) (c := 143059617285682319706) (v := 2416748162909083196481) (s := 621567) (u := 1023) (b := true) cut170 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut172 : ProfileSearch.search lowerScore upperScore (slots.drop 10) 192293937447112803192 2416748162909083196481 621567 1023 true = false := single (x := (⟨vertex 20 2031103 [7], false, false⟩ : Slot)) (xs := slots.drop 11) (c := 192293937447112803192) (v := 2416748162909083196481) (s := 621567) (u := 1023) (b := true) cut171 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut173 : ProfileSearch.search lowerScore upperScore (slots.drop 9) 248814055924586660293 2360228044431609339380 97279 863 true = false := both (x := (⟨vertex 19 1769281 [5, 7], true, true⟩ : Slot)) (xs := slots.drop 10) (c := 248814055924586660293) (v := 2360228044431609339380) (s := 97279) (u := 863) (b := true) cut5 cut172
set_option maxRecDepth 100000 in
theorem cut174 : ProfileSearch.search lowerScore upperScore (slots.drop 9) 248814055924586660293 2455595703446459113056 359423 66399 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut175 : ProfileSearch.search lowerScore upperScore (slots.drop 8) 344181714939436433969 2360228044431609339380 97279 863 true = false := both (x := (⟨vertex 18 1048573 [16], false, false⟩ : Slot)) (xs := slots.drop 9) (c := 344181714939436433969) (v := 2360228044431609339380) (s := 97279) (u := 863) (b := true) cut173 cut174
set_option maxRecDepth 100000 in
theorem cut176 : ProfileSearch.search lowerScore upperScore (slots.drop 7) 439560835019371367268 2360228044431609339380 97279 863 true = false := single (x := (⟨vertex 17 1048447 [8], false, false⟩ : Slot)) (xs := slots.drop 8) (c := 439560835019371367268) (v := 2360228044431609339380) (s := 97279) (u := 863) (b := true) cut175 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut177 : ProfileSearch.search lowerScore upperScore (slots.drop 6) 630295880199793018647 2169492999251187688001 31743 863 true = false := both (x := (⟨vertex 16 524287 [], false, false⟩ : Slot)) (xs := slots.drop 7) (c := 630295880199793018647) (v := 2169492999251187688001) (s := 31743) (u := 863) (b := true) cut4 cut176
set_option maxRecDepth 100000 in
theorem cut178 : ProfileSearch.search lowerScore upperScore (slots.drop 10) 192293937447112803192 2360252058160504311188 64511 9055 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut179 : ProfileSearch.search lowerScore upperScore (slots.drop 24) 4978982726948973040 2416772176637978168289 588799 9215 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut180 : ProfileSearch.search lowerScore upperScore (slots.drop 32) 1495898084499370169 2418262304137235842676 8590523391 11263 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut181 : ProfileSearch.search lowerScore upperScore (slots.drop 45) 309128242010629265 2418448570076204326958 2207613778943 8589945855 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut182 : ProfileSearch.search lowerScore upperScore (slots.drop 66) 30802856673917753 2418495136204945942905 18016606123260927 8589945855 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut183 : ProfileSearch.search lowerScore upperScore (slots.drop 68) 26543117072588506 2418498046499175849492 37778949879563284970495 8589945855 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut184 : ProfileSearch.search lowerScore upperScore (slots.drop 91) 7266446124037635 2418499771356794580671 188894677331391931808767 8590470143 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut185 : ProfileSearch.search lowerScore upperScore (slots.drop 96) 5561311373692239 2418500135201171821561 1267650789122906732888635014143 8590502911 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut186 : ProfileSearch.search lowerScore upperScore (slots.drop 156) 862444373838739 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut187 : ProfileSearch.search lowerScore upperScore (slots.drop 156) 862444373838739 2418500464813269685963 46768052394588893424350384643347304209772978961407 8590523391 false = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut188 : ProfileSearch.search lowerScore upperScore (slots.drop 155) 885181394443663 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := both (x := (⟨vertex 165 4398113619967 [], false, true⟩ : Slot)) (xs := slots.drop 156) (c := 885181394443663) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut186 cut187
set_option maxRecDepth 100000 in
theorem cut189 : ProfileSearch.search lowerScore upperScore (slots.drop 154) 907918480099911 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 164 4398101036863 [18], false, false⟩ : Slot)) (xs := slots.drop 155) (c := 907918480099911) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut188 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut190 : ProfileSearch.search lowerScore upperScore (slots.drop 153) 930658493438627 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 163 4397534799583 [14, 15], false, false⟩ : Slot)) (xs := slots.drop 154) (c := 930658493438627) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut189 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut191 : ProfileSearch.search lowerScore upperScore (slots.drop 152) 954135427366581 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 162 4259499997183 [50], false, false⟩ : Slot)) (xs := slots.drop 153) (c := 954135427366581) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut190 (by decide +kernel)
end CodeWhale44.ProfileCertificate

namespace CodeWhale44.ProfileCertificate
open LowSearch ProfileSearch
set_option maxRecDepth 100000 in
theorem cut192 : ProfileSearch.search lowerScore upperScore (slots.drop 151) 977612544551968 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 161 4259466748423 [10, 22], false, false⟩ : Slot)) (xs := slots.drop 152) (c := 977612544551968) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut191 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut193 : ProfileSearch.search lowerScore upperScore (slots.drop 150) 1001092191840287 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 160 4259007759871 [7, 21], false, false⟩ : Slot)) (xs := slots.drop 151) (c := 1001092191840287) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut192 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut194 : ProfileSearch.search lowerScore upperScore (slots.drop 149) 1024572012893299 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 159 4258976240671 [10, 17], false, false⟩ : Slot)) (xs := slots.drop 150) (c := 1024572012893299) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut193 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut195 : ProfileSearch.search lowerScore upperScore (slots.drop 148) 1048812195710884 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 158 4125381427711 [7, 20], false, false⟩ : Slot)) (xs := slots.drop 149) (c := 1048812195710884) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut194 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut196 : ProfileSearch.search lowerScore upperScore (slots.drop 147) 1074088528572008 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 157 3956270102527 [5, 24], false, false⟩ : Slot)) (xs := slots.drop 148) (c := 1074088528572008) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut195 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut197 : ProfileSearch.search lowerScore upperScore (slots.drop 146) 1099364862892070 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 156 3956269874173 [140], false, false⟩ : Slot)) (xs := slots.drop 147) (c := 1099364862892070) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut196 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut198 : ProfileSearch.search lowerScore upperScore (slots.drop 145) 1129329251211835 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 155 3337294889281 [5, 64], false, false⟩ : Slot)) (xs := slots.drop 146) (c := 1129329251211835) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut197 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut199 : ProfileSearch.search lowerScore upperScore (slots.drop 144) 1160268403513468 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 154 3232150610497 [5, 62], false, false⟩ : Slot)) (xs := slots.drop 145) (c := 1160268403513468) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut198 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut200 : ProfileSearch.search lowerScore upperScore (slots.drop 143) 1198627541302546 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 153 2606940764671 [9, 14], false, false⟩ : Slot)) (xs := slots.drop 144) (c := 1198627541302546) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut199 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut201 : ProfileSearch.search lowerScore upperScore (slots.drop 142) 1236987657612710 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 152 2606874264703 [11, 12], false, false⟩ : Slot)) (xs := slots.drop 143) (c := 1236987657612710) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut200 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut202 : ProfileSearch.search lowerScore upperScore (slots.drop 141) 1281024104740633 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 151 2270846231293 [11, 24], false, false⟩ : Slot)) (xs := slots.drop 142) (c := 1281024104740633) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut201 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut203 : ProfileSearch.search lowerScore upperScore (slots.drop 140) 1326492507373247 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 150 2199329516983 [12, 19], false, false⟩ : Slot)) (xs := slots.drop 141) (c := 1326492507373247) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut202 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut204 : ProfileSearch.search lowerScore upperScore (slots.drop 139) 1371967079836254 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 149 2199031119673 [14, 22], false, false⟩ : Slot)) (xs := slots.drop 140) (c := 1371967079836254) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut203 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut205 : ProfileSearch.search lowerScore upperScore (slots.drop 138) 1417442162549889 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 148 2199006445567 [33], false, false⟩ : Slot)) (xs := slots.drop 139) (c := 1417442162549889) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut204 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut206 : ProfileSearch.search lowerScore upperScore (slots.drop 137) 1462921972334978 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 147 2198777885671 [14, 17], false, false⟩ : Slot)) (xs := slots.drop 138) (c := 1462921972334978) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut205 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut207 : ProfileSearch.search lowerScore upperScore (slots.drop 136) 1508401912255228 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 146 2198771594143 [13, 14], false, false⟩ : Slot)) (xs := slots.drop 137) (c := 1508401912255228) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut206 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut208 : ProfileSearch.search lowerScore upperScore (slots.drop 135) 1553882372636075 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 145 2198746432261 [17, 18], false, false⟩ : Slot)) (xs := slots.drop 136) (c := 1553882372636075) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut207 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut209 : ProfileSearch.search lowerScore upperScore (slots.drop 134) 1599368385524782 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 144 2198478029821 [124], false, false⟩ : Slot)) (xs := slots.drop 135) (c := 1599368385524782) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut208 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut210 : ProfileSearch.search lowerScore upperScore (slots.drop 133) 1646321972945366 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 143 2129762718751 [7, 28], false, false⟩ : Slot)) (xs := slots.drop 134) (c := 1646321972945366) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut209 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut211 : ProfileSearch.search lowerScore upperScore (slots.drop 132) 1693276196121299 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 142 2129733881983 [10, 11], false, false⟩ : Slot)) (xs := slots.drop 133) (c := 1693276196121299) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut210 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut212 : ProfileSearch.search lowerScore upperScore (slots.drop 131) 1740235860622198 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 141 2129487104791 [10, 21], false, false⟩ : Slot)) (xs := slots.drop 132) (c := 1740235860622198) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut211 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut213 : ProfileSearch.search lowerScore upperScore (slots.drop 130) 1790788529262303 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 140 1978134937087 [5, 29], false, false⟩ : Slot)) (xs := slots.drop 131) (c := 1790788529262303) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut212 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut214 : ProfileSearch.search lowerScore upperScore (slots.drop 129) 1842993120189732 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 139 1915540342783 [5, 22], false, false⟩ : Slot)) (xs := slots.drop 130) (c := 1842993120189732) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut213 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut215 : ProfileSearch.search lowerScore upperScore (slots.drop 128) 1895204072077734 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 138 1915306968823 [5, 8, 11], false, false⟩ : Slot)) (xs := slots.drop 129) (c := 1895204072077734) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut214 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut216 : ProfileSearch.search lowerScore upperScore (slots.drop 127) 1949106266811299 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 137 1855212027901 [116], false, false⟩ : Slot)) (xs := slots.drop 128) (c := 1949106266811299) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut215 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut217 : ProfileSearch.search lowerScore upperScore (slots.drop 126) 2003008464862129 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 136 1855211913727 [5, 26], false, false⟩ : Slot)) (xs := slots.drop 127) (c := 2003008464862129) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut216 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut218 : ProfileSearch.search lowerScore upperScore (slots.drop 125) 2056916823208159 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 135 1854999912223 [8, 23], false, false⟩ : Slot)) (xs := slots.drop 126) (c := 2056916823208159) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut217 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut219 : ProfileSearch.search lowerScore upperScore (slots.drop 124) 2110825379606853 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 134 1854993097207 [5, 7, 13], false, false⟩ : Slot)) (xs := slots.drop 125) (c := 2110825379606853) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut218 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut220 : ProfileSearch.search lowerScore upperScore (slots.drop 123) 2164734155001419 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 133 1854985561591 [5, 8, 10], false, false⟩ : Slot)) (xs := slots.drop 124) (c := 2164734155001419) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut219 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut221 : ProfileSearch.search lowerScore upperScore (slots.drop 122) 2241453454881030 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 132 1303452979327 [9, 16], false, false⟩ : Slot)) (xs := slots.drop 123) (c := 2241453454881030) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut220 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut222 : ProfileSearch.search lowerScore upperScore (slots.drop 121) 2318182084479167 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 131 1303294487647 [9, 21], false, false⟩ : Slot)) (xs := slots.drop 122) (c := 2318182084479167) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut221 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut223 : ProfileSearch.search lowerScore upperScore (slots.drop 120) 2409131207721070 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 130 1099515821983 [11, 14], false, false⟩ : Slot)) (xs := slots.drop 121) (c := 2409131207721070) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut222 (by decide +kernel)
end CodeWhale44.ProfileCertificate

namespace CodeWhale44.ProfileCertificate
open LowSearch ProfileSearch
set_option maxRecDepth 100000 in
theorem cut224 : ProfileSearch.search lowerScore upperScore (slots.drop 119) 2500081371793088 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 129 1099503239167 [11], false, false⟩ : Slot)) (xs := slots.drop 120) (c := 2500081371793088) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut223 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut225 : ProfileSearch.search lowerScore upperScore (slots.drop 118) 2591031796076357 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 128 1099500093463 [11, 18], false, false⟩ : Slot)) (xs := slots.drop 119) (c := 2591031796076357) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut224 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut226 : ProfileSearch.search lowerScore upperScore (slots.drop 117) 2681982675732898 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 127 1099494588481 [11, 22], false, false⟩ : Slot)) (xs := slots.drop 118) (c := 2681982675732898) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut225 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut227 : ProfileSearch.search lowerScore upperScore (slots.drop 116) 2772943336253994 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 126 1099376361463 [88], false, false⟩ : Slot)) (xs := slots.drop 117) (c := 2772943336253994) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut226 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut228 : ProfileSearch.search lowerScore upperScore (slots.drop 115) 2863904170268451 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 125 1099374264577 [16, 17], false, false⟩ : Slot)) (xs := slots.drop 116) (c := 2863904170268451) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut227 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut229 : ProfileSearch.search lowerScore upperScore (slots.drop 114) 2954876196045803 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 124 1099239014911 [8, 13], false, false⟩ : Slot)) (xs := slots.drop 115) (c := 2954876196045803) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut228 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut230 : ProfileSearch.search lowerScore upperScore (slots.drop 113) 3048782851256721 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 123 1064887251871 [10, 14], false, false⟩ : Slot)) (xs := slots.drop 114) (c := 3048782851256721) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut229 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut231 : ProfileSearch.search lowerScore upperScore (slots.drop 112) 3142689841567489 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 122 1064883451903 [40], false, false⟩ : Slot)) (xs := slots.drop 113) (c := 3142689841567489) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut230 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut232 : ProfileSearch.search lowerScore upperScore (slots.drop 111) 3236609041980333 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 121 1064745010183 [8, 26], false, false⟩ : Slot)) (xs := slots.drop 112) (c := 3236609041980333) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut231 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut233 : ProfileSearch.search lowerScore upperScore (slots.drop 110) 3333569773250711 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 120 1031345356927 [7, 20], false, false⟩ : Slot)) (xs := slots.drop 111) (c := 3333569773250711) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut232 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut234 : ProfileSearch.search lowerScore upperScore (slots.drop 109) 3437991029744884 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 119 957659420671 [5, 21], false, false⟩ : Slot)) (xs := slots.drop 110) (c := 3437991029744884) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut233 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut235 : ProfileSearch.search lowerScore upperScore (slots.drop 108) 3545793397214521 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 118 927623412613 [14, 19], false, false⟩ : Slot)) (xs := slots.drop 109) (c := 3545793397214521) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut234 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut236 : ProfileSearch.search lowerScore upperScore (slots.drop 107) 3653596938375700 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 117 927613313281 [7, 34], false, false⟩ : Slot)) (xs := slots.drop 108) (c := 3653596938375700) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut235 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut237 : ProfileSearch.search lowerScore upperScore (slots.drop 106) 3761401327842744 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 116 927606013951 [5, 10], false, false⟩ : Slot)) (xs := slots.drop 107) (c := 3761401327842744) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut236 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut238 : ProfileSearch.search lowerScore upperScore (slots.drop 105) 3881260253791853 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 115 834314167327 [5, 34], false, false⟩ : Slot)) (xs := slots.drop 106) (c := 3881260253791853) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut237 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut239 : ProfileSearch.search lowerScore upperScore (slots.drop 104) 4005016862986268 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 114 808037652703 [71], false, false⟩ : Slot)) (xs := slots.drop 105) (c := 4005016862986268) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut238 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut240 : ProfileSearch.search lowerScore upperScore (slots.drop 103) 4181162421051972 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 113 567712300543 [48], false, false⟩ : Slot)) (xs := slots.drop 104) (c := 4181162421051972) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut239 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut241 : ProfileSearch.search lowerScore upperScore (slots.drop 102) 4357328350112710 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 112 567646652977 [5, 49], false, false⟩ : Slot)) (xs := slots.drop 103) (c := 4357328350112710) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut240 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut242 : ProfileSearch.search lowerScore upperScore (slots.drop 101) 4539250191700265 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 111 549686607871 [13], false, false⟩ : Slot)) (xs := slots.drop 102) (c := 4539250191700265) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut241 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut243 : ProfileSearch.search lowerScore upperScore (slots.drop 100) 4727088760125227 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 110 532372030081 [95], false, false⟩ : Slot)) (xs := slots.drop 101) (c := 4727088760125227) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut242 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut244 : ProfileSearch.search lowerScore upperScore (slots.drop 99) 4921011750292355 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 109 515668616257 [10, 20], false, false⟩ : Slot)) (xs := slots.drop 100) (c := 4921011750292355) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut243 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut245 : ProfileSearch.search lowerScore upperScore (slots.drop 98) 5129850777862056 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 108 478837701763 [5, 8], false, false⟩ : Slot)) (xs := slots.drop 99) (c := 5129850777862056) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut244 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut246 : ProfileSearch.search lowerScore upperScore (slots.drop 97) 5338692992955663 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 107 478830393343 [36], false, false⟩ : Slot)) (xs := slots.drop 98) (c := 5338692992955663) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut245 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut247 : ProfileSearch.search lowerScore upperScore (slots.drop 96) 5561311373692239 2418500442076249081039 41832469996426247580783137586175 8590523391 false = false := single (x := (⟨vertex 106 449199206593 [7, 32], false, false⟩ : Slot)) (xs := slots.drop 97) (c := 5561311373692239) (v := 2418500442076249081039) (s := 41832469996426247580783137586175) (u := 8590523391) (b := false) cut246 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut248 : ProfileSearch.search lowerScore upperScore (slots.drop 95) 5868186450951717 2418500135201171821561 1267650789122906732888635014143 8590502911 false = false := both (x := (⟨vertex 105 325865498407 [12, 14], true, true⟩ : Slot)) (xs := slots.drop 96) (c := 5868186450951717) (v := 2418500135201171821561) (s := 1267650789122906732888635014143) (u := 8590502911) (b := false) cut185 cut247
set_option maxRecDepth 100000 in
theorem cut249 : ProfileSearch.search lowerScore upperScore (slots.drop 94) 6175063650470517 2418500135201171821561 1267650789122906732888635014143 8590502911 false = false := single (x := (⟨vertex 104 325863244831 [9, 16], false, false⟩ : Slot)) (xs := slots.drop 95) (c := 6175063650470517) (v := 2418500135201171821561) (s := 1267650789122906732888635014143) (u := 8590502911) (b := false) cut248 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut250 : ProfileSearch.search lowerScore upperScore (slots.drop 93) 6538808376383524 2418500135201171821561 1267650789122906732888635014143 8590502911 false = false := single (x := (⟨vertex 103 274918075441 [9, 23], false, false⟩ : Slot)) (xs := slots.drop 94) (c := 6538808376383524) (v := 2418500135201171821561) (s := 1267650789122906732888635014143) (u := 8590502911) (b := false) cut249 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut251 : ProfileSearch.search lowerScore upperScore (slots.drop 92) 6902601746884117 2418500135201171821561 1267650789122906732888635014143 8590502911 false = false := single (x := (⟨vertex 102 274881314803 [18], false, false⟩ : Slot)) (xs := slots.drop 93) (c := 6902601746884117) (v := 2418500135201171821561) (s := 1267650789122906732888635014143) (u := 8590502911) (b := false) cut250 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut252 : ProfileSearch.search lowerScore upperScore (slots.drop 91) 7266446124037635 2418500135201171821561 1267650789122906732888635014143 8590502911 false = false := single (x := (⟨vertex 101 274842779713 [13, 16], false, false⟩ : Slot)) (xs := slots.drop 92) (c := 7266446124037635) (v := 2418500135201171821561) (s := 1267650789122906732888635014143) (u := 8590502911) (b := false) cut251 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut253 : ProfileSearch.search lowerScore upperScore (slots.drop 90) 7630290501278525 2418499771356794580671 188894677331391931808767 8590470143 false = false := both (x := (⟨vertex 100 274842779647 [15], true, true⟩ : Slot)) (xs := slots.drop 91) (c := 7630290501278525) (v := 2418499771356794580671) (s := 188894677331391931808767) (u := 8590470143) (b := false) cut184 cut252
set_option maxRecDepth 100000 in
theorem cut254 : ProfileSearch.search lowerScore upperScore (slots.drop 89) 7994135572418061 2418499771356794580671 188894677331391931808767 8590470143 false = false := single (x := (⟨vertex 99 274842255487 [52], false, false⟩ : Slot)) (xs := slots.drop 90) (c := 7994135572418061) (v := 2418499771356794580671) (s := 188894677331391931808767) (u := 8590470143) (b := false) cut253 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut255 : ProfileSearch.search lowerScore upperScore (slots.drop 88) 8358022634307656 2418499771356794580671 188894677331391931808767 8590470143 false = false := single (x := (⟨vertex 98 274810540063 [8, 17], false, false⟩ : Slot)) (xs := slots.drop 89) (c := 8358022634307656) (v := 2418499771356794580671) (s := 188894677331391931808767) (u := 8590470143) (b := false) cut254 (by decide +kernel)
end CodeWhale44.ProfileCertificate

namespace CodeWhale44.ProfileCertificate
open LowSearch ProfileSearch
set_option maxRecDepth 100000 in
theorem cut256 : ProfileSearch.search lowerScore upperScore (slots.drop 87) 8733654628549147 2418499771356794580671 188894677331391931808767 8590470143 false = false := single (x := (⟨vertex 97 266218004677 [10, 18], false, false⟩ : Slot)) (xs := slots.drop 88) (c := 8733654628549147) (v := 2418499771356794580671) (s := 188894677331391931808767) (u := 8590470143) (b := false) cut255 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut257 : ProfileSearch.search lowerScore upperScore (slots.drop 86) 9109328985162925 2418499771356794580671 188894677331391931808767 8590470143 false = false := single (x := (⟨vertex 96 266187984991 [7, 21], false, false⟩ : Slot)) (xs := slots.drop 87) (c := 9109328985162925) (v := 2418499771356794580671) (s := 188894677331391931808767) (u := 8590470143) (b := false) cut256 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut258 : ProfileSearch.search lowerScore upperScore (slots.drop 85) 9485006122011791 2418499771356794580671 188894677331391931808767 8590470143 false = false := single (x := (⟨vertex 95 266186015041 [10, 17], false, false⟩ : Slot)) (xs := slots.drop 86) (c := 9485006122011791) (v := 2418499771356794580671) (s := 188894677331391931808767) (u := 8590470143) (b := false) cut257 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut259 : ProfileSearch.search lowerScore upperScore (slots.drop 84) 9902634787735513 2418499771356794580671 188894677331391931808767 8590470143 false = false := single (x := (⟨vertex 94 239447164927 [35], false, false⟩ : Slot)) (xs := slots.drop 85) (c := 9902634787735513) (v := 2418499771356794580671) (s := 188894677331391931808767) (u := 8590470143) (b := false) cut258 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut260 : ProfileSearch.search lowerScore upperScore (slots.drop 83) 10333901867788123 2418499771356794580671 188894677331391931808767 8590470143 false = false := single (x := (⟨vertex 93 231874874353 [8, 25], false, false⟩ : Slot)) (xs := slots.drop 84) (c := 10333901867788123) (v := 2418499771356794580671) (s := 188894677331391931808767) (u := 8590470143) (b := false) cut259 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut261 : ProfileSearch.search lowerScore upperScore (slots.drop 82) 11038479564959303 2418499771356794580671 188894677331391931808767 8590470143 false = false := single (x := (⟨vertex 92 141928988671 [5, 9], false, false⟩ : Slot)) (xs := slots.drop 83) (c := 11038479564959303) (v := 2418499771356794580671) (s := 188894677331391931808767) (u := 8590470143) (b := false) cut260 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut262 : ProfileSearch.search lowerScore upperScore (slots.drop 81) 11743143361995451 2418499771356794580671 188894677331391931808767 8590470143 false = false := single (x := (⟨vertex 91 141911646973 [8, 24], false, false⟩ : Slot)) (xs := slots.drop 82) (c := 11743143361995451) (v := 2418499771356794580671) (s := 188894677331391931808767) (u := 8590470143) (b := false) cut261 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut263 : ProfileSearch.search lowerScore upperScore (slots.drop 80) 12470744848048951 2418499771356794580671 188894677331391931808767 8590470143 false = false := single (x := (⟨vertex 90 137437872127 [22], false, false⟩ : Slot)) (xs := slots.drop 81) (c := 12470744848048951) (v := 2418499771356794580671) (s := 188894677331391931808767) (u := 8590470143) (b := false) cut262 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut264 : ProfileSearch.search lowerScore upperScore (slots.drop 79) 13198423886775442 2418499771356794580671 188894677331391931808767 8590470143 false = false := single (x := (⟨vertex 89 137423224633 [13, 14], false, false⟩ : Slot)) (xs := slots.drop 80) (c := 13198423886775442) (v := 2418499771356794580671) (s := 188894677331391931808767) (u := 8590470143) (b := false) cut263 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut265 : ProfileSearch.search lowerScore upperScore (slots.drop 78) 13926109170941237 2418499771356794580671 188894677331391931808767 8590470143 false = false := single (x := (⟨vertex 88 137422045183 [17], false, false⟩ : Slot)) (xs := slots.drop 79) (c := 13926109170941237) (v := 2418499771356794580671) (s := 188894677331391931808767) (u := 8590470143) (b := false) cut264 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut266 : ProfileSearch.search lowerScore upperScore (slots.drop 77) 14677367241351609 2418499771356794580671 188894677331391931808767 8590470143 false = false := single (x := (⟨vertex 87 133110050911 [7, 18], false, false⟩ : Slot)) (xs := slots.drop 78) (c := 14677367241351609) (v := 2418499771356794580671) (s := 188894677331391931808767) (u := 8590470143) (b := false) cut265 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut267 : ProfileSearch.search lowerScore upperScore (slots.drop 76) 15512624565656813 2418499771356794580671 188894677331391931808767 8590470143 false = false := single (x := (⟨vertex 86 119723583487 [5, 14], false, false⟩ : Slot)) (xs := slots.drop 77) (c := 15512624565656813) (v := 2418499771356794580671) (s := 188894677331391931808767) (u := 8590470143) (b := false) cut266 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut268 : ProfileSearch.search lowerScore upperScore (slots.drop 75) 16347893091657675 2418499771356794580671 188894677331391931808767 8590470143 false = false := single (x := (⟨vertex 85 119721977887 [5, 28], false, false⟩ : Slot)) (xs := slots.drop 76) (c := 16347893091657675) (v := 2418499771356794580671) (s := 188894677331391931808767) (u := 8590470143) (b := false) cut267 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut269 : ProfileSearch.search lowerScore upperScore (slots.drop 75) 16347893091657675 2418500633785603957417 19531707791165458727107583 151115727451837237308415 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut270 : ProfileSearch.search lowerScore upperScore (slots.drop 74) 17210321901034421 2418499771356794580671 188894677331391931808767 8590470143 false = false := both (x := (⟨vertex 84 115951599613 [77], false, false⟩ : Slot)) (xs := slots.drop 75) (c := 17210321901034421) (v := 2418499771356794580671) (s := 188894677331391931808767) (u := 8590470143) (b := false) cut268 cut269
set_option maxRecDepth 100000 in
theorem cut271 : ProfileSearch.search lowerScore upperScore (slots.drop 73) 18619649332421711 2418499771356794580671 188894677331391931808767 8590470143 false = false := single (x := (⟨vertex 83 70955831677 [5, 8, 9], false, false⟩ : Slot)) (xs := slots.drop 74) (c := 18619649332421711) (v := 2418499771356794580671) (s := 188894677331391931808767) (u := 8590470143) (b := false) cut270 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut272 : ProfileSearch.search lowerScore upperScore (slots.drop 72) 20074835304302090 2418499771356794580671 188894677331391931808767 8590470143 false = false := single (x := (⟨vertex 82 68719738873 [11, 14], false, false⟩ : Slot)) (xs := slots.drop 73) (c := 20074835304302090) (v := 2418499771356794580671) (s := 188894677331391931808767) (u := 8590470143) (b := false) cut271 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut273 : ProfileSearch.search lowerScore upperScore (slots.drop 71) 21530037929464313 2418499771356794580671 188894677331391931808767 8590470143 false = false := single (x := (⟨vertex 81 68718952447 [11], false, false⟩ : Slot)) (xs := slots.drop 72) (c := 21530037929464313) (v := 2418499771356794580671) (s := 188894677331391931808767) (u := 8590470143) (b := false) cut272 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut274 : ProfileSearch.search lowerScore upperScore (slots.drop 70) 23147723232589157 2418499771356794580671 188894677331391931808767 8590470143 false = false := single (x := (⟨vertex 80 61816720351 [5, 24], false, false⟩ : Slot)) (xs := slots.drop 71) (c := 23147723232589157) (v := 2418499771356794580671) (s := 188894677331391931808767) (u := 8590470143) (b := false) cut273 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut275 : ProfileSearch.search lowerScore upperScore (slots.drop 69) 24818260185025901 2418499771356794580671 188894677331391931808767 8590470143 false = false := single (x := (⟨vertex 79 59860992511 [5, 16], false, false⟩ : Slot)) (xs := slots.drop 70) (c := 24818260185025901) (v := 2418499771356794580671) (s := 188894677331391931808767) (u := 8590470143) (b := false) cut274 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut276 : ProfileSearch.search lowerScore upperScore (slots.drop 68) 26543117072588506 2418499771356794580671 188894677331391931808767 8590470143 false = false := single (x := (⟨vertex 78 57975824383 [23], false, false⟩ : Slot)) (xs := slots.drop 69) (c := 26543117072588506) (v := 2418499771356794580671) (s := 188894677331391931808767) (u := 8590470143) (b := false) cut275 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut277 : ProfileSearch.search lowerScore upperScore (slots.drop 67) 28267974691319685 2418498046499175849492 37778949879563284970495 8589945855 false = false := both (x := (⟨vertex 77 57975799807 [19], true, true⟩ : Slot)) (xs := slots.drop 68) (c := 28267974691319685) (v := 2418498046499175849492) (s := 37778949879563284970495) (u := 8589945855) (b := false) cut183 cut276
set_option maxRecDepth 100000 in
theorem cut278 : ProfileSearch.search lowerScore upperScore (slots.drop 66) 30802856673917753 2418498046499175849492 37778949879563284970495 8589945855 false = false := single (x := (⟨vertex 76 39449568337 [10, 12], false, false⟩ : Slot)) (xs := slots.drop 67) (c := 30802856673917753) (v := 2418498046499175849492) (s := 37778949879563284970495) (u := 8589945855) (b := false) cut277 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut279 : ProfileSearch.search lowerScore upperScore (slots.drop 65) 33713150903824340 2418495136204945942905 18016606123260927 8589945855 false = false := both (x := (⟨vertex 75 34360786951 [], true, true⟩ : Slot)) (xs := slots.drop 66) (c := 33713150903824340) (v := 2418495136204945942905) (s := 18016606123260927) (u := 8589945855) (b := false) cut182 cut278
set_option maxRecDepth 100000 in
theorem cut280 : ProfileSearch.search lowerScore upperScore (slots.drop 65) 33713150903824340 2418498046554685349047 18889483948084704115711 8589962239 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut281 : ProfileSearch.search lowerScore upperScore (slots.drop 64) 36623500643230482 2418495136204945942905 18016606123260927 8589945855 false = false := both (x := (⟨vertex 74 34360131583 [14], false, false⟩ : Slot)) (xs := slots.drop 65) (c := 36623500643230482) (v := 2418495136204945942905) (s := 18016606123260927) (u := 8589945855) (b := false) cut279 cut280
set_option maxRecDepth 100000 in
theorem cut282 : ProfileSearch.search lowerScore upperScore (slots.drop 63) 39628548011226668 2418495136204945942905 18016606123260927 8589945855 false = false := single (x := (⟨vertex 73 33277345663 [37], false, false⟩ : Slot)) (xs := slots.drop 64) (c := 39628548011226668) (v := 2418495136204945942905) (s := 18016606123260927) (u := 8589945855) (b := false) cut281 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut283 : ProfileSearch.search lowerScore upperScore (slots.drop 62) 43588759226832155 2418495136204945942905 18016606123260927 8589945855 false = false := single (x := (⟨vertex 72 25251178423 [55], false, false⟩ : Slot)) (xs := slots.drop 63) (c := 43588759226832155) (v := 2418495136204945942905) (s := 18016606123260927) (u := 8589945855) (b := false) cut282 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut284 : ProfileSearch.search lowerScore upperScore (slots.drop 61) 47548970720972588 2418495136204945942905 18016606123260927 8589945855 false = false := single (x := (⟨vertex 71 25251176647 [5, 25], false, false⟩ : Slot)) (xs := slots.drop 62) (c := 47548970720972588) (v := 2418495136204945942905) (s := 18016606123260927) (u := 8589945855) (b := false) cut283 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut285 : ProfileSearch.search lowerScore upperScore (slots.drop 61) 47548970720972588 2418500956882220972309 1180609637323534564351 8589945855 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut286 : ProfileSearch.search lowerScore upperScore (slots.drop 60) 53369647996001992 2418495136204945942905 18016606123260927 8589945855 false = false := both (x := (⟨vertex 70 17180131327 [], false, false⟩ : Slot)) (xs := slots.drop 61) (c := 53369647996001992) (v := 2418495136204945942905) (s := 18016606123260927) (u := 8589945855) (b := false) cut284 cut285
set_option maxRecDepth 100000 in
theorem cut287 : ProfileSearch.search lowerScore upperScore (slots.drop 59) 59380429102438415 2418495136204945942905 18016606123260927 8589945855 false = false := single (x := (⟨vertex 69 16636772863 [7, 8], false, false⟩ : Slot)) (xs := slots.drop 60) (c := 59380429102438415) (v := 2418495136204945942905) (s := 18016606123260927) (u := 8589945855) (b := false) cut286 (by decide +kernel)
end CodeWhale44.ProfileCertificate

namespace CodeWhale44.ProfileCertificate
open LowSearch ProfileSearch
set_option maxRecDepth 100000 in
theorem cut288 : ProfileSearch.search lowerScore upperScore (slots.drop 58) 65391218808428235 2418495136204945942905 18016606123260927 8589945855 false = false := single (x := (⟨vertex 68 16636749061 [7, 21], false, false⟩ : Slot)) (xs := slots.drop 59) (c := 65391218808428235) (v := 2418495136204945942905) (s := 18016606123260927) (u := 8589945855) (b := false) cut287 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut289 : ProfileSearch.search lowerScore upperScore (slots.drop 57) 71861960021084625 2418495136204945942905 18016606123260927 8589945855 false = false := single (x := (⟨vertex 67 15454180087 [5, 24], false, false⟩ : Slot)) (xs := slots.drop 58) (c := 71861960021084625) (v := 2418495136204945942905) (s := 18016606123260927) (u := 8589945855) (b := false) cut288 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut290 : ProfileSearch.search lowerScore upperScore (slots.drop 56) 83504735808761087 2418495136204945942905 18016606123260927 8589945855 false = false := single (x := (⟨vertex 66 8589017071 [8], false, false⟩ : Slot)) (xs := slots.drop 57) (c := 83504735808761087) (v := 2418495136204945942905) (s := 18016606123260927) (u := 8589945855) (b := false) cut289 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut291 : ProfileSearch.search lowerScore upperScore (slots.drop 55) 95147700356049247 2418495136204945942905 18016606123260927 8589945855 false = false := single (x := (⟨vertex 65 8588877823 [17], false, false⟩ : Slot)) (xs := slots.drop 56) (c := 95147700356049247) (v := 2418495136204945942905) (s := 18016606123260927) (u := 8589945855) (b := false) cut290 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut292 : ProfileSearch.search lowerScore upperScore (slots.drop 54) 108511817545769702 2418495136204945942905 18016606123260927 8589945855 false = false := single (x := (⟨vertex 64 7482723967 [5, 14], false, false⟩ : Slot)) (xs := slots.drop 55) (c := 108511817545769702) (v := 2418495136204945942905) (s := 18016606123260927) (u := 8589945855) (b := false) cut291 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut293 : ProfileSearch.search lowerScore upperScore (slots.drop 53) 121876125911267008 2418495136204945942905 18016606123260927 8589945855 false = false := single (x := (⟨vertex 63 7482616927 [5, 18], false, false⟩ : Slot)) (xs := slots.drop 54) (c := 121876125911267008) (v := 2418495136204945942905) (s := 18016606123260927) (u := 8589945855) (b := false) cut292 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut294 : ProfileSearch.search lowerScore upperScore (slots.drop 52) 135674987836841392 2418495136204945942905 18016606123260927 8589945855 false = false := single (x := (⟨vertex 62 7246974463 [25], false, false⟩ : Slot)) (xs := slots.drop 53) (c := 135674987836841392) (v := 2418495136204945942905) (s := 18016606123260927) (u := 8589945855) (b := false) cut293 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut295 : ProfileSearch.search lowerScore upperScore (slots.drop 52) 135674987836841392 2418514776434654467557 2323859615336954879 8589949951 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut296 : ProfileSearch.search lowerScore upperScore (slots.drop 51) 155315217545366044 2418495136204945942905 18016606123260927 8589945855 false = false := both (x := (⟨vertex 61 5091590143 [12], false, false⟩ : Slot)) (xs := slots.drop 52) (c := 155315217545366044) (v := 2418495136204945942905) (s := 18016606123260927) (u := 8589945855) (b := false) cut294 cut295
set_option maxRecDepth 100000 in
theorem cut297 : ProfileSearch.search lowerScore upperScore (slots.drop 51) 155315217545366044 2418518418914048093338 1170938110730107903 8589945855 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut298 : ProfileSearch.search lowerScore upperScore (slots.drop 50) 178597926647516477 2418495136204945942905 18016606123260927 8589945855 false = false := both (x := (⟨vertex 60 4295032831 [], false, false⟩ : Slot)) (xs := slots.drop 51) (c := 178597926647516477) (v := 2418495136204945942905) (s := 18016606123260927) (u := 8589945855) (b := false) cut296 cut297
set_option maxRecDepth 100000 in
theorem cut299 : ProfileSearch.search lowerScore upperScore (slots.drop 49) 202637749305134120 2418495136204945942905 18016606123260927 8589945855 false = false := single (x := (⟨vertex 59 4159764463 [7], false, false⟩ : Slot)) (xs := slots.drop 50) (c := 202637749305134120) (v := 2418495136204945942905) (s := 18016606123260927) (u := 8589945855) (b := false) cut298 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut300 : ProfileSearch.search lowerScore upperScore (slots.drop 48) 226677938827569296 2418495136204945942905 18016606123260927 8589945855 false = false := single (x := (⟨vertex 58 4159700983 [40], false, false⟩ : Slot)) (xs := slots.drop 49) (c := 226677938827569296) (v := 2418495136204945942905) (s := 18016606123260927) (u := 8589945855) (b := false) cut299 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut301 : ProfileSearch.search lowerScore upperScore (slots.drop 47) 250718317681596907 2418495136204945942905 18016606123260927 8589945855 false = false := single (x := (⟨vertex 57 4159668223 [10], false, false⟩ : Slot)) (xs := slots.drop 48) (c := 250718317681596907) (v := 2418495136204945942905) (s := 18016606123260927) (u := 8589945855) (b := false) cut300 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut302 : ProfileSearch.search lowerScore upperScore (slots.drop 46) 277446552291431341 2418495136204945942905 18016606123260927 8589945855 false = false := single (x := (⟨vertex 56 3741361951 [35], false, false⟩ : Slot)) (xs := slots.drop 47) (c := 277446552291431341) (v := 2418495136204945942905) (s := 18016606123260927) (u := 8589945855) (b := false) cut301 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut303 : ProfileSearch.search lowerScore upperScore (slots.drop 45) 309128242010629265 2418495136204945942905 18016606123260927 8589945855 false = false := single (x := (⟨vertex 55 3156397303 [5, 19], false, false⟩ : Slot)) (xs := slots.drop 46) (c := 309128242010629265) (v := 2418495136204945942905) (s := 18016606123260927) (u := 8589945855) (b := false) cut302 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut304 : ProfileSearch.search lowerScore upperScore (slots.drop 44) 355694370752245212 2418448570076204326958 2207613778943 8589945855 false = false := both (x := (⟨vertex 54 2147483647 [], true, true⟩ : Slot)) (xs := slots.drop 45) (c := 355694370752245212) (v := 2418448570076204326958) (s := 2207613778943) (u := 8589945855) (b := false) cut181 cut303
set_option maxRecDepth 100000 in
theorem cut305 : ProfileSearch.search lowerScore upperScore (slots.drop 43) 402260632721005342 2418448570076204326958 2207613778943 8589945855 false = false := single (x := (⟨vertex 53 2147477503 [18], false, false⟩ : Slot)) (xs := slots.drop 44) (c := 402260632721005342) (v := 2418448570076204326958) (s := 2207613778943) (u := 8589945855) (b := false) cut304 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut306 : ProfileSearch.search lowerScore upperScore (slots.drop 42) 448832801815936405 2418448570076204326958 2207613778943 8589945855 false = false := single (x := (⟨vertex 52 2147205121 [8, 11], false, false⟩ : Slot)) (xs := slots.drop 43) (c := 448832801815936405) (v := 2418448570076204326958) (s := 2207613778943) (u := 8589945855) (b := false) cut305 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut307 : ProfileSearch.search lowerScore upperScore (slots.drop 41) 496912630544143475 2418448570076204326958 2207613778943 8589945855 false = false := single (x := (⟨vertex 51 2079874297 [7, 14], false, false⟩ : Slot)) (xs := slots.drop 42) (c := 496912630544143475) (v := 2418448570076204326958) (s := 2207613778943) (u := 8589945855) (b := false) cut306 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut308 : ProfileSearch.search lowerScore upperScore (slots.drop 40) 544993391217030133 2418448570076204326958 2207613778943 8589945855 false = false := single (x := (⟨vertex 50 2079833983 [26], false, false⟩ : Slot)) (xs := slots.drop 41) (c := 544993391217030133) (v := 2418448570076204326958) (s := 2207613778943) (u := 8589945855) (b := false) cut307 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut309 : ProfileSearch.search lowerScore upperScore (slots.drop 39) 623563395547184140 2418448570076204326958 2207613778943 8589945855 false = false := single (x := (⟨vertex 49 1272750343 [8, 9], false, false⟩ : Slot)) (xs := slots.drop 40) (c := 623563395547184140) (v := 2418448570076204326958) (s := 2207613778943) (u := 8589945855) (b := false) cut308 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut310 : ProfileSearch.search lowerScore upperScore (slots.drop 38) 713749921236077580 2418448570076204326958 2207613778943 8589945855 false = false := single (x := (⟨vertex 48 1108813087 [5, 12], false, false⟩ : Slot)) (xs := slots.drop 39) (c := 713749921236077580) (v := 2418448570076204326958) (s := 2207613778943) (u := 8589945855) (b := false) cut309 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut311 : ProfileSearch.search lowerScore upperScore (slots.drop 38) 713749921236077580 2418541700912645453765 142945102134271 8589945855 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut312 : ProfileSearch.search lowerScore upperScore (slots.drop 37) 806880757677204387 2418448570076204326958 2207613778943 8589945855 false = false := both (x := (⟨vertex 47 1073758207 [], false, false⟩ : Slot)) (xs := slots.drop 38) (c := 806880757677204387) (v := 2418448570076204326958) (s := 2207613778943) (u := 8589945855) (b := false) cut310 cut311
set_option maxRecDepth 100000 in
theorem cut313 : ProfileSearch.search lowerScore upperScore (slots.drop 36) 900013750710683746 2418448570076204326958 2207613778943 8589945855 false = false := single (x := (⟨vertex 46 1073733343 [31], false, false⟩ : Slot)) (xs := slots.drop 37) (c := 900013750710683746) (v := 2418448570076204326958) (s := 2207613778943) (u := 8589945855) (b := false) cut312 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut314 : ProfileSearch.search lowerScore upperScore (slots.drop 35) 996175242304120900 2418448570076204326958 2207613778943 8589945855 false = false := single (x := (⟨vertex 45 1039917313 [7, 11], false, false⟩ : Slot)) (xs := slots.drop 36) (c := 996175242304120900) (v := 2418448570076204326958) (s := 2207613778943) (u := 8589945855) (b := false) cut313 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut315 : ProfileSearch.search lowerScore upperScore (slots.drop 34) 1153296068896175348 2418448570076204326958 2207613778943 8589945855 false = false := single (x := (⟨vertex 44 636452863 [9], false, false⟩ : Slot)) (xs := slots.drop 35) (c := 1153296068896175348) (v := 2418448570076204326958) (s := 2207613778943) (u := 8589945855) (b := false) cut314 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut316 : ProfileSearch.search lowerScore upperScore (slots.drop 33) 1315526193861513360 2418448570076204326958 2207613778943 8589945855 false = false := single (x := (⟨vertex 43 616408327 [7, 9], false, false⟩ : Slot)) (xs := slots.drop 34) (c := 1315526193861513360) (v := 2418448570076204326958) (s := 2207613778943) (u := 8589945855) (b := false) cut315 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut317 : ProfileSearch.search lowerScore upperScore (slots.drop 32) 1495898084499370169 2418448570076204326958 2207613778943 8589945855 false = false := single (x := (⟨vertex 42 554410111 [5, 9], false, false⟩ : Slot)) (xs := slots.drop 33) (c := 1495898084499370169) (v := 2418448570076204326958) (s := 2207613778943) (u := 8589945855) (b := false) cut316 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut318 : ProfileSearch.search lowerScore upperScore (slots.drop 31) 1682164023467854451 2418262304137235842676 8590523391 11263 false = false := both (x := (⟨vertex 41 536866807 [33], true, true⟩ : Slot)) (xs := slots.drop 32) (c := 1682164023467854451) (v := 2418262304137235842676) (s := 8590523391) (u := 11263) (b := false) cut180 cut317
set_option maxRecDepth 100000 in
theorem cut319 : ProfileSearch.search lowerScore upperScore (slots.drop 30) 1874485539439280808 2418262304137235842676 8590523391 11263 false = false := single (x := (⟨vertex 40 519962623 [7], false, false⟩ : Slot)) (xs := slots.drop 31) (c := 1874485539439280808) (v := 2418262304137235842676) (s := 8590523391) (u := 11263) (b := false) cut318 (by decide +kernel)
end CodeWhale44.ProfileCertificate

namespace CodeWhale44.ProfileCertificate
open LowSearch ProfileSearch
set_option maxRecDepth 100000 in
theorem cut320 : ProfileSearch.search lowerScore upperScore (slots.drop 29) 2095267190092604676 2418262304137235842676 8590523391 11263 false = false := single (x := (⟨vertex 39 452936191 [5, 7], false, false⟩ : Slot)) (xs := slots.drop 30) (c := 2095267190092604676) (v := 2418262304137235842676) (s := 8590523391) (u := 11263) (b := false) cut319 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut321 : ProfileSearch.search lowerScore upperScore (slots.drop 28) 2456011013337207601 2418262304137235842676 8590523391 11263 false = false := single (x := (⟨vertex 38 277205023 [24], false, false⟩ : Slot)) (xs := slots.drop 29) (c := 2456011013337207601) (v := 2418262304137235842676) (s := 8590523391) (u := 11263) (b := false) cut320 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut322 : ProfileSearch.search lowerScore upperScore (slots.drop 27) 2840657075695177163 2418262304137235842676 8590523391 11263 false = false := single (x := (⟨vertex 37 259979263 [10], false, false⟩ : Slot)) (xs := slots.drop 28) (c := 2840657075695177163) (v := 2418262304137235842676) (s := 8590523391) (u := 11263) (b := false) cut321 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut323 : ProfileSearch.search lowerScore upperScore (slots.drop 26) 3268365931291764754 2418262304137235842676 8590523391 11263 false = false := single (x := (⟨vertex 36 233803903 [5, 8], false, false⟩ : Slot)) (xs := slots.drop 27) (c := 3268365931291764754) (v := 2418262304137235842676) (s := 8590523391) (u := 11263) (b := false) cut322 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut324 : ProfileSearch.search lowerScore upperScore (slots.drop 25) 4123669435034442457 2418262304137235842676 8590523391 11263 false = false := single (x := (⟨vertex 35 116917561 [5, 14], false, false⟩ : Slot)) (xs := slots.drop 26) (c := 4123669435034442457) (v := 2418262304137235842676) (s := 8590523391) (u := 11263) (b := false) cut323 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut325 : ProfileSearch.search lowerScore upperScore (slots.drop 24) 4978982726948973040 2418262304137235842676 8590523391 11263 false = false := single (x := (⟨vertex 34 116916223 [5], false, false⟩ : Slot)) (xs := slots.drop 25) (c := 4978982726948973040) (v := 2418262304137235842676) (s := 8590523391) (u := 11263) (b := false) cut324 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut326 : ProfileSearch.search lowerScore upperScore (slots.drop 23) 6469110226206647427 2416772176637978168289 588799 9215 false = false := both (x := (⟨vertex 33 67108351 [11], true, true⟩ : Slot)) (xs := slots.drop 24) (c := 6469110226206647427) (v := 2416772176637978168289) (s := 588799) (u := 9215) (b := false) cut179 cut325
set_option maxRecDepth 100000 in
theorem cut327 : ProfileSearch.search lowerScore upperScore (slots.drop 23) 6469110226206647427 2418538430855141932679 4295556095 533503 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut328 : ProfileSearch.search lowerScore upperScore (slots.drop 22) 8235364443370411817 2416772176637978168289 588799 9215 false = false := both (x := (⟨vertex 32 56616991 [19], false, false⟩ : Slot)) (xs := slots.drop 23) (c := 8235364443370411817) (v := 2416772176637978168289) (s := 588799) (u := 9215) (b := false) cut326 cut327
set_option maxRecDepth 100000 in
theorem cut329 : ProfileSearch.search lowerScore upperScore (slots.drop 21) 11215620174644329055 2416772176637978168289 588799 9215 false = false := single (x := (⟨vertex 31 33554167 [22], false, false⟩ : Slot)) (xs := slots.drop 22) (c := 11215620174644329055) (v := 2416772176637978168289) (s := 588799) (u := 9215) (b := false) cut328 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut330 : ProfileSearch.search lowerScore upperScore (slots.drop 20) 14748128889740736795 2416772176637978168289 588799 9215 false = false := single (x := (⟨vertex 30 28308493 [25], false, false⟩ : Slot)) (xs := slots.drop 21) (c := 14748128889740736795) (v := 2416772176637978168289) (s := 588799) (u := 9215) (b := false) cut329 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut331 : ProfileSearch.search lowerScore upperScore (slots.drop 19) 20520030217817716629 2416772176637978168289 588799 9215 false = false := single (x := (⟨vertex 29 17325313 [24], false, false⟩ : Slot)) (xs := slots.drop 20) (c := 20520030217817716629) (v := 2416772176637978168289) (s := 588799) (u := 9215) (b := false) cut330 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut332 : ProfileSearch.search lowerScore upperScore (slots.drop 18) 26480506241698604002 2416772176637978168289 588799 9215 false = false := single (x := (⟨vertex 28 16777183 [16], false, false⟩ : Slot)) (xs := slots.drop 19) (c := 26480506241698604002) (v := 2416772176637978168289) (s := 588799) (u := 9215) (b := false) cut331 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut333 : ProfileSearch.search lowerScore upperScore (slots.drop 17) 32634797966265618442 2416772176637978168289 588799 9215 false = false := single (x := (⟨vertex 27 16248823 [20], false, false⟩ : Slot)) (xs := slots.drop 18) (c := 32634797966265618442) (v := 2416772176637978168289) (s := 588799) (u := 9215) (b := false) cut332 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut334 : ProfileSearch.search lowerScore upperScore (slots.drop 16) 38789135141536250438 2416772176637978168289 588799 9215 false = false := single (x := (⟨vertex 26 16248703 [10], false, false⟩ : Slot)) (xs := slots.drop 17) (c := 38789135141536250438) (v := 2416772176637978168289) (s := 588799) (u := 9215) (b := false) cut333 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut335 : ProfileSearch.search lowerScore upperScore (slots.drop 16) 38789135141536250438 2423837193693812471143 34143231 533503 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut336 : ProfileSearch.search lowerScore upperScore (slots.drop 15) 45854152197370553292 2416772176637978168289 588799 9215 false = false := both (x := (⟨vertex 25 14154247 [19], false, false⟩ : Slot)) (xs := slots.drop 16) (c := 45854152197370553292) (v := 2416772176637978168289) (s := 588799) (u := 9215) (b := false) cut334 cut335
set_option maxRecDepth 100000 in
theorem cut337 : ProfileSearch.search lowerScore upperScore (slots.drop 14) 57397953854079260873 2416772176637978168289 588799 9215 false = false := single (x := (⟨vertex 24 8662657 [5, 9], false, false⟩ : Slot)) (xs := slots.drop 15) (c := 57397953854079260873) (v := 2416772176637978168289) (s := 588799) (u := 9215) (b := false) cut336 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut338 : ProfileSearch.search lowerScore upperScore (slots.drop 13) 71527980478581951601 2416772176637978168289 588799 9215 false = false := single (x := (⟨vertex 23 7077127 [5, 7], false, false⟩ : Slot)) (xs := slots.drop 14) (c := 71527980478581951601) (v := 2416772176637978168289) (s := 588799) (u := 9215) (b := false) cut337 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut339 : ProfileSearch.search lowerScore upperScore (slots.drop 13) 71527980478581951601 2440614219290677325628 4783103 11263 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut340 : ProfileSearch.search lowerScore upperScore (slots.drop 12) 95370023131281108940 2416772176637978168289 588799 9215 false = false := both (x := (⟨vertex 22 4194271 [11], false, false⟩ : Slot)) (xs := slots.drop 13) (c := 95370023131281108940) (v := 2416772176637978168289) (s := 588799) (u := 9215) (b := false) cut338 cut339
set_option maxRecDepth 100000 in
theorem cut341 : ProfileSearch.search lowerScore upperScore (slots.drop 11) 143059617285682319706 2416772176637978168289 588799 9215 false = false := single (x := (⟨vertex 21 2096893 [17], false, false⟩ : Slot)) (xs := slots.drop 12) (c := 143059617285682319706) (v := 2416772176637978168289) (s := 588799) (u := 9215) (b := false) cut340 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut342 : ProfileSearch.search lowerScore upperScore (slots.drop 10) 192293937447112803192 2416772176637978168289 588799 9215 false = false := single (x := (⟨vertex 20 2031103 [7], false, false⟩ : Slot)) (xs := slots.drop 11) (c := 192293937447112803192) (v := 2416772176637978168289) (s := 588799) (u := 9215) (b := false) cut341 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut343 : ProfileSearch.search lowerScore upperScore (slots.drop 9) 248814055924586660293 2360252058160504311188 64511 9055 false = false := both (x := (⟨vertex 19 1769281 [5, 7], true, true⟩ : Slot)) (xs := slots.drop 10) (c := 248814055924586660293) (v := 2360252058160504311188) (s := 64511) (u := 9055) (b := false) cut178 cut342
set_option maxRecDepth 100000 in
theorem cut344 : ProfileSearch.search lowerScore upperScore (slots.drop 8) 344181714939436433969 2360252058160504311188 64511 9055 false = false := single (x := (⟨vertex 18 1048573 [16], false, false⟩ : Slot)) (xs := slots.drop 9) (c := 344181714939436433969) (v := 2360252058160504311188) (s := 64511) (u := 9055) (b := false) cut343 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut345 : ProfileSearch.search lowerScore upperScore (slots.drop 7) 439560835019371367268 2360252058160504311188 64511 9055 false = false := single (x := (⟨vertex 17 1048447 [8], false, false⟩ : Slot)) (xs := slots.drop 8) (c := 439560835019371367268) (v := 2360252058160504311188) (s := 64511) (u := 9055) (b := false) cut344 (by decide +kernel)
set_option maxRecDepth 100000 in
theorem cut346 : ProfileSearch.search lowerScore upperScore (slots.drop 7) 439560835019371367268 2550987103340925962567 130047 9055 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut347 : ProfileSearch.search lowerScore upperScore (slots.drop 6) 630295880199793018647 2360252058160504311188 64511 9055 false = false := both (x := (⟨vertex 16 524287 [], false, false⟩ : Slot)) (xs := slots.drop 7) (c := 630295880199793018647) (v := 2360252058160504311188) (s := 64511) (u := 9055) (b := false) cut345 cut346
set_option maxRecDepth 100000 in
theorem cut348 : ProfileSearch.search lowerScore upperScore (slots.drop 5) 821054939109109641834 2169492999251187688001 31743 863 false = false := both (x := (⟨vertex 15 524221 [13], true, true⟩ : Slot)) (xs := slots.drop 6) (c := 821054939109109641834) (v := 2169492999251187688001) (s := 31743) (u := 863) (b := false) cut177 cut347
set_option maxRecDepth 100000 in
theorem cut349 : ProfileSearch.search lowerScore upperScore (slots.drop 4) 1202519572569742540191 1788028365790554789644 15359 863 false = false := both (x := (⟨vertex 14 262147 [], true, true⟩ : Slot)) (xs := slots.drop 5) (c := 1202519572569742540191) (v := 1788028365790554789644) (s := 15359) (u := 863) (b := false) cut3 cut348
set_option maxRecDepth 100000 in
theorem cut350 : ProfileSearch.search lowerScore upperScore (slots.drop 3) 1584036598721289862740 1406511339639007467095 7167 607 false = false := both (x := (⟨vertex 13 262111 [8], true, true⟩ : Slot)) (xs := slots.drop 4) (c := 1584036598721289862740) (v := 1406511339639007467095) (s := 7167) (u := 607) (b := false) cut2 cut349
set_option maxRecDepth 100000 in
theorem cut351 : ProfileSearch.search lowerScore upperScore (slots.drop 2) 2227605574837448598100 762942363522848731735 3071 95 false = false := both (x := (⟨vertex 12 155383 [9], true, true⟩ : Slot)) (xs := slots.drop 3) (c := 2227605574837448598100) (v := 762942363522848731735) (s := 3071) (u := 95) (b := false) cut1 cut350
end CodeWhale44.ProfileCertificate

namespace CodeWhale44.ProfileCertificate
open LowSearch ProfileSearch
set_option maxRecDepth 100000 in
theorem cut352 : ProfileSearch.search lowerScore upperScore (slots.drop 1) 2990547938360297329835 0 1023 95 false = false := both (x := (⟨vertex 11 131071 [], true, true⟩ : Slot)) (xs := slots.drop 2) (c := 2990547938360297329835) (v := 0) (s := 1023) (u := 95) (b := false) cut0 cut351
set_option maxRecDepth 100000 in
theorem cut353 : ProfileSearch.search lowerScore upperScore (slots.drop 1) 2990547938360297329835 787752031419624696964 2047 223 true = false := by decide +kernel
set_option maxRecDepth 100000 in
theorem cut354 : ProfileSearch.search lowerScore upperScore (slots.drop 0) 3778299969779922026799 0 1023 95 false = false := both (x := (⟨vertex 10 126943 [7], false, false⟩ : Slot)) (xs := slots.drop 1) (c := 3778299969779922026799) (v := 0) (s := 1023) (u := 95) (b := false) cut352 cut353
end CodeWhale44.ProfileCertificate

namespace CodeWhale44.ProfileResult
open ProfileSearch ProfileCertificate ActualLow ActualSelector ActualEnclosure EdgeFacts
open PrimePartition SmoothMass ExtraMass MassBalance


set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
theorem listed : required.all (fun q => (entries.map Entry.p).contains q) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
theorem light_of_card {n : Nat} (D : Data n) (h : (extra n).card ≤ 120) :
    reciprocal (extra n) ≤ (120:ℚ)/M := by
  unfold reciprocal
  calc
    _ ≤ ∑ _q ∈ extra n, (1:ℚ)/M := by
      apply Finset.sum_le_sum
      intro q hq
      exact one_div_le_one_div_of_le (by norm_num [M]) (by exact_mod_cast (extra_large D hq).le)
    _ = ((extra n).card:ℚ)/M := by rw [Finset.sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num [M])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
theorem low_profile {n : Nat} (D : Data n) (kern : K ⊆ n.primeFactors) (budget : fullBudget n)
    (a : 80 ≤ n.factorization 2) (z : 256 ≤ n.factorization Z)
    (p : 32 ≤ n.factorization P) (r : 32 ≤ n.factorization R) (hcard : (extra n).card ≤ 120) :
    (∀ q ∈ required, q ∣ n) ∧ (∀ q ∈ low n, q ∈ permitted) := by
  let choose : Nat → Bool := fun q => decide (q ∣ n)
  have residual := Profile.profile_residual D kern budget a z p r (light_of_card D hcard)
  have window := Profile.wide_score (F := low n) (fun _ => large) (card n)
    (by linarith [residual.2]) (by linarith [residual.1])
  have run := ProfileSearch.realize (fun q => required.contains q) (fun q => permitted.contains q)
    entries choose 1023 95 (select_ready D)
  rw [prepared] at run
  have score : ∑ q ∈ low n, LowSearch.weight q =
      ((entries.filter (Selector.picked choose)).map (fun e => LowSearch.weight e.p)).sum := by
    unfold low
    rw [List.sum_toFinset _ (low_nodup n),List.map_map]
    rfl
  change 2418500472420000000000 ≤ ∑ q ∈ low n, LowSearch.weight q ∧ ∑ q ∈ low n, LowSearch.weight q ≤ 2418500475430000000000 at window
  rw [score] at window
  have good : mismatch (fun q => required.contains q) (fun q => permitted.contains q) choose entries = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    have yes := ProfileSearch.complete run 2418500472420000000000 2418500475430000000000 0 false (by simpa using bad)
      (by simpa using window.1) (by simpa using window.2)
    rw [capacity] at yes
    have no : ProfileSearch.search 2418500472420000000000 2418500475430000000000 slots 3778299969779922026799 0 1023 95 false = false := cut354
    simp [no] at yes
  have faithful := ProfileSearch.agreement good
  constructor
  · intro q hq
    have here : q ∈ entries.map Entry.p := by simpa using (List.all_eq_true.mp listed q hq)
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp here
    exact of_decide_eq_true ((faithful e he).1 (by simpa using hq))
  · intro q hq
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    obtain ⟨hm,hd⟩ := List.mem_filter.mp he
    simpa using (faithful e hm).2 hd
end CodeWhale44.ProfileResult

namespace CodeWhale44.ProfileResult
open ProfileSearch ProfileCertificate ActualLow ActualSelector ActualEnclosure EdgeFacts
open PrimePartition SmoothMass ExtraMass MassBalance

abbrev leftPrime : Nat := 4398113619967
abbrev rightPrime : Nat := 4398180729727
def pair : Finset Nat := {leftPrime,rightPrime}

theorem paired {F : Finset Nat}
    (must : required.toFinset ⊆ F) (only : F ⊆ permitted.toFinset)
    (lo : 2418500472420000000000 ≤ ∑ q ∈ F, LowSearch.weight q)
    (hi : (∑ q ∈ F, LowSearch.weight q) ≤ 2418500475430000000000) :
    (leftPrime ∈ F ∧ rightPrime ∉ F) ∨ (rightPrime ∈ F ∧ leftPrime ∉ F) := by
  have both : ¬(leftPrime ∈ F ∧ rightPrime ∈ F) := by
    rintro ⟨a,b⟩
    have sub : required.toFinset ∪ pair ⊆ F := Finset.union_subset must (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact a
      · obtain rfl := Finset.mem_singleton.mp h
        exact b)
    have bound := Finset.sum_le_sum_of_subset_of_nonneg (f := LowSearch.weight) sub (fun i _ _ => Nat.zero_le _)
    have large : 2418500475430000000000 < ∑ q ∈ required.toFinset ∪ pair, LowSearch.weight q := by decide +kernel
    omega
  have one : leftPrime ∈ F ∨ rightPrime ∈ F := by
    by_contra! absent
    have sub : F ⊆ permitted.toFinset \ pair := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨only hx,?_⟩
      intro hm
      rcases Finset.mem_insert.mp hm with rfl | h
      · exact absent.1 hx
      · exact absent.2 (Finset.mem_singleton.mp h ▸ hx)
    have bound := Finset.sum_le_sum_of_subset_of_nonneg (f := LowSearch.weight) sub (fun i _ _ => Nat.zero_le _)
    have small : (∑ q ∈ permitted.toFinset \ pair, LowSearch.weight q) < 2418500472420000000000 := by decide +kernel
    omega
  rcases one with h | h
  · exact Or.inl ⟨h,fun h' => both ⟨h,h'⟩⟩
  · exact Or.inr ⟨h,fun h' => both ⟨h',h⟩⟩

theorem exact_profile {n : Nat} (D : Data n) (kern : K ⊆ n.primeFactors) (budget : fullBudget n)
    (a : 80 ≤ n.factorization 2) (z : 256 ≤ n.factorization Z)
    (p : 32 ≤ n.factorization P) (r : 32 ≤ n.factorization R) (hcard : (extra n).card ≤ 120) :
    required.toFinset ⊆ low n ∧ low n ⊆ permitted.toFinset ∧
    ((leftPrime ∈ low n ∧ rightPrime ∉ low n) ∨ (rightPrime ∈ low n ∧ leftPrime ∉ low n)) := by
  obtain ⟨req,allow⟩ := low_profile D kern budget a z p r hcard
  have must : required.toFinset ⊆ low n := by
    intro q hq
    have mem := List.mem_toFinset.mp hq
    have here : q ∈ entries.map Entry.p := by simpa using (List.all_eq_true.mp listed q mem)
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp here
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    exact ⟨e,List.mem_filter.mpr ⟨he,decide_eq_true (req _ mem)⟩,rfl⟩
  have only : low n ⊆ permitted.toFinset := fun q hq => List.mem_toFinset.mpr (allow q hq)
  have residual := Profile.profile_residual D kern budget a z p r (light_of_card D hcard)
  have window := Profile.wide_score (F := low n) (fun _ => large) (card n)
    (by linarith [residual.2]) (by linarith [residual.1])
  exact ⟨must,only,paired must only window.1 window.2⟩
end CodeWhale44.ProfileResult

open CodeWhale44
open CodeWhale44.ActualLow
open CodeWhale44.MassBalance
open CodeWhale44.SmoothMass
open CodeWhale44.ExtraMass
open CodeWhale44.EdgeFacts

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro n hn S hS sub far hthin seeddiv lowBound fa zmin pmin rmin extra_card
  have unpack {q : Nat} : q ∉ core ↔ q ≠ Z ∧ q ≠ P ∧ q ≠ R := by
    simp only [core,Finset.mem_insert,Finset.mem_singleton,not_or]
  have cp {q : Nat} (h : q ∈ core) : q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n := (hS q).mp (sub h)
  have D : Data n := {
    nonzero := hn.2.ne'
    balance := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
    simple := by
      intro q pr reg sm sq
      exact (Nat.not_lt_of_ge sm) (far q (Finset.mem_sdiff.mpr ⟨(hS q).mpr ⟨pr,reg.1,sq⟩,unpack.mpr reg.2⟩))
    seedsDivide := by
      intro q h
      apply seeddiv
      simpa only [seeds,List.mem_cons,List.not_mem_nil,or_false,Finset.mem_insert,Finset.mem_singleton] using h
    low := by
      intro q pr qn sq lt
      simpa only [seeds,List.mem_cons,List.not_mem_nil,or_false,Finset.mem_insert,Finset.mem_singleton] using lowBound q pr qn sq lt }
  have es : extra n = S \ core := by
    ext q
    rw [extra,Finset.mem_filter,Finset.mem_sdiff]
    constructor
    · rintro ⟨qm,ord,sq⟩
      exact ⟨(hS q).mpr ⟨Nat.prime_of_mem_primeFactors qm,ord.1,sq⟩,unpack.mpr ord.2⟩
    · rintro ⟨qs,no⟩
      obtain ⟨pr,nt,sq⟩ := (hS q).mp qs
      have dv : q ∣ n := (dvd_pow_self q (by decide : 2 ≠ 0)).trans sq
      exact ⟨Nat.mem_primeFactors.mpr ⟨pr,dv,D.nonzero⟩,⟨nt,unpack.mp no⟩,sq⟩
  have fullS : full n = S := by
    rw [full,es]
    ext q
    simp only [Finset.mem_union,Finset.mem_sdiff]
    by_cases mem : q ∈ core
    · exact ⟨fun _ => sub mem,fun _ => Or.inl mem⟩
    · simp [mem]
  have prS : ∀ q ∈ S, q.Prime := fun q h => ((hS q).mp h).1
  have budget : fullBudget n := by
    intro U hU
    have sU : ∀ u ∈ U, u ≠ 0 ∧ ∀ p, p.Prime → p ∣ u → p ∈ S := by
      simpa only [smoothOn,fullS] using hU
    exact (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.smooth_recip S prS U sU).trans ((ManyBound.thin_euler S prS).trans hthin)
  have kern : K ⊆ n.primeFactors := by
    intro q h
    rcases Finset.mem_insert.mp (show q ∈ insert 2 core from h) with rfl | c
    · change 2 ∈ n.factorization.support
      exact Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0<80) fa))
    · obtain ⟨pr,_,sq⟩ := cp c
      exact Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self q (by decide : 2≠0)).trans sq,hn.2.ne'⟩
  have hc : (extra n).card ≤ 120 := by rw [es]; simpa [core,Z,P,R] using extra_card
  have result := ProfileResult.exact_profile D kern budget fa zmin pmin rmin hc
  let W := n.primeFactors.filter (fun q => q ≠ 2 ∧ ¬ q^2 ∣ n ∧ q ≤ 10^16 ∧ q ∉ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ))
  have Wlow : W = ActualEnclosure.low n := by
    ext q
    rw [ActualEnclosure.actual D]
    constructor
    · intro h
      obtain ⟨qm,nt,nosq,small,ns⟩ := Finset.mem_filter.mp h
      have outside : q ∉ core := fun hc => nosq (cp hc).2.2
      refine ⟨Nat.prime_of_mem_primeFactors qm,Nat.dvd_of_mem_primeFactors qm,⟨nt,unpack.mp outside⟩,?_,small⟩
      simpa only [seeds,List.mem_cons,List.not_mem_nil,or_false,Finset.mem_insert,Finset.mem_singleton] using ns
    · rintro ⟨pr,dv,ord,ns,small⟩
      refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,dv,D.nonzero⟩,ord.1,
        D.simple q pr ord small,small,?_⟩
      simpa only [seeds,List.mem_cons,List.not_mem_nil,or_false,Finset.mem_insert,Finset.mem_singleton] using ns
  change ({131071,155383,262111,262147,524221,1769281,67108351,536866807,2147483647,34360786951,57975799807,274842779647,325865498407,10427695949023} : Finset ℕ) ⊆ W ∧ W ⊆ ({131071,155383,262111,262147,524221,1769281,67108351,536866807,2147483647,34360786951,57975799807,274842779647,325865498407,4398113619967,4398180729727,10427695949023,474937752018943,1334745081474943,4503668346847231,4503805788946447,9007474134745087} : Finset ℕ) ∧ ((4398113619967 ∈ W ∧ 4398180729727 ∉ W) ∨ (4398180729727 ∈ W ∧ 4398113619967 ∉ W))
  rw [Wlow]
  simpa only [ProfileCertificate.required,ProfileCertificate.permitted,List.toFinset_cons,
    List.toFinset_nil,Finset.insert_empty] using result
