import OMAStatements.S_mo_460794
import Mathlib

-- Problem: Do uniquely Hamiltonian graphs have cycles of a sufficiently long length?
-- Credit: @t1c1
-- Author: Thomas Ciszek
-- Disproof. The counterexample has 170 vertices: two copies of an 85-vertex path gadget (seven fans
-- and six cross chords) joined in a ring. The gadget is the counterexample of pull request 73185 of
-- lefttosolve2/open-math-agents (the disproof of mo-152204), and the certificate that no path of the
-- gadget from end to end is heavier than the plain path is adapted from that pull request.
-- A cycle inside one copy has at most 85 edges, so weight at most 170. A cycle through both copies
-- uses both joining edges and splits into two end-to-end paths of weight at most 84 each.

namespace OMA.Fan85

/-- The 75 chords of the path gadget on the vertices 0, ..., 84: seven fans and six cross chords. -/
def chords : List (ℕ × ℕ) :=
  [(1, 15), (2, 15), (3, 15), (4, 15), (5, 15), (6, 15), (7, 15), (8, 15), (9, 15), (10, 15),
   (11, 15), (12, 15), (13, 15), (16, 24), (17, 24), (18, 24), (19, 24), (20, 24), (21, 24),
   (22, 24), (25, 36), (26, 36), (27, 36), (28, 36), (29, 36), (30, 36), (31, 36), (32, 36),
   (33, 36), (34, 36), (37, 47), (38, 47), (39, 47), (40, 47), (41, 47), (42, 47), (43, 47),
   (44, 47), (45, 47), (48, 60), (49, 60), (50, 60), (51, 60), (52, 60), (53, 60), (54, 60),
   (55, 60), (56, 60), (57, 60), (58, 60), (61, 68), (62, 68), (63, 68), (64, 68), (65, 68),
   (66, 68), (69, 83), (70, 83), (71, 83), (72, 83), (73, 83), (74, 83), (75, 83), (76, 83),
   (77, 83), (78, 83), (79, 83), (80, 83), (81, 83), (0, 59), (14, 46), (14, 82), (23, 67),
   (35, 84), (46, 82)]

def isChord (a b : ℕ) : Bool := chords.contains (a, b) || chords.contains (b, a)

/-- Adjacency in the gadget: consecutive on the path, or joined by a chord. -/
def adj (a b : ℕ) : Bool := a + 1 == b || b + 1 == a || isChord a b

/-- Path edges weigh 1 and chords weigh 2. -/
def stepWeight (a b : ℕ) : ℕ := if a + 1 = b ∨ b + 1 = a then 1 else 2

def pathWeight : List ℕ → ℕ
  | a :: b :: t => stepWeight a b + pathWeight (b :: t)
  | _ => 0

-- The core in namespace Cert is adapted from the certificate in pull request 73185 of lefttosolve2/open-math-agents (the disproof of mo-152204).
namespace Cert

/-- Read one fixed-width field of a digit table. -/
private def digit (table width index : ℕ) : ℕ :=
  (table >>> (width * index)) % 2 ^ width

private def pairData : ℕ :=
  7762929525439005756163281705869798408999629635622978403128156026738917835752113046571600245310734500205217864782663949865965637082108176948923877874429729039035984629062248458565351130373445118805480361113170797061398332625680603691214522069115936190986550995393110011595764641404647032328046160162700299927830955905

private def endpoints (i : Fin 75) : ℕ × ℕ :=
  (digit pairData 7 (2 * i.val), digit pairData 7 (2 * i.val + 1))

private def adjacencyData : ℕ :=
  36545597836222795875902728053815962352303129665326076479020607291771604314637512495917700241059139529900407911081869725697419861081741467423786780917472077826992088109894031263899767066007587229428015438176302086050084405360331651063600793601024127574677404709824506355487153739828363273955862964826323688369533739179836495693819141456245149439359883106612126041782410127114302778921344273208829056486342664936573153695859561858992265970202266459322988331367623022992561578562421636885238542362563826030750810354384372679744219623271085270138763438919944403707048940965185171147897010522463014691884137794991641599748757401644884378209619880752294316863502388440584811451770208459727335059005374817622688600581671160267379932293394109115599276152249472049651840518968693608168350632909518424523711319473096673495460864857863554570484095141370435504978466100190557369758076966343618366917145451107026683067582423867998038119772656886782186434205305727589902975779877209781979696730680866934279446864101591027015056701296087731699247770153407553937306261480987998851342782530723233965011101019108344954469790569524215715398195713

private def offsetData : ℕ :=
  14265435616133465522753993147190171004420111606009491116174209384198340692588408691173873928729723747905558148823487488817852428061066074131262363498968053541549055014228613442142830808740568164790796663853237801621385507623077778266091406399268931818869453074062450783262737184581299592043204199890827203517381629982769669107798293939516481226132444195499653363314040868824945366293221350552930533824246819224425320253102617400913953792

private def neighbors (i : ℕ) : List ℕ :=
  let start := digit offsetData 9 i
  let stop := digit offsetData 9 (i+1)
  (List.range (stop - start)).map fun j => digit adjacencyData 8 (start+j)

private def block (i : ℕ) : ℕ :=
  if i < 1 then 0 else
  if i < 16 then 1 else
  if i < 25 then 2 else
  if i < 37 then 3 else
  if i < 48 then 4 else
  if i < 61 then 5 else
  if i < 69 then 6 else
  if i < 84 then 7 else
  if i < 85 then 8 else
  if i < 98 then 1 else
  if i < 105 then 2 else
  if i < 115 then 3 else
  if i < 124 then 4 else
  if i < 135 then 5 else
  if i < 141 then 6 else
  if i < 154 then 7 else
  i - 76

private def port (i : ℕ) : Bool := (1438665674247607560106786108165093693306345472003 : ℕ).testBit i

private structure Row where
  finish : ℕ
  usedPorts : List ℕ
  length : ℕ

private def summaries (i : ℕ) : List Row :=
  if i < 59 then
    if i < 25 then
      if i < 15 then
        if i < 1 then
          if i = 0 then [⟨0, [0], 0⟩] else []
        else
          if i < 14 then
            if i = 1 then [⟨1, [1], 0⟩, ⟨14, [14, 1], 13⟩, ⟨15, [15, 14, 1], 14⟩, ⟨15, [15, 1], 14⟩, ⟨14, [14, 15, 1], 16⟩] else []
          else
            if i = 14 then [⟨14, [14], 0⟩, ⟨1, [1, 14], 13⟩, ⟨15, [15, 1, 14], 15⟩, ⟨15, [15, 14], 14⟩, ⟨1, [1, 15, 14], 16⟩] else []
      else
        if i < 23 then
          if i < 16 then
            if i = 15 then [⟨15, [15], 0⟩, ⟨14, [14, 15], 14⟩, ⟨1, [1, 14, 15], 14⟩, ⟨1, [1, 15], 14⟩, ⟨14, [14, 1, 15], 15⟩] else []
          else
            if i = 16 then [⟨16, [16], 0⟩, ⟨23, [23, 16], 7⟩, ⟨24, [24, 23, 16], 8⟩, ⟨24, [24, 16], 8⟩, ⟨23, [23, 24, 16], 10⟩] else []
        else
          if i < 24 then
            if i = 23 then [⟨23, [23], 0⟩, ⟨16, [16, 23], 7⟩, ⟨24, [24, 16, 23], 9⟩, ⟨24, [24, 23], 8⟩, ⟨16, [16, 24, 23], 10⟩] else []
          else
            if i = 24 then [⟨24, [24], 0⟩, ⟨23, [23, 24], 8⟩, ⟨16, [16, 23, 24], 8⟩, ⟨16, [16, 24], 8⟩, ⟨23, [23, 16, 24], 9⟩] else []
    else
      if i < 37 then
        if i < 35 then
          if i = 25 then [⟨25, [25], 0⟩, ⟨35, [35, 25], 10⟩, ⟨36, [36, 35, 25], 11⟩, ⟨36, [36, 25], 11⟩, ⟨35, [35, 36, 25], 13⟩] else []
        else
          if i < 36 then
            if i = 35 then [⟨35, [35], 0⟩, ⟨25, [25, 35], 10⟩, ⟨36, [36, 25, 35], 12⟩, ⟨36, [36, 35], 11⟩, ⟨25, [25, 36, 35], 13⟩] else []
          else
            if i = 36 then [⟨36, [36], 0⟩, ⟨35, [35, 36], 11⟩, ⟨25, [25, 35, 36], 11⟩, ⟨25, [25, 36], 11⟩, ⟨35, [35, 25, 36], 12⟩] else []
      else
        if i < 47 then
          if i < 46 then
            if i = 37 then [⟨37, [37], 0⟩, ⟨46, [46, 37], 9⟩, ⟨47, [47, 46, 37], 10⟩, ⟨47, [47, 37], 10⟩, ⟨46, [46, 47, 37], 12⟩] else []
          else
            if i = 46 then [⟨46, [46], 0⟩, ⟨37, [37, 46], 9⟩, ⟨47, [47, 37, 46], 11⟩, ⟨47, [47, 46], 10⟩, ⟨37, [37, 47, 46], 12⟩] else []
        else
          if i < 48 then
            if i = 47 then [⟨47, [47], 0⟩, ⟨46, [46, 47], 10⟩, ⟨37, [37, 46, 47], 10⟩, ⟨37, [37, 47], 10⟩, ⟨46, [46, 37, 47], 11⟩] else []
          else
            if i = 48 then [⟨48, [48], 0⟩, ⟨59, [59, 48], 11⟩, ⟨60, [60, 59, 48], 12⟩, ⟨60, [60, 48], 12⟩, ⟨59, [59, 60, 48], 14⟩] else []
  else
    if i < 83 then
      if i < 67 then
        if i < 60 then
          if i = 59 then [⟨59, [59], 0⟩, ⟨48, [48, 59], 11⟩, ⟨60, [60, 48, 59], 13⟩, ⟨60, [60, 59], 12⟩, ⟨48, [48, 60, 59], 14⟩] else []
        else
          if i < 61 then
            if i = 60 then [⟨60, [60], 0⟩, ⟨59, [59, 60], 12⟩, ⟨48, [48, 59, 60], 12⟩, ⟨48, [48, 60], 12⟩, ⟨59, [59, 48, 60], 13⟩] else []
          else
            if i = 61 then [⟨61, [61], 0⟩, ⟨67, [67, 61], 6⟩, ⟨68, [68, 67, 61], 7⟩, ⟨68, [68, 61], 7⟩, ⟨67, [67, 68, 61], 9⟩] else []
      else
        if i < 69 then
          if i < 68 then
            if i = 67 then [⟨67, [67], 0⟩, ⟨61, [61, 67], 6⟩, ⟨68, [68, 61, 67], 8⟩, ⟨68, [68, 67], 7⟩, ⟨61, [61, 68, 67], 9⟩] else []
          else
            if i = 68 then [⟨68, [68], 0⟩, ⟨67, [67, 68], 7⟩, ⟨61, [61, 67, 68], 7⟩, ⟨61, [61, 68], 7⟩, ⟨67, [67, 61, 68], 8⟩] else []
        else
          if i < 82 then
            if i = 69 then [⟨69, [69], 0⟩, ⟨82, [82, 69], 13⟩, ⟨83, [83, 82, 69], 14⟩, ⟨83, [83, 69], 14⟩, ⟨82, [82, 83, 69], 16⟩] else []
          else
            if i = 82 then [⟨82, [82], 0⟩, ⟨69, [69, 82], 13⟩, ⟨83, [83, 69, 82], 15⟩, ⟨83, [83, 82], 14⟩, ⟨69, [69, 83, 82], 16⟩] else []
    else
      if i < 156 then
        if i < 154 then
          if i < 84 then
            if i = 83 then [⟨83, [83], 0⟩, ⟨82, [82, 83], 14⟩, ⟨69, [69, 82, 83], 14⟩, ⟨69, [69, 83], 14⟩, ⟨82, [82, 69, 83], 15⟩] else []
          else
            if i = 84 then [⟨84, [84], 0⟩] else []
        else
          if i < 155 then
            if i = 154 then [⟨154, [154], 0⟩] else []
          else
            if i = 155 then [⟨155, [155], 0⟩] else []
      else
        if i < 158 then
          if i < 157 then
            if i = 156 then [⟨156, [156], 0⟩] else []
          else
            if i = 157 then [⟨157, [157], 0⟩] else []
        else
          if i < 159 then
            if i = 158 then [⟨158, [158], 0⟩] else []
          else
            if i = 159 then [⟨159, [159], 0⟩] else []

private inductive Route : ℕ → ℕ → List ℕ → Prop
  | nil (v : ℕ) : Route v v []
  | cons {u v t : ℕ} {xs : List ℕ} :
      v ∈ neighbors u → Route v t xs → Route u t (v :: xs)

private theorem Route.finish_mem {s t : ℕ} {xs : List ℕ} (h : Route s t xs) :
    t ∈ s :: xs := by
  induction h with
  | nil v => simp
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

private def covered (origin cur : ℕ) (rev : List ℕ) : Bool :=
  !port cur || (summaries origin).any fun row =>
    (row.finish == cur) && (row.usedPorts == (cur :: rev).filter port) &&
      decide (rev.length ≤ row.length)

private def checkLocal (origin : ℕ) (fuel : ℕ) (cur : ℕ) (rev : List ℕ) : Bool :=
  covered origin cur rev && match fuel with
  | 0 => true
  | k + 1 => (neighbors cur).all fun v =>
    if block v = block cur ∧ v ∉ cur :: rev then checkLocal origin k v (cur :: rev)
    else true

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem localChunk0 : ∀ r : Fin 16,
    port (r.val + 0) = true →
    checkLocal (r.val + 0) 160 (r.val + 0) [] = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem localChunk1 : ∀ r : Fin 16,
    port (r.val + 16) = true →
    checkLocal (r.val + 16) 160 (r.val + 16) [] = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem localChunk2 : ∀ r : Fin 16,
    port (r.val + 32) = true →
    checkLocal (r.val + 32) 160 (r.val + 32) [] = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem localChunk3 : ∀ r : Fin 16,
    port (r.val + 48) = true →
    checkLocal (r.val + 48) 160 (r.val + 48) [] = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem localChunk4 : ∀ r : Fin 16,
    port (r.val + 64) = true →
    checkLocal (r.val + 64) 160 (r.val + 64) [] = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem localChunk5 : ∀ r : Fin 16,
    port (r.val + 80) = true →
    checkLocal (r.val + 80) 160 (r.val + 80) [] = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem localChunk6 : ∀ r : Fin 16,
    port (r.val + 96) = true →
    checkLocal (r.val + 96) 160 (r.val + 96) [] = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem localChunk7 : ∀ r : Fin 16,
    port (r.val + 112) = true →
    checkLocal (r.val + 112) 160 (r.val + 112) [] = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem localChunk8 : ∀ r : Fin 16,
    port (r.val + 128) = true →
    checkLocal (r.val + 128) 160 (r.val + 128) [] = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem localChunk9 : ∀ r : Fin 16,
    port (r.val + 144) = true →
    checkLocal (r.val + 144) 160 (r.val + 144) [] = true := by
  decide +kernel

private theorem localCertificate (s : Fin 160) (h : port s.val = true) :
    checkLocal s.val 160 s.val [] = true := by
  let k := s.val / 16
  let r : Fin 16 := ⟨s.val % 16, Nat.mod_lt _ (by decide)⟩
  have hk : k < 10 := by dsimp [k]; omega
  have hs : s.val = r.val + 16 * k := by dsimp [r, k]; omega
  rw [hs] at h ⊢
  interval_cases k
  · exact localChunk0 r h
  · exact localChunk1 r h
  · exact localChunk2 r h
  · exact localChunk3 r h
  · exact localChunk4 r h
  · exact localChunk5 r h
  · exact localChunk6 r h
  · exact localChunk7 r h
  · exact localChunk8 r h
  · exact localChunk9 r h

set_option maxRecDepth 2000 in
private theorem localSound {origin s t : ℕ} {xs : List ℕ}
    (route : Route s t xs) (same : ∀ v ∈ xs, block v = block s)
    (nodup : (s :: xs).Nodup) (endsPort : port t = true)
    {fuel : ℕ} {rev : List ℕ} (room : xs.length ≤ fuel)
    (fresh : ∀ v ∈ rev, v ∉ s :: xs)
    (cert : checkLocal origin fuel s rev = true) :
    ∃ row ∈ summaries origin, row.finish = t ∧
      row.usedPorts = (xs.reverse ++ s :: rev).filter port ∧
      rev.length + xs.length ≤ row.length := by
  induction route generalizing fuel rev with
  | nil v =>
    have hc : covered origin v rev = true := by
      cases fuel <;> simp only [checkLocal, Bool.and_eq_true] at cert <;> exact cert.1
    simp only [covered, endsPort, Bool.not_true, Bool.false_or, List.any_eq_true,
      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    simpa [and_assoc] using hc
  | @cons s v t xs hv route ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      have same_v := same v (by simp)
      have rest_same : ∀ u ∈ xs, block u = block v := by
        intro u hu
        rw [same u (by simp [hu]), same_v]
      have hnodup := List.nodup_cons.mp nodup
      have fresh_v : v ∉ s :: rev := by
        intro hvseen
        rcases List.mem_cons.mp hvseen with rfl | h
        · exact hnodup.1 (by simp)
        · exact fresh v h (by simp)
      have fresh' : ∀ u ∈ s :: rev, u ∉ v :: xs := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | h
        · exact hnodup.1
        · exact fun hm => fresh u h (List.mem_cons_of_mem _ hm)
      have hexpand : checkLocal origin fuel v (s :: rev) = true := by
        simp only [checkLocal, Bool.and_eq_true] at cert
        have hall := cert.2
        have h := List.all_eq_true.mp hall v hv
        simpa [same_v, fresh_v] using h
      obtain ⟨row, hmem, ht, hp, hw⟩ :=
        ih rest_same hnodup.2 endsPort (by simpa using room) fresh' hexpand
      refine ⟨row, hmem, ht, ?_, ?_⟩
      · simpa [List.reverse_cons, List.append_assoc] using hp
      · simp only [List.length_cons] at hw ⊢
        omega

private theorem Route.cut {s t : ℕ} {xs : List ℕ} (route : Route s t xs) :
    ∃ (p : ℕ) (before after : List ℕ), xs = before ++ after ∧ Route s p before ∧
      (∀ v ∈ before, block v = block s) ∧
      ((p = t ∧ after = []) ∨
        ∃ q tail, after = q :: tail ∧ q ∈ neighbors p ∧ block q ≠ block p ∧ Route q t tail) := by
  induction route with
  | nil v =>
    exact ⟨v, [], [], rfl, .nil v, by simp, Or.inl ⟨rfl, rfl⟩⟩
  | @cons s v t xs hEdge hTail ih =>
    by_cases hBlock : block v = block s
    · obtain ⟨p, before, after, hList, hRoute, hLocal, hFinal⟩ := ih
      refine ⟨p, v :: before, after, by simp [hList], .cons hEdge hRoute, ?_, hFinal⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | h
      · exact hBlock
      · exact (hLocal u h).trans hBlock
    · exact ⟨s, [], v :: xs, rfl, .nil s, by simp,
        Or.inr ⟨v, xs, rfl, hEdge, hBlock, hTail⟩⟩

private def branch (fuel : ℕ) (s : ℕ) (seen : List ℕ) (budget : ℤ) : Bool :=
  match fuel with
  | 0 => true
  | k + 1 =>
    (summaries s).all fun row =>
      if row.usedPorts.any (seen.contains ·) then true
      else if row.finish = 84 then decide ((row.length : ℤ) ≤ budget)
      else (neighbors row.finish).all fun v =>
        if block v ≠ block row.finish ∧ v ∉ row.usedPorts ++ seen then
          branch k v (row.usedPorts ++ seen) (budget - (row.length : ℤ) - 1)
        else true

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem branchFirstPath : branch 159 1 [0] 83 = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem branchFirstChord : branch 159 154 [0] 83 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
private theorem branchCertificate : branch 160 0 [] 84 = true := by
  change (branch 159 1 [0] 83 && (branch 159 154 [0] 83 && true)) && true = true
  rw [branchFirstPath, branchFirstChord]
  rfl

set_option maxRecDepth 2000 in
private theorem firstPort : port 0 = true := by decide

set_option maxRecDepth 2000 in
private theorem lastPort : port 84 = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem crossPorts :
    ∀ s : Fin 160,
      (neighbors s.val).all (fun v => if block v ≠ block s.val then
        port s.val && port v else true) = true := by
  decide +kernel


private theorem portsOfCross {p q : ℕ} (hp : p < 160) (h : q ∈ neighbors p)
    (cross : block q ≠ block p) : port p = true ∧ port q = true := by
  have hq := List.all_eq_true.mp (crossPorts ⟨p, hp⟩) q h
  simpa [cross, Bool.and_eq_true] using hq

set_option maxRecDepth 2000 in
private theorem branchSound {fuel s : ℕ} {xs seen : List ℕ} {budget : ℤ}
    (route : Route s 84 xs) (nd : (s :: xs).Nodup) (startPort : port s = true)
    (bounded : ∀ v ∈ s :: xs, v < 160) (room : xs.length < fuel) (size : xs.length ≤ 160)
    (fresh : ∀ v ∈ seen, v ∉ s :: xs)
    (test : branch fuel s seen budget = true) : (xs.length : ℤ) ≤ budget := by
  induction fuel generalizing s xs seen budget with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨p, before, after, hTrails, localRoute, same, continuation⟩ := route.cut
    have support : s :: xs = (s :: before) ++ after := by rw [hTrails]; rfl
    have nd' := support ▸ nd
    have prefixBound (v : ℕ) (hv : v ∈ s :: before) : v < 160 := by
      apply bounded
      rw [support]
      exact List.mem_append_left _ hv
    have portP : port p = true := by
      rcases continuation with ⟨rfl, _⟩ | ⟨q, tail, _, hq, hc, _⟩
      · exact lastPort
      · exact (portsOfCross (prefixBound p localRoute.finish_mem) hq hc).1
    have sizeBefore : before.length ≤ 160 := by
      rw [hTrails, List.length_append] at size
      omega
    obtain ⟨row, hRow, hp, hUsed, hLength⟩ :=
      localSound localRoute same nd'.of_append_left portP sizeBefore
        (by simp) (localCertificate ⟨s, bounded s (by simp)⟩ startPort)
    simp only [List.length_nil, zero_add] at hLength
    have usedMem (v : ℕ) (hv : v ∈ row.usedPorts) : v ∈ s :: before := by
      rw [hUsed] at hv
      have h := List.mem_of_mem_filter hv
      simpa [List.mem_append, or_comm] using h
    have separated : row.usedPorts.any (seen.contains ·) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨v, hv, hSeen⟩ := List.any_eq_true.mp h
      have old : v ∈ seen := by simpa using hSeen
      apply fresh v old
      rw [support]
      exact List.mem_append_left _ (usedMem v hv)
    have rowTest := List.all_eq_true.mp test row hRow
    rcases continuation with ⟨rfl, rfl⟩ | ⟨q, tail, rfl, hq, hcross, rest⟩
    · have hRowLen : (row.length : ℤ) ≤ budget := by
        simpa only [separated, Bool.false_eq_true, if_false, hp, if_true,
          decide_eq_true_eq] using rowTest
      rw [hTrails, List.append_nil]
      exact le_trans (by exact_mod_cast hLength) hRowLen
    · have pNotLast : p ≠ 84 := by
        intro h
        apply (List.disjoint_left.mp nd'.disjoint) localRoute.finish_mem
        rw [h]
        exact rest.finish_mem
      have fresh' (v : ℕ) (hv : v ∈ row.usedPorts ++ seen) : v ∉ q :: tail := by
        rcases List.mem_append.mp hv with hNew | hOld
        · exact (List.disjoint_left.mp nd'.disjoint) (usedMem v hNew)
        · intro h
          apply fresh v hOld
          rw [support]
          exact List.mem_append_right _ h
      have hvNot : q ∉ row.usedPorts ++ seen := by
        intro h
        exact fresh' q h (by simp)
      have checkTail : branch fuel q (row.usedPorts ++ seen)
          (budget - (row.length : ℤ) - 1) = true := by
        have edges := rowTest
        simp only [separated, Bool.false_eq_true, if_false, hp, pNotLast] at edges
        have eq := List.all_eq_true.mp edges q hq
        simpa [hcross, hvNot] using eq
      have hsize : xs.length = before.length + 1 + tail.length := by
        simp [hTrails]
        omega
      have hTailLen := ih rest nd'.of_append_right
        (portsOfCross (prefixBound p localRoute.finish_mem) hq hcross).2
        (fun v hv => bounded v (by rw [support]; exact List.mem_append_right _ hv))
        (by omega) (by omega) fresh' checkTail
      omega

end Cert

namespace Half

open Cert

/-- The chord table of the certificate lists the same pairs in the same order as `chords`. -/
theorem endpoints_eq : ∀ i : Fin 75, chords[i.val]? = some (endpoints i) := by
  decide +kernel

theorem chords_length : chords.length = 75 := by
  decide

/-- Every chord, with its position in the table, is subdivided by the code `85 + position`. -/
theorem chord_table : ∀ p ∈ chords, p.1 < p.2 ∧ p.2 < 85 ∧
    85 + chords.idxOf p ∈ neighbors p.1 ∧ 85 + chords.idxOf p ∈ neighbors p.2 ∧
    p.1 ∈ neighbors (85 + chords.idxOf p) ∧ p.2 ∈ neighbors (85 + chords.idxOf p) := by
  decide +kernel

/-- Consecutive path vertices are joined in the subdivided graph. -/
theorem path_table : ∀ v : Fin 85, v.val + 1 < 85 →
    v.val + 1 ∈ neighbors v.val ∧ v.val ∈ neighbors (v.val + 1) := by
  decide +kernel

/-- The ordered form of a pair. -/
def key (a b : ℕ) : ℕ × ℕ := if a < b then (a, b) else (b, a)

/-- The code of the midpoint of the chord joining `a` and `b`. -/
def mid (a b : ℕ) : ℕ := 85 + chords.idxOf (key a b)

/-- Subdivide a path: the codes visited after its first vertex. -/
def expand : List ℕ → List ℕ
  | a :: b :: t =>
    if a + 1 = b ∨ b + 1 = a then b :: expand (b :: t) else mid a b :: b :: expand (b :: t)
  | _ => []

theorem expand_cons_cons (a b : ℕ) (t : List ℕ) : expand (a :: b :: t) =
    if a + 1 = b ∨ b + 1 = a then b :: expand (b :: t) else mid a b :: b :: expand (b :: t) := by
  rw [expand]

theorem expand_singleton (a : ℕ) : expand [a] = [] := by
  rw [expand]
  intro a b t h
  simp at h

theorem key_cases (a b : ℕ) : key a b = (a, b) ∧ a < b ∨ key a b = (b, a) ∧ ¬ a < b := by
  unfold key
  by_cases h : a < b
  · exact Or.inl ⟨if_pos h, h⟩
  · exact Or.inr ⟨if_neg h, h⟩

theorem key_mem {a b : ℕ} (h : isChord a b = true) : key a b ∈ chords := by
  unfold isChord at h
  rw [Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem] at h
  rcases h with h | h
  · have hlt : a < b := (chord_table _ h).1
    rw [key, if_pos hlt]
    exact h
  · have hlt : b < a := (chord_table _ h).1
    have hn : ¬ a < b := by omega
    rw [key, if_neg hn]
    exact h

theorem mid_facts {a b : ℕ} (h : isChord a b = true) :
    mid a b ∈ neighbors a ∧ b ∈ neighbors (mid a b) ∧ 85 ≤ mid a b ∧ mid a b < 160 := by
  have hk := key_mem h
  have ht := chord_table _ hk
  have hl : chords.idxOf (key a b) < 75 := by
    have hlen := List.idxOf_lt_length_of_mem hk
    rwa [chords_length] at hlen
  unfold mid
  rcases key_cases a b with ⟨he, _⟩ | ⟨he, _⟩
  · rw [he] at ht hl ⊢
    exact ⟨ht.2.2.1, ht.2.2.2.2.2, by omega, by omega⟩
  · rw [he] at ht hl ⊢
    exact ⟨ht.2.2.2.1, ht.2.2.2.2.1, by omega, by omega⟩

theorem mid_inj {a b c d : ℕ} (hab : isChord a b = true) (h : mid a b = mid c d) :
    a = c ∨ a = d := by
  have hk := key_mem hab
  have he : key a b = key c d := by
    apply (List.idxOf_inj hk).mp
    unfold mid at h
    omega
  rcases key_cases a b with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases key_cases c d with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rw [h1, h2] at he <;> simp only [Prod.mk.injEq] at he <;> omega

theorem chord_of_adj {a b : ℕ} (h : adj a b = true) (hn : ¬ (a + 1 = b ∨ b + 1 = a)) :
    isChord a b = true := by
  unfold adj at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h
  · exact absurd (Or.inl h) hn
  · exact absurd (Or.inr h) hn
  · exact h

theorem step_mem {a b : ℕ} (ha : a < 85) (hb : b < 85) (h : a + 1 = b ∨ b + 1 = a) :
    b ∈ neighbors a := by
  rcases h with h | h
  · subst h
    exact (path_table ⟨a, ha⟩ hb).1
  · subst h
    exact (path_table ⟨b, hb⟩ ha).2

theorem expand_route : ∀ (t : List ℕ) (a z : ℕ), (∀ v ∈ a :: t, v < 85) →
    (a :: t).IsChain (fun a b => adj a b = true) → (a :: t).getLast? = some z →
    Route a z (expand (a :: t))
  | [], a, z, _, _, hz => by
    have hz' : a = z := by simpa using hz
    subst hz'
    rw [expand_singleton]
    exact Route.nil a
  | b :: t, a, z, hlt, hch, hz => by
    rw [List.isChain_cons_cons] at hch
    rw [List.getLast?_cons_cons] at hz
    have ha : a < 85 := hlt a (by simp)
    have hb : b < 85 := hlt b (by simp)
    have ih := expand_route t b z (fun v hv => hlt v (List.mem_cons_of_mem _ hv)) hch.2 hz
    rw [expand_cons_cons]
    by_cases hs : a + 1 = b ∨ b + 1 = a
    · rw [if_pos hs]
      exact Route.cons (step_mem ha hb hs) ih
    · rw [if_neg hs]
      have hm := mid_facts (chord_of_adj hch.1 hs)
      exact Route.cons hm.1 (Route.cons hm.2.1 ih)

theorem mem_expand : ∀ (t : List ℕ) (a x : ℕ),
    (a :: t).IsChain (fun a b => adj a b = true) → x ∈ expand (a :: t) →
    x ∈ t ∨ ∃ c d, c ∈ a :: t ∧ d ∈ a :: t ∧ isChord c d = true ∧ x = mid c d
  | [], a, x, _, hx => by
    rw [expand_singleton] at hx
    simp at hx
  | b :: t, a, x, hch, hx => by
    rw [List.isChain_cons_cons] at hch
    have ih := mem_expand t b x hch.2
    have lift : (x ∈ t ∨ ∃ c d, c ∈ b :: t ∧ d ∈ b :: t ∧ isChord c d = true ∧ x = mid c d) →
        (x ∈ b :: t ∨
          ∃ c d, c ∈ a :: b :: t ∧ d ∈ a :: b :: t ∧ isChord c d = true ∧ x = mid c d) := by
      rintro (h | ⟨c, d, hc, hd, hcd, he⟩)
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr ⟨c, d, List.mem_cons_of_mem _ hc, List.mem_cons_of_mem _ hd, hcd, he⟩
    rw [expand_cons_cons] at hx
    by_cases hs : a + 1 = b ∨ b + 1 = a
    · rw [if_pos hs] at hx
      rcases List.mem_cons.mp hx with h | h
      · exact Or.inl (h ▸ List.mem_cons_self)
      · exact lift (ih h)
    · rw [if_neg hs] at hx
      rcases List.mem_cons.mp hx with h | h
      · exact Or.inr ⟨a, b, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
          chord_of_adj hch.1 hs, h⟩
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl (h ▸ List.mem_cons_self)
        · exact lift (ih h)

theorem expand_lt (t : List ℕ) (a : ℕ) (hlt : ∀ v ∈ a :: t, v < 85)
    (hch : (a :: t).IsChain (fun a b => adj a b = true)) : ∀ x ∈ expand (a :: t), x < 160 := by
  intro x hx
  rcases mem_expand t a x hch hx with h | ⟨c, d, _, _, hcd, he⟩
  · have hx85 := hlt x (List.mem_cons_of_mem _ h)
    omega
  · rw [he]
    exact (mid_facts hcd).2.2.2

theorem expand_nodup : ∀ (t : List ℕ) (a : ℕ), (a :: t).Nodup → (∀ v ∈ a :: t, v < 85) →
    (a :: t).IsChain (fun a b => adj a b = true) → (a :: expand (a :: t)).Nodup
  | [], a, _, _, _ => by
    rw [expand_singleton]
    simp
  | b :: t, a, hnd, hlt, hch => by
    have hch' := List.isChain_cons_cons.mp hch
    have hnd' := List.nodup_cons.mp hnd
    have ha : a < 85 := hlt a (by simp)
    have hb : b < 85 := hlt b (by simp)
    have hlt' : ∀ v ∈ b :: t, v < 85 := fun v hv => hlt v (List.mem_cons_of_mem _ hv)
    have ih := expand_nodup t b hnd'.2 hlt' hch'.2
    have hax : a ∉ expand (b :: t) := by
      intro h
      rcases mem_expand t b a hch'.2 h with h | ⟨c, d, _, _, hcd, he⟩
      · exact hnd'.1 (List.mem_cons_of_mem _ h)
      · have hge := (mid_facts hcd).2.2.1
        omega
    have hab : a ≠ b := by
      intro h
      apply hnd'.1
      rw [h]
      exact List.mem_cons_self
    rw [expand_cons_cons]
    by_cases hs : a + 1 = b ∨ b + 1 = a
    · rw [if_pos hs]
      refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro h
      rcases List.mem_cons.mp h with h | h
      · exact hab h
      · exact hax h
    · rw [if_neg hs]
      have hc := chord_of_adj hch'.1 hs
      have hm := mid_facts hc
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ih⟩⟩
      · intro h
        rcases List.mem_cons.mp h with h | h
        · omega
        · rcases List.mem_cons.mp h with h | h
          · exact hab h
          · exact hax h
      · intro h
        rcases List.mem_cons.mp h with h | h
        · omega
        · rcases mem_expand t b _ hch'.2 h with h | ⟨c, d, hcm, hdm, _, he⟩
          · have hx85 := hlt' _ (List.mem_cons_of_mem _ h)
            omega
          · rcases mid_inj hc he with h | h
            · exact hnd'.1 (h ▸ hcm)
            · exact hnd'.1 (h ▸ hdm)

theorem expand_length : ∀ l : List ℕ, (expand l).length = pathWeight l
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    have ih := expand_length (b :: t)
    rw [expand_cons_cons]
    show _ = stepWeight a b + pathWeight (b :: t)
    unfold stepWeight
    by_cases hs : a + 1 = b ∨ b + 1 = a
    · rw [if_pos hs, if_pos hs, List.length_cons, ih]
      omega
    · rw [if_neg hs, if_neg hs, List.length_cons, List.length_cons, ih]
      omega

end Half

/-- No path of the gadget from 0 to 84 is heavier than the plain path. -/
theorem half_bound (l : List ℕ) (hnd : l.Nodup) (hlt : ∀ v ∈ l, v < 85)
    (hchain : l.IsChain (fun a b => adj a b = true))
    (hhead : l.head? = some 0) (hlast : l.getLast? = some 84) : pathWeight l ≤ 84 := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hhead
  have route : Cert.Route 0 84 (Half.expand (0 :: t)) :=
    Half.expand_route t 0 84 hlt hchain hlast
  have hn : (0 :: Half.expand (0 :: t)).Nodup := Half.expand_nodup t 0 hnd hlt hchain
  have bb : ∀ v ∈ 0 :: Half.expand (0 :: t), v < 160 := by
    intro v hv
    rcases List.mem_cons.mp hv with h | h
    · omega
    · exact Half.expand_lt t 0 hlt hchain v h
  have count : (0 :: Half.expand (0 :: t)).length ≤ 160 := by
    rw [← List.toFinset_card_of_nodup hn, ← Finset.card_range 160]
    apply Finset.card_le_card
    intro v hv
    exact Finset.mem_range.mpr (bb v (List.mem_toFinset.mp hv))
  have room : (Half.expand (0 :: t)).length < 160 := by
    simp only [List.length_cons] at count
    omega
  have hbound : ((Half.expand (0 :: t)).length : ℤ) ≤ 84 :=
    Cert.branchSound route hn Cert.firstPort bb room room.le (by simp) Cert.branchCertificate
  rw [← Half.expand_length]
  exact_mod_cast hbound

end OMA.Fan85


namespace OMA.Dis

open OMA.Fan85

-- Part 1: sums of a weight along consecutive entries of a list.

def psum (f : ℕ → ℕ → ℕ) : List ℕ → ℕ
  | a :: b :: t => f a b + psum f (b :: t)
  | _ => 0

theorem psum_cons_cons (f : ℕ → ℕ → ℕ) (a b : ℕ) (t : List ℕ) :
    psum f (a :: b :: t) = f a b + psum f (b :: t) := by
  rw [psum]

theorem psum_single (f : ℕ → ℕ → ℕ) (a : ℕ) : psum f [a] = 0 := by
  rw [psum]
  intro a b t h
  simp at h

theorem psum_nil (f : ℕ → ℕ → ℕ) : psum f [] = 0 := by
  rw [psum]
  intro a b t h
  simp at h

theorem pathWeight_eq : ∀ l : List ℕ, pathWeight l = psum stepWeight l
  | [] => by rw [psum_nil]; rfl
  | [a] => by rw [psum_single]; rfl
  | a :: b :: t => by
    rw [psum_cons_cons, ← pathWeight_eq (b :: t)]
    rfl

theorem psum_append (f : ℕ → ℕ → ℕ) : ∀ (l1 : List ℕ) (a : ℕ) (l2 : List ℕ),
    psum f (l1 ++ a :: l2) = psum f (l1 ++ [a]) + psum f (a :: l2)
  | [], a, l2 => by
    rw [List.nil_append, List.nil_append, psum_single]
    omega
  | [x], a, l2 => by
    show psum f (x :: a :: l2) = psum f (x :: [a]) + psum f (a :: l2)
    rw [psum_cons_cons, psum_cons_cons, psum_single]
    omega
  | x :: y :: l1, a, l2 => by
    have ih := psum_append f (y :: l1) a l2
    show psum f (x :: y :: (l1 ++ a :: l2)) = psum f (x :: y :: (l1 ++ [a])) + psum f (a :: l2)
    rw [psum_cons_cons, psum_cons_cons]
    have ih' : psum f (y :: (l1 ++ a :: l2)) = psum f (y :: (l1 ++ [a])) + psum f (a :: l2) := ih
    omega

theorem psum_congr (f g : ℕ → ℕ → ℕ) : ∀ l : List ℕ,
    (∀ a ∈ l, ∀ b ∈ l, f a b = g a b) → psum f l = psum g l
  | [], _ => by rw [psum_nil, psum_nil]
  | [a], _ => by rw [psum_single, psum_single]
  | a :: b :: t, h => by
    rw [psum_cons_cons, psum_cons_cons, h a (by simp) b (by simp),
      psum_congr f g (b :: t) (fun x hx y hy =>
        h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))]

theorem psum_map (f : ℕ → ℕ → ℕ) (φ : ℕ → ℕ) : ∀ l : List ℕ,
    psum f (l.map φ) = psum (fun a b => f (φ a) (φ b)) l
  | [] => by rw [List.map_nil, psum_nil, psum_nil]
  | [a] => by rw [List.map_cons, List.map_nil, psum_single, psum_single]
  | a :: b :: t => by
    have ih := psum_map f φ (b :: t)
    rw [List.map_cons] at ih
    rw [List.map_cons, List.map_cons, psum_cons_cons, psum_cons_cons, ih]

theorem psum_reverse (f : ℕ → ℕ → ℕ) (hf : ∀ a b, f a b = f b a) : ∀ l : List ℕ,
    psum f l.reverse = psum f l
  | [] => by rw [List.reverse_nil]
  | [a] => by rw [List.reverse_singleton]
  | a :: b :: t => by
    have ih := psum_reverse f hf (b :: t)
    have e : (a :: b :: t).reverse = t.reverse ++ b :: [a] := by simp
    have e2 : (b :: t).reverse = t.reverse ++ [b] := by simp
    rw [e, psum_append, ← e2, ih, psum_cons_cons f a b t, psum_cons_cons f b a [], psum_single,
      hf b a]
    omega

theorem psum_le (f : ℕ → ℕ → ℕ) (hf : ∀ a b, f a b ≤ 2) : ∀ l : List ℕ,
    psum f l ≤ 2 * (l.length - 1)
  | [] => by rw [psum_nil]; omega
  | [a] => by rw [psum_single]; omega
  | a :: b :: t => by
    have ih := psum_le f hf (b :: t)
    have := hf a b
    rw [psum_cons_cons]
    simp only [List.length_cons] at ih ⊢
    omega

theorem chain_imp_mem {R S : ℕ → ℕ → Prop} : ∀ (l : List ℕ),
    (∀ a ∈ l, ∀ b ∈ l, R a b → S a b) → l.IsChain R → l.IsChain S
  | [], _, _ => List.isChain_nil
  | [a], _, _ => List.isChain_singleton a
  | a :: b :: t, h, hc => by
    rw [List.isChain_cons_cons] at hc ⊢
    exact ⟨h a (by simp) b (by simp) hc.1,
      chain_imp_mem (b :: t) (fun x hx y hy =>
        h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) hc.2⟩

-- Part 2: a list that starts inside a set and later leaves it has a first exit.

theorem first_exit (S : ℕ → Prop) : ∀ (l : List ℕ) (x : ℕ), S x → (∃ y ∈ l, ¬ S y) →
    ∃ p a b q, x :: l = p ++ a :: b :: q ∧ (∀ z ∈ p, S z) ∧ S a ∧ ¬ S b
  | [], x, _, ⟨y, hy, _⟩ => by simp at hy
  | y :: l, x, hx, ⟨z, hz, hnz⟩ => by
    by_cases hy : S y
    · have hz' : ∃ z ∈ l, ¬ S z := by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd hy hnz
        · exact ⟨z, hz, hnz⟩
      obtain ⟨p, a, b, q, he, hp, ha, hb⟩ := first_exit S l y hy hz'
      refine ⟨x :: p, a, b, q, by rw [he]; rfl, ?_, ha, hb⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hx
      · exact hp w hw
    · exact ⟨[], x, y, l, rfl, by simp, hx, hy⟩

-- Part 3: the graph on 170 vertices, two copies of the gadget joined into one cycle.

def cycRel (a b : ℕ) : Prop := a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b = 169) ∨ (a = 169 ∧ b = 0)

instance cycRelDec (a b : ℕ) : Decidable (cycRel a b) := by
  unfold cycRel
  infer_instance

def gadj (a b : ℕ) : Prop :=
  cycRel a b ∨ (a / 85 = b / 85 ∧ isChord (a % 85) (b % 85) = true)

def wt (a b : ℕ) : ℕ := if cycRel a b then 1 else 2

-- Facts about the table, checked entry by entry.

theorem table_ok :
    chords.all (fun p => decide (p.1 + 1 < p.2) && decide (p.2 < 85)) = true := by
  decide +kernel

theorem table_cover :
    (List.range 85).all (fun a => chords.any (fun p => p.1 == a || p.2 == a)) = true := by
  decide +kernel

theorem chord_pair {x y : ℕ} (hp : (x, y) ∈ chords) : x + 1 < y ∧ y < 85 := by
  have h := List.all_eq_true.mp table_ok (x, y) hp
  simpa using h

theorem isChord_iff (a b : ℕ) : isChord a b = true ↔ (a, b) ∈ chords ∨ (b, a) ∈ chords := by
  unfold isChord
  simp

theorem chord_facts (a b : ℕ) (h : isChord a b = true) : a + 1 < b ∨ b + 1 < a := by
  rcases (isChord_iff a b).mp h with h | h
  · have := chord_pair h
    omega
  · have := chord_pair h
    omega

theorem chord_exists : ∀ a < 85, ∃ b < 85, isChord a b = true := by
  intro a ha
  have h := List.all_eq_true.mp table_cover a (List.mem_range.mpr ha)
  obtain ⟨⟨x, y⟩, hp, hpa⟩ := List.any_eq_true.mp h
  have hxy := chord_pair hp
  have hpa' : x = a ∨ y = a := by simpa using hpa
  rcases hpa' with h1 | h1
  · refine ⟨y, hxy.2, (isChord_iff a y).mpr (Or.inl ?_)⟩
    rw [← h1]
    exact hp
  · refine ⟨x, by omega, (isChord_iff a x).mpr (Or.inr ?_)⟩
    rw [← h1]
    exact hp

theorem isChord_comm (a b : ℕ) : isChord a b = isChord b a := by
  unfold isChord
  exact Bool.or_comm _ _

theorem cycRel_comm {a b : ℕ} : cycRel a b ↔ cycRel b a := by
  unfold cycRel
  omega

theorem gadj_symm {a b : ℕ} (h : gadj a b) : gadj b a := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl (cycRel_comm.mp h)
  · exact Or.inr ⟨h1.symm, by rw [isChord_comm]; exact h2⟩

theorem gadj_irrefl (a : ℕ) : ¬ gadj a a := by
  rintro (h | ⟨_, h2⟩)
  · unfold cycRel at h
    omega
  · have := chord_facts (a % 85) (a % 85) h2
    omega

theorem wt_comm (a b : ℕ) : wt a b = wt b a := by
  unfold wt
  by_cases h : cycRel a b
  · rw [if_pos h, if_pos (cycRel_comm.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (cycRel_comm.mp h'))]

theorem wt_le (a b : ℕ) : wt a b ≤ 2 := by
  unfold wt
  split_ifs <;> omega

def G : SimpleGraph (Fin 170) where
  Adj u w := gadj u.val w.val
  symm := ⟨fun _ _ h => gadj_symm h⟩
  loopless := ⟨fun u h => gadj_irrefl u.val h⟩

def fv (j : ℕ) : Fin 170 := ⟨j % 170, Nat.mod_lt _ (by norm_num)⟩

theorem fv_val (j : ℕ) : (fv j).val = j % 170 := rfl

theorem fv_of_val (u : Fin 170) : fv u.val = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)

theorem fv_inj {a b : ℕ} (ha : a < 170) (hb : b < 170) (h : fv a = fv b) : a = b := by
  have := congrArg Fin.val h
  rw [fv_val, fv_val] at this
  omega

theorem fv_adj (j : ℕ) : G.Adj (fv j) (fv (j + 1)) := by
  show gadj (j % 170) ((j + 1) % 170)
  left
  unfold cycRel
  omega

theorem fv_last_adj : G.Adj (fv 169) (fv 0) := by
  show gadj (169 % 170) (0 % 170)
  left
  unfold cycRel
  omega

def nwalk {V : Type} (G : SimpleGraph V) (f : ℕ → V) (h : ∀ j, G.Adj (f j) (f (j + 1))) :
    (i : ℕ) → G.Walk (f 0) (f i)
  | 0 => SimpleGraph.Walk.nil
  | i + 1 => (nwalk G f h i).concat (h i)

theorem nwalk_support {V : Type} (G : SimpleGraph V) (f : ℕ → V)
    (h : ∀ j, G.Adj (f j) (f (j + 1))) (i : ℕ) :
    (nwalk G f h i).support = (List.range (i + 1)).map f := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show ((nwalk G f h i).concat (h i)).support = _
    rw [SimpleGraph.Walk.support_concat, ih, List.range_succ (n := i + 1), List.map_append]
    rfl

theorem nwalk_edges {V : Type} (G : SimpleGraph V) (f : ℕ → V)
    (h : ∀ j, G.Adj (f j) (f (j + 1))) (i : ℕ) :
    (nwalk G f h i).edges = (List.range i).map fun j => s(f j, f (j + 1)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show ((nwalk G f h i).concat (h i)).edges = _
    rw [SimpleGraph.Walk.edges_concat, ih, List.range_succ, List.map_append,
      List.concat_eq_append]
    rfl

/-- The Hamiltonian cycle 169, 0, 1, ..., 169. -/
def C : G.Walk (fv 169) (fv 169) :=
  SimpleGraph.Walk.cons fv_last_adj (nwalk G fv fv_adj 169)

theorem C_support_tail : C.support.tail = (List.range 170).map fv := by
  unfold C
  rw [SimpleGraph.Walk.support_cons, List.tail_cons, nwalk_support]

theorem C_edges :
    C.edges = s(fv 169, fv 0) :: (List.range 169).map (fun j => s(fv j, fv (j + 1))) := by
  unfold C
  rw [SimpleGraph.Walk.edges_cons, nwalk_edges]

theorem range_fv_nodup (n : ℕ) (hn : n ≤ 170) : ((List.range n).map fv).Nodup :=
  List.Nodup.map_on (fun a ha b hb hab =>
    fv_inj (by have := List.mem_range.mp ha; omega) (by have := List.mem_range.mp hb; omega) hab)
    List.nodup_range

theorem C_isCycle : C.IsCycle := by
  unfold C
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def, nwalk_support]
    exact range_fv_nodup 170 (le_refl _)
  · rw [nwalk_edges]
    intro hmem
    obtain ⟨j, hj, hje⟩ := List.mem_map.mp hmem
    have hj' : j < 169 := List.mem_range.mp hj
    rcases Sym2.eq_iff.mp hje with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := fv_inj (by omega) (by omega) h1
      omega
    · have e1 := fv_inj (by omega) (by omega) h1
      have e2 := fv_inj (by omega) (by omega) h2
      omega

theorem C_ham : C.IsHamiltonianCycle := by
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  refine ⟨C_isCycle, fun a => ?_⟩
  rw [C_support_tail]
  apply List.count_eq_one_of_mem (range_fv_nodup 170 (le_refl _))
  exact List.mem_map.mpr ⟨a.val, List.mem_range.mpr a.isLt, fv_of_val a⟩

theorem mem_C_edges (u w : Fin 170) : s(u, w) ∈ C.edges ↔ cycRel u.val w.val := by
  rw [C_edges, List.mem_cons, List.mem_map]
  have hu := u.isLt
  have hw := w.isLt
  constructor
  · rintro (h | ⟨j, hj, h⟩)
    · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        show cycRel (169 % 170) (0 % 170)
        unfold cycRel
        omega
      · rw [h1, h2]
        show cycRel (0 % 170) (169 % 170)
        unfold cycRel
        omega
    · have hj' : j < 169 := List.mem_range.mp hj
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]
        show cycRel (j % 170) ((j + 1) % 170)
        unfold cycRel
        omega
      · rw [← h1, ← h2]
        show cycRel ((j + 1) % 170) (j % 170)
        unfold cycRel
        omega
  · intro h
    unfold cycRel at h
    rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      refine ⟨u.val, List.mem_range.mpr (by omega), ?_⟩
      rw [Sym2.eq_iff]
      left
      exact ⟨fv_of_val u, Fin.ext (by rw [fv_val]; omega)⟩
    · right
      refine ⟨w.val, List.mem_range.mpr (by omega), ?_⟩
      rw [Sym2.eq_iff]
      right
      exact ⟨fv_of_val w, Fin.ext (by rw [fv_val]; omega)⟩
    · left
      rw [Sym2.eq_iff]
      right
      exact ⟨Fin.ext (by rw [fv_val]; omega), Fin.ext (by rw [fv_val]; omega)⟩
    · left
      rw [Sym2.eq_iff]
      left
      exact ⟨Fin.ext (by rw [fv_val]; omega), Fin.ext (by rw [fv_val]; omega)⟩

theorem every_vertex_chord (v : Fin 170) : ∃ w, G.Adj v w ∧ s(v, w) ∉ C.edges := by
  have hv := v.isLt
  have hm : v.val % 85 < 85 := Nat.mod_lt _ (by norm_num)
  obtain ⟨b, hb, hab⟩ := chord_exists (v.val % 85) hm
  have hf := chord_facts (v.val % 85) b hab
  have e1 : (85 * (v.val / 85) + b) / 85 = v.val / 85 := by omega
  have e2 : (85 * (v.val / 85) + b) % 85 = b := by omega
  refine ⟨⟨85 * (v.val / 85) + b, by omega⟩, ?_, ?_⟩
  · show gadj v.val (85 * (v.val / 85) + b)
    right
    rw [e1, e2]
    exact ⟨rfl, hab⟩
  · rw [mem_C_edges]
    show ¬ cycRel v.val (85 * (v.val / 85) + b)
    unfold cycRel
    omega

-- Part 4: the weight of a walk is a sum along its support.

theorem walk_sum (g : Sym2 (Fin 170) → ℕ) (f : ℕ → ℕ → ℕ)
    (hg : ∀ u w : Fin 170, g s(u, w) = f u.val w.val) {u w : Fin 170} (p : G.Walk u w) :
    (p.edges.map g).sum = psum f (p.support.map Fin.val) := by
  induction p with
  | nil => simp [psum_single]
  | cons h p ih =>
    rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, ih,
      SimpleGraph.Walk.support_cons, hg, ← SimpleGraph.Walk.cons_tail_support p]
    simp only [List.map_cons, psum_cons_cons]

-- Part 5: an arc inside one copy is a path of the gadget.

theorem arc_dir (c : ℕ) (A : List ℕ) (hc : ∀ x ∈ A, x / 85 = c) (hnd : A.Nodup)
    (hchain : A.IsChain gadj) (s t : ℕ) (hs : A.head? = some s) (ht : A.getLast? = some t)
    (h0 : s % 85 = 0) (h84 : t % 85 = 84) : psum wt A ≤ 84 := by
  have e : psum wt A = pathWeight (A.map (fun x => x % 85)) := by
    rw [pathWeight_eq, psum_map]
    refine psum_congr _ _ A (fun a ha b hb => ?_)
    have h1 := hc a ha
    have h2 := hc b hb
    show wt a b = stepWeight (a % 85) (b % 85)
    have hiff : cycRel a b ↔ (a % 85 + 1 = b % 85 ∨ b % 85 + 1 = a % 85) := by
      unfold cycRel
      omega
    unfold wt stepWeight
    by_cases hcr : cycRel a b
    · rw [if_pos hcr, if_pos (hiff.mp hcr)]
    · rw [if_neg hcr, if_neg (fun h => hcr (hiff.mpr h))]
  rw [e]
  refine half_bound _ ?_ ?_ ?_ ?_ ?_
  · exact List.Nodup.map_on (fun x hx y hy hxy => by
      have h1 := hc x hx
      have h2 := hc y hy
      have hxy' : x % 85 = y % 85 := hxy
      omega) hnd
  · intro v hv
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
    exact Nat.mod_lt _ (by norm_num)
  · rw [List.isChain_map]
    refine chain_imp_mem A (fun a ha b hb hab => ?_) hchain
    have h1 := hc a ha
    have h2 := hc b hb
    show adj (a % 85) (b % 85) = true
    unfold adj
    rcases hab with hcr | ⟨_, hch⟩
    · unfold cycRel at hcr
      have h3 : a % 85 + 1 = b % 85 ∨ b % 85 + 1 = a % 85 := by omega
      rcases h3 with h3 | h3 <;> simp [h3]
    · simp [hch]
  · simp [hs, h0]
  · simp [ht, h84]

theorem arc_bound (c : ℕ) (A : List ℕ) (hc : ∀ x ∈ A, x / 85 = c) (hnd : A.Nodup)
    (hchain : A.IsChain gadj) (s t : ℕ) (hs : A.head? = some s) (ht : A.getLast? = some t)
    (h : (s % 85 = 0 ∧ t % 85 = 84) ∨ (s % 85 = 84 ∧ t % 85 = 0)) : psum wt A ≤ 84 := by
  rcases h with ⟨h0, h84⟩ | ⟨h84, h0⟩
  · exact arc_dir c A hc hnd hchain s t hs ht h0 h84
  · have hrev : A.reverse.IsChain gadj :=
      List.isChain_reverse.mpr (chain_imp_mem A (fun a _ b _ hab => gadj_symm hab) hchain)
    have := arc_dir c A.reverse (fun x hx => hc x (List.mem_reverse.mp hx))
      (List.nodup_reverse.mpr hnd) hrev t s (by rw [List.head?_reverse]; exact ht)
      (by rw [List.getLast?_reverse]; exact hs) h0 h84
    rwa [psum_reverse wt wt_comm] at this

-- Part 6: a cycle inside one copy has at most 85 edges.

theorem one_copy (c : ℕ) (v : ℕ) (T : List ℕ) (hnd : T.Nodup) (hc : ∀ x ∈ T, x / 85 = c) :
    psum wt (v :: T) ≤ 170 := by
  have hlen : T.length ≤ 85 := by
    have hsub : T ⊆ (List.range 85).map (fun i => 85 * c + i) := by
      intro x hx
      have := hc x hx
      exact List.mem_map.mpr ⟨x % 85, List.mem_range.mpr (Nat.mod_lt _ (by norm_num)), by omega⟩
    have := List.Nodup.length_le_of_subset hnd hsub
    simpa using this
  have := psum_le wt wt_le (v :: T)
  simp only [List.length_cons] at this
  omega

-- Part 7: cutting a closed list at one of its steps leaves a path.

theorem break_cycle (v : ℕ) (T : List ℕ) (hnd : T.Nodup) (hlast : T.getLast? = some v)
    (hchain : (v :: T).IsChain gadj) (p q : List ℕ) (a b : ℕ)
    (hsplit : v :: T = p ++ a :: b :: q) :
    ∃ P : List ℕ, P.Nodup ∧ P.IsChain gadj ∧ P.head? = some b ∧ P.getLast? = some a ∧
      P.length = T.length ∧ (∀ x ∈ P, x ∈ T) ∧ psum wt (v :: T) = wt a b + psum wt P := by
  cases p with
  | nil =>
    rw [List.nil_append] at hsplit
    injection hsplit with h1 h2
    subst h1 h2
    exact ⟨b :: q, hnd, hchain.tail, rfl, hlast, rfl, fun x hx => hx, psum_cons_cons _ _ _ _⟩
  | cons v' p' =>
    rw [List.cons_append] at hsplit
    injection hsplit with h1 h2
    subst h1 h2
    have hsp : p' ++ a :: b :: q = (p' ++ [a]) ++ (b :: q) := by simp
    have hlast' : (b :: q).getLast? = some v := by
      rw [hsp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b q)] at hlast
      exact hlast
    obtain ⟨q0, hq0⟩ := List.getLast?_eq_some_iff.mp hlast'
    have hch : ((v :: (p' ++ [a])) ++ (b :: q)).IsChain gadj := by
      have e : (v :: (p' ++ [a])) ++ (b :: q) = v :: (p' ++ a :: b :: q) := by simp
      rw [e]
      exact hchain
    have hA := hch.left_of_append
    have hB := hch.right_of_append
    refine ⟨(b :: q) ++ (p' ++ [a]), ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · rw [hsp] at hnd
      exact (List.perm_append_comm.nodup_iff).mp hnd
    · refine List.IsChain.append hB hA.tail ?_
      intro x hx y hy
      have hxv : x = v := by
        rw [Option.mem_def, hlast'] at hx
        exact (Option.some.inj hx).symm
      rw [hxv]
      exact (List.isChain_cons.mp hA).1 y hy
    · rw [← List.append_assoc]
      exact List.getLast?_concat
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      tauto
    · have e1 : v :: (p' ++ a :: b :: q) = (v :: p') ++ a :: b :: q := rfl
      have e2 : (b :: q) ++ (p' ++ [a]) = q0 ++ v :: (p' ++ [a]) := by
        rw [hq0]
        simp
      have e3 : (v :: p') ++ [a] = v :: (p' ++ [a]) := rfl
      rw [e1, psum_append wt (v :: p') a (b :: q), psum_cons_cons wt a b q, e2,
        psum_append wt q0 v (p' ++ [a]), ← hq0, e3]
      omega

-- Part 8: a path that starts in copy 1 beside one bridge and ends in copy 0 beside the same
-- bridge crosses the other bridge once and splits into two arcs.

theorem path_bound (P : List ℕ) (hnd : P.Nodup) (hlt : ∀ x ∈ P, x < 170)
    (hchain : P.IsChain gadj) (hlen : 3 ≤ P.length) (s t : ℕ) (hs : P.head? = some s)
    (ht : P.getLast? = some t) (hst : (s = 85 ∧ t = 84) ∨ (s = 169 ∧ t = 0)) :
    psum wt P ≤ 169 := by
  obtain ⟨P', rfl⟩ := List.head?_eq_some_iff.mp hs
  have htmem : t ∈ s :: P' := List.mem_of_getLast? ht
  have htP : t ∈ P' := by
    rcases List.mem_cons.mp htmem with h | h
    · omega
    · exact h
  have hsS : 85 ≤ s := by omega
  have htS : ¬ 85 ≤ t := by omega
  obtain ⟨p, a, b, q, he, hp, ha, hb⟩ := first_exit (fun x => 85 ≤ x) P' s hsS ⟨t, htP, htS⟩
  rw [he] at hnd hchain hlt ht hlen hs ⊢
  have ha' : 85 ≤ a := ha
  have hb' : b < 85 := Nat.lt_of_not_le hb
  have hp' : ∀ z ∈ p, 85 ≤ z := hp
  have hab : gadj a b := (List.isChain_append_cons_cons.mp hchain).2.1
  have hchA : (p ++ [a]).IsChain gadj := (List.isChain_append_cons_cons.mp hchain).1
  have hchB : (b :: q).IsChain gadj := (List.isChain_append_cons_cons.mp hchain).2.2
  have ha170 : a < 170 := hlt a (by simp)
  have hb170 : b < 170 := hlt b (by simp)
  have hcases : (a = 85 ∧ b = 84) ∨ (a = 169 ∧ b = 0) := by
    rcases hab with h | ⟨h, _⟩
    · unfold cycRel at h
      omega
    · omega
  have hsp : p ++ a :: b :: q = (p ++ [a]) ++ (b :: q) := by simp
  rw [hsp] at hnd ht
  have hndA : (p ++ [a]).Nodup := hnd.of_append_left
  have hndB : (b :: q).Nodup := hnd.of_append_right
  have hdisj : ∀ x ∈ p ++ [a], x ∉ b :: q := fun x hx hx' =>
    (List.nodup_append.mp hnd).2.2 x hx x hx' rfl
  have hBlast : (b :: q).getLast? = some t := by
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b q)] at ht
    exact ht
  have hAhead : (p ++ [a]).head? = some s := by
    cases p with
    | nil => simpa using hs
    | cons x p2 => simpa using hs
  have hne : ¬ (a = s ∧ b = t) := by
    rintro ⟨h1, h2⟩
    rw [← h1] at hAhead
    rw [← h2] at hBlast
    cases p with
    | nil =>
      cases q with
      | nil => simp at hlen
      | cons y q2 =>
        rw [List.getLast?_cons_cons] at hBlast
        exact (List.nodup_cons.mp hndB).1 (List.mem_of_getLast? hBlast)
    | cons x p2 =>
      have hx : x = a := by simpa using hAhead
      have hmem : a ∈ p2 ++ [a] := by simp
      rw [hx] at hndA
      exact (List.nodup_cons.mp hndA).1 hmem
  have hsA : s ∈ p ++ [a] := List.mem_of_head? hAhead
  have haA : a ∈ p ++ [a] := by simp
  have hfour : (s = 85 ∧ t = 84 ∧ a = 169 ∧ b = 0) ∨ (s = 169 ∧ t = 0 ∧ a = 85 ∧ b = 84) := by
    omega
  have h85 : 85 ∈ p ++ [a] := by
    rcases hfour with ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩
    · rw [← h1]
      exact hsA
    · rw [← h3]
      exact haA
  have h169 : 169 ∈ p ++ [a] := by
    rcases hfour with ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩
    · rw [← h3]
      exact haA
    · rw [← h1]
      exact hsA
  have hBlt : ∀ x ∈ b :: q, x < 85 := by
    intro y hy
    by_contra hyS
    have hy85 : 85 ≤ y := Nat.le_of_not_lt hyS
    have hyq : y ∈ q := by
      rcases List.mem_cons.mp hy with h | h
      · omega
      · exact h
    obtain ⟨p3, a3, b3, q3, he3, _, ha3, hb3⟩ :=
      first_exit (fun x => x < 85) q b hb' ⟨y, hyq, hyS⟩
    have ha3' : a3 < 85 := ha3
    have hb3' : 85 ≤ b3 := Nat.le_of_not_lt hb3
    have hchB3 := hchB
    rw [he3] at hchB3
    have hab3 : gadj a3 b3 := (List.isChain_append_cons_cons.mp hchB3).2.1
    have hb3B : b3 ∈ b :: q := by
      rw [he3]
      simp
    have hb3lt : b3 < 170 := hlt b3 (by rw [hsp]; exact List.mem_append_right _ hb3B)
    have hb3c : b3 = 85 ∨ b3 = 169 := by
      rcases hab3 with h | ⟨h, _⟩
      · unfold cycRel at h
        omega
      · omega
    rcases hb3c with h | h
    · rw [h] at hb3B
      exact hdisj 85 h85 hb3B
    · rw [h] at hb3B
      exact hdisj 169 h169 hb3B
  have hAge : ∀ x ∈ p ++ [a], 85 ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hp' x h
    · rw [List.mem_singleton.mp h]
      exact ha'
  have hAlt : ∀ x ∈ p ++ [a], x < 170 := fun x hx =>
    hlt x (by rw [hsp]; exact List.mem_append_left _ hx)
  have hA := arc_bound 1 (p ++ [a])
    (fun x hx => by
      have h1 := hAge x hx
      have h2 := hAlt x hx
      omega) hndA hchA s a hAhead List.getLast?_concat (by omega)
  have hB := arc_bound 0 (b :: q)
    (fun x hx => by
      have h1 := hBlt x hx
      omega) hndB hchB b t rfl hBlast (by omega)
  have hw : wt a b = 1 := by
    unfold wt
    rw [if_pos]
    unfold cycRel
    omega
  rw [psum_append wt p a (b :: q), psum_cons_cons wt a b q]
  omega

-- Part 9: every closed duplicate-free list of the graph weighs at most 170.

theorem core (v : ℕ) (T : List ℕ) (hnd : T.Nodup) (hlt : ∀ x ∈ T, x < 170)
    (hchain : (v :: T).IsChain gadj) (hlast : T.getLast? = some v) (hlen : 3 ≤ T.length) :
    psum wt (v :: T) ≤ 170 := by
  by_cases h0 : ∀ x ∈ T, x < 85
  · exact one_copy 0 v T hnd (fun x hx => by
      have := h0 x hx
      omega)
  by_cases h1 : ∀ x ∈ T, 85 ≤ x
  · exact one_copy 1 v T hnd (fun x hx => by
      have := h1 x hx
      have := hlt x hx
      omega)
  obtain ⟨y, hyT, hy⟩ : ∃ y ∈ T, 85 ≤ y := by
    by_contra hcon
    exact h0 (fun x hx => Nat.lt_of_not_le (fun hle => hcon ⟨x, hx, hle⟩))
  obtain ⟨x, hxT, hx⟩ : ∃ x ∈ T, x < 85 := by
    by_contra hcon
    exact h1 (fun x hx => Nat.le_of_not_lt (fun hl => hcon ⟨x, hx, hl⟩))
  have hvT : v ∈ T := List.mem_of_getLast? hlast
  have hsplit : ∃ l1 x' l2, v :: T = l1 ++ x' :: l2 ∧ x' < 85 ∧ ∃ z ∈ l2, ¬ z < 85 := by
    by_cases hv : v < 85
    · exact ⟨[], v, T, rfl, hv, y, hyT, by omega⟩
    · obtain ⟨t1, t2, hT⟩ := List.append_of_mem hxT
      refine ⟨v :: t1, x, t2, by rw [hT, List.cons_append], hx, v, ?_, hv⟩
      have hne : t2 ≠ [] := by
        intro h2
        rw [hT, h2, List.getLast?_concat] at hlast
        have := Option.some.inj hlast
        omega
      have h2 := List.getLast?_append_of_ne_nil (t1 ++ [x]) hne
      have e : (t1 ++ [x]) ++ t2 = T := by
        rw [hT]
        simp
      rw [e, hlast] at h2
      exact List.mem_of_getLast? h2.symm
  obtain ⟨l1, x', l2, hL, hx', hex⟩ := hsplit
  obtain ⟨p, a, b, q, he, _, ha, hb⟩ := first_exit (fun z => z < 85) l2 x' hx' hex
  have ha' : a < 85 := ha
  have hb' : 85 ≤ b := Nat.le_of_not_lt hb
  have hL' : v :: T = (l1 ++ p) ++ a :: b :: q := by
    rw [hL, he, List.append_assoc]
  have hall : ∀ z ∈ v :: T, z < 170 := by
    intro z hz
    rcases List.mem_cons.mp hz with h | h
    · rw [h]
      exact hlt v hvT
    · exact hlt z h
  have ha170 : a < 170 := hall a (by rw [hL']; simp)
  have hb170 : b < 170 := hall b (by rw [hL']; simp)
  have hch := hchain
  rw [hL'] at hch
  have hab : gadj a b := (List.isChain_append_cons_cons.mp hch).2.1
  have hcases : (a = 84 ∧ b = 85) ∨ (a = 0 ∧ b = 169) := by
    rcases hab with h | ⟨h, _⟩
    · unfold cycRel at h
      omega
    · omega
  obtain ⟨P, hPnd, hPchain, hPhead, hPlast, hPlen, hPsub, hPsum⟩ :=
    break_cycle v T hnd hlast hchain (l1 ++ p) q a b hL'
  have hP := path_bound P hPnd (fun z hz => hlt z (hPsub z hz)) hPchain (by omega) b a
    hPhead hPlast (by omega)
  have hw : wt a b = 1 := by
    unfold wt
    rw [if_pos]
    unfold cycRel
    omega
  rw [hPsum]
  omega

-- Part 10: every cycle of the graph weighs at most 170.

theorem cycle_bound (g : Sym2 (Fin 170) → ℕ)
    (hg : ∀ u w : Fin 170, g s(u, w) = wt u.val w.val)
    {v : Fin 170} (D : G.Walk v v) (hD : D.IsCycle) : (D.edges.map g).sum ≤ 170 := by
  have h3 := hD.three_le_length
  have hlen : (D.support.tail.map Fin.val).length = D.length := by simp
  rw [walk_sum g wt hg D, ← SimpleGraph.Walk.cons_tail_support D, List.map_cons]
  refine core v.val (D.support.tail.map Fin.val) ?_ ?_ ?_ ?_ (by omega)
  · exact hD.support_nodup.map Fin.val_injective
  · intro x hx
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    exact u.isLt
  · have h1 := D.isChain_adj_support
    rw [← SimpleGraph.Walk.cons_tail_support D] at h1
    have h2 : ((v :: D.support.tail).map Fin.val).IsChain gadj :=
      (List.isChain_map Fin.val).mpr h1
    exact h2
  · rw [List.getLast?_map, List.getLast?_tail,
      if_neg (by rw [SimpleGraph.Walk.length_support]; omega),
      List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil D),
      SimpleGraph.Walk.getLast_support, Option.map_some]

end OMA.Dis

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460794.main) := by
  intro h
  obtain ⟨v, D, hD, hlt⟩ := h (Fin 170) OMA.Dis.G (OMA.Dis.fv 169) OMA.Dis.C OMA.Dis.C_ham
    OMA.Dis.every_vertex_chord
  rw [Fintype.card_fin] at hlt
  have hb := OMA.Dis.cycle_bound (fun e => if e ∈ OMA.Dis.C.edges then 1 else 2)
    (fun u w => by
      show (if s(u, w) ∈ OMA.Dis.C.edges then 1 else 2) = OMA.Dis.wt u.val w.val
      unfold OMA.Dis.wt
      simp only [OMA.Dis.mem_C_edges]) D hD
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hb)
