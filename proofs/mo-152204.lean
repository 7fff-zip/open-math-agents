import OMAStatements.S_mo_152204

open OMA.S_mo_152204

namespace Codex152204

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


set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem endpointBounds : ∀ i : Fin 75,
    (endpoints i).1 < (endpoints i).2 ∧ (endpoints i).2 < 85 := by
  decide +kernel

private def smallEnd (i : Fin 75) : Fin 85 :=
  ⟨(endpoints i).1, lt_trans (endpointBounds i).1 (endpointBounds i).2⟩

private def largeEnd (i : Fin 75) : Fin 85 :=
  ⟨(endpoints i).2, (endpointBounds i).2⟩

private def pair (i : Fin 75) : Finset (Fin 85) := {smallEnd i, largeEnd i}

private def cover : Finset (Finset (Fin 85)) := Finset.univ.image pair

private theorem coverCard : ∀ I ∈ cover, I.card = 2 := by
  intro I hI
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hI
  have hn : smallEnd i ≠ largeEnd i := by
    intro h
    have he := congrArg Fin.val h
    have hr := (endpointBounds i).1
    change (endpoints i).1 = (endpoints i).2 at he
    omega
  simp [pair, hn]

private def coverIndex (v : Fin 85) : Fin 75 :=
  ⟨digit 74401407981121457385804202086206329620948629085917504218313303405821188594177260790159146733807062411606594803674445451443116413144990176017208397312788917527041017922972628828229 7 v.val % 75, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem coverWitness : ∀ v : Fin 85, v ∈ pair (coverIndex v) := by
  decide +kernel

private theorem allCovered (v : Fin 85) : ∃ i : Fin 75, v ∈ pair i :=
  ⟨coverIndex v, coverWitness v⟩

private theorem coverUnion : cover.biUnion id = Finset.univ := by
  ext v
  simp only [Finset.mem_univ, iff_true, Finset.mem_biUnion, id_eq]
  obtain ⟨i, hi⟩ := allCovered v
  exact ⟨pair i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩

private abbrev CoverVertex := Fin 85 ⊕ {I // I ∈ cover}

private theorem hasIndex (I : {I // I ∈ cover}) : ∃ i : Fin 75, pair i = I.val := by
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp I.property
  exact ⟨i, hi⟩

private noncomputable def index (I : {I // I ∈ cover}) : Fin 75 :=
  Classical.choose (hasIndex I)

private theorem indexSpec (I : {I // I ∈ cover}) : pair (index I) = I.val :=
  Classical.choose_spec (hasIndex I)

private noncomputable def code (v : CoverVertex) : ℕ :=
  match v with
  | .inl i => i.val
  | .inr I => 85 + (index I).val

private theorem codeBound (v : CoverVertex) : code v < 160 := by
  cases v with
  | inl i => exact lt_trans i.isLt (by decide)
  | inr I =>
    have h := (index I).isLt
    change 85 + (index I).val < 160
    omega

private theorem codeInj : Function.Injective code := by
  intro u v h
  cases u with
  | inl i =>
    cases v with
    | inl j => exact congrArg Sum.inl (Fin.ext h)
    | inr J =>
      change i.val = 85 + (index J).val at h
      have hi := i.isLt
      omega
  | inr I =>
    cases v with
    | inl j =>
      change 85 + (index I).val = j.val at h
      have hj := j.isLt
      omega
    | inr J =>
      change 85 + (index I).val = 85 + (index J).val at h
      have he : index I = index J := Fin.ext (by omega)
      apply congrArg Sum.inr
      apply Subtype.ext
      rw [← indexSpec I, ← indexSpec J, he]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pathEdges : ∀ v : Fin 85, v.val + 1 < 85 →
    v.val + 1 ∈ neighbors v.val ∧ v.val ∈ neighbors (v.val + 1) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem chordEdges : ∀ i : Fin 75,
    85 + i.val ∈ neighbors (smallEnd i).val ∧
    85 + i.val ∈ neighbors (largeEnd i).val ∧
    (smallEnd i).val ∈ neighbors (85 + i.val) ∧
    (largeEnd i).val ∈ neighbors (85 + i.val) := by
  decide +kernel

private theorem chordCode {I : {I // I ∈ cover}} {v : Fin 85} (h : v ∈ I.val) :
    code (.inr I) ∈ neighbors (code (.inl v)) ∧
    code (.inl v) ∈ neighbors (code (.inr I)) := by
  rw [← indexSpec I] at h
  have edges := chordEdges (index I)
  simp only [pair, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl
  · exact ⟨edges.1, edges.2.2.1⟩
  · exact ⟨edges.2.1, edges.2.2.2⟩

private theorem edgeCode {u v : CoverVertex} (h : (GP 85 cover).Adj u v) :
    code v ∈ neighbors (code u) := by
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      change _ ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) at h
      rcases h.2 with hforward | hback
      · simpa [code, hforward] using (pathEdges i (by rw [hforward]; exact j.isLt)).1
      · simpa [code, hback] using (pathEdges j (by rw [hback]; exact i.isLt)).2
    | inr J =>
      change _ ∧ (False ∨ i ∈ J.val) at h
      exact (chordCode (h.2.resolve_left id)).1
  | inr I =>
    cases v with
    | inl j =>
      change _ ∧ (j ∈ I.val ∨ False) at h
      exact (chordCode (h.2.resolve_right id)).2
    | inr J =>
      change _ ∧ (False ∨ False) at h
      exact h.2.elim False.elim False.elim

private theorem routeOfWalk {u v : CoverVertex} (w : (GP 85 cover).Walk u v) :
    Route (code u) (code v) (w.support.tail.map code) := by
  induction w with
  | nil => exact .nil _
  | @cons u v t edge walk ih =>
    change Route (code u) (code t) (walk.support.map code)
    rw [← walk.cons_tail_support, List.map_cons]
    exact .cons (edgeCode edge) ih

theorem noLongPath :
    ¬ ∃ w : (GP 85 cover).Walk (.inl (0 : Fin 85)) (.inl (84 : Fin 85)),
      w.IsPath ∧ 84 < w.length := by
  rintro ⟨w, path, long⟩
  let xs := w.support.tail.map code
  have route : Route 0 84 xs := routeOfWalk w
  have support : 0 :: xs = w.support.map code := by
    dsimp [xs]
    change code (.inl (0 : Fin 85)) :: _ = _
    rw [← List.map_cons, w.cons_tail_support]
  have hn : (0 :: xs).Nodup := by
    rw [support]
    exact path.support_nodup.map codeInj
  have bb : ∀ v ∈ 0 :: xs, v < 160 := by
    rw [support]
    intro v hv
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv
    exact codeBound u
  have count : (0 :: xs).length ≤ 160 := by
    rw [← List.toFinset_card_of_nodup hn, ← Finset.card_range 160]
    apply Finset.card_le_card
    intro v hv
    exact Finset.mem_range.mpr (bb v (List.mem_toFinset.mp hv))
  have hxs : xs.length = w.length := by
    have he := congrArg List.length support
    simp only [List.length_cons, List.length_map, SimpleGraph.Walk.length_support] at he
    omega
  have room : xs.length < 160 := by
    simp only [List.length_cons] at count
    omega
  have hbound : (xs.length : ℤ) ≤ 84 :=
    branchSound route hn firstPort bb room room.le (by simp) branchCertificate
  omega

theorem counterexample : ¬ (type_of% @OMA.S_mo_152204.main) := by
  intro h
  have w := h 85 (by decide) cover coverCard coverUnion
  exact noLongPath w

end Codex152204

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_152204.main) :=
  Codex152204.counterexample
