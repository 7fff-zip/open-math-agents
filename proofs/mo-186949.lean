import OMAStatements.S_mo_186949

open OMA.S_mo_186949

theorem OMA.solution : type_of% @OMA.S_mo_186949.main := by
  intro x y hx hy hzero
  funext t
  by_contra hne
  let r := dist (x t) (y t) / 3
  have hr : 0 < r := div_pos (dist_pos.mpr hne) (by norm_num)
  obtain ⟨a, ha, hxa⟩ := Metric.continuousWithinAt_iff.mp (hx.1 t) r hr
  obtain ⟨b, hb, hyb⟩ := Metric.continuousWithinAt_iff.mp (hy.1 t) r hr
  let d := min (min a b) r
  have hd : 0 < d := lt_min (lt_min ha hb) hr
  have hsmall : rho x y < ENNReal.ofReal d := hzero ▸ ENNReal.ofReal_pos.mpr hd
  obtain ⟨l, hl⟩ := iInf_lt_iff.mp hsmall
  have hxy (s : unitInterval) : dist (x (l.val s)) (y s) < d :=
    edist_lt_ofReal.mp ((le_iSup (fun u => edist (x (l.val u)) (y u)) s).trans_lt
      ((le_max_left _ _).trans_lt hl))
  have htime (s : unitInterval) : dist (l.val s) s < d :=
    edist_lt_ofReal.mp ((le_iSup (fun u => edist (l.val u) u) s).trans_lt
      ((le_max_right _ _).trans_lt hl))
  have hda : d ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hdb : d ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have hdr : d ≤ r := min_le_right _ _
  by_cases ht : t ≤ l.val t
  · have near := hxa ht ((htime t).trans_le hda)
    have close := (hxy t).trans_le hdr
    have tri := dist_triangle (x t) (x (l.val t)) (y t)
    rw [dist_comm (x t) (x (l.val t))] at tri
    dsimp [r] at near close
    linarith only [near, close, tri, (dist_nonneg : 0 ≤ dist (x t) (y t))]
  · obtain ⟨s, hs⟩ := l.property.2.2 t
    have hts : t ≤ s := by
      by_contra! h
      exact ht (hs.ge.trans (l.property.1 h.le))
    have time := htime s
    rw [hs, dist_comm] at time
    have near := hyb hts (time.trans_le hdb)
    have close := (hxy s).trans_le hdr
    rw [hs] at close
    have tri := dist_triangle (x t) (y s) (y t)
    dsimp [r] at near close
    linarith only [near, close, tri, (dist_nonneg : 0 ≤ dist (x t) (y t))]
