import OMAStatements.S_mo_209527

open OMA.S_mo_209527

theorem OMA.solution : type_of% @OMA.S_mo_209527.main := by
  intro G X _ _ _ _ _ htree hiso g K hK hg x
  obtain ⟨hmid, hfour⟩ := htree
  have hd (u v : X) : dist (g • u) (g • v) = dist u v :=
    (hiso g).dist_eq u v
  let S : Set X := (fun k : G => k • x) '' (K : Set G)
  have hs : IsCompact S := hK.image (by fun_prop)
  have hx : x ∈ S := ⟨1, K.one_mem, one_smul G x⟩
  have hinv (y : X) (hy : y ∈ S) : g⁻¹ • y ∈ S := by
    obtain ⟨k, hk, rfl⟩ := hy
    exact ⟨g⁻¹ * k, K.mul_mem (K.inv_mem hg) hk, mul_smul _ _ _⟩
  obtain ⟨⟨a,b⟩, hab, hmax⟩ := (hs.prod hs).exists_isMaxOn
    ⟨(x,x), hx, hx⟩ continuous_dist.continuousOn
  have hbnd (u v : X) (hu : u ∈ S) (hv : v ∈ S) :
      dist u v ≤ dist a b := hmax (show (u,v) ∈ S ×ˢ S from ⟨hu,hv⟩)
  obtain ⟨c, hca, hcb⟩ := hmid a b
  have hc (y : X) (hy : y ∈ S) : dist c y ≤ dist a b / 2 := by
    have h := hfour a b c y
    rw [dist_comm a c, dist_comm b c, hca, hcb] at h
    have ha := hbnd a y hab.1 hy
    have hb := hbnd b y hab.2 hy
    have hh : max (dist a b / 2 + dist b y) (dist a y + dist a b / 2)
        ≤ dist a b + dist a b / 2 := max_le (by linarith) (by linarith)
    linarith
  have hgc (y : X) (hy : y ∈ S) : dist (g • c) y ≤ dist a b / 2 := by
    have h := hd c (g⁻¹ • y)
    rw [smul_inv_smul] at h
    rw [h]
    exact hc _ (hinv y hy)
  have hfix : g • c = c := by
    apply eq_of_dist_eq_zero
    have h := hfour (g • c) c a b
    have ha := hc a hab.1
    have hb := hc b hab.2
    have hga := hgc a hab.1
    have hgb := hgc b hab.2
    have hh : max (dist (g • c) a + dist c b) (dist (g • c) b + dist c a)
        ≤ dist a b := max_le (by linarith) (by linarith)
    linarith [dist_nonneg (x := g • c) (y := c)]
  obtain ⟨m, hmx, hmgy⟩ := hmid x (g • x)
  have hcx : dist c (g • x) = dist c x := by
    have h := hd c x
    rwa [hfix] at h
  have hcm : dist c m ≤ dist c x - dist x (g • x) / 2 := by
    have h := hfour x (g • x) m c
    rw [dist_comm x m, dist_comm (g • x) m, hmx, hmgy,
      dist_comm x c, dist_comm (g • x) c, hcx, dist_comm m c] at h
    rw [add_comm (dist c x), max_self] at h
    linarith
  have hgm : dist (g • m) c = dist m c := by
    have h := hd m c
    rwa [hfix] at h
  have hmf : g • m = m := by
    apply eq_of_dist_eq_zero
    have h := hfour (g • m) m (g • x) c
    rw [hd m x, hgm, hmx, hmgy, dist_comm m c,
      dist_comm (g • x) c, hcx] at h
    rw [add_comm (dist c m), max_self] at h
    linarith [dist_nonneg (x := g • m) (y := m)]
  refine ⟨m, hmf, hmx, ?_⟩
  intro w hw
  have h := hd x w
  rw [hw] at h
  have htri := dist_triangle x w (g • x)
  rw [dist_comm w (g • x), h, dist_comm x w] at htri
  linarith
