import OMAStatements.S_mo_455953

open OMA.S_mo_455953 Set TopologicalSpace

namespace OMA.P_mo_455953

variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]

lemma near_move {o x : X} {R : ℝ} {g : G}
    (hx : dist x o ≤ R) (hg : dist x (g • o) ≤ dist x o) : g ∈ moves o R := by
  change dist o (g • o) ≤ 2 * R
  have ht := dist_triangle o x (g • o)
  rw [dist_comm o x] at ht
  linarith

lemma local_data {o : X} {R : ℝ} {H K : Subgroup G} {strict : Bool}
    (ha : agree (moves o R) H K) :
    region o R H = region o R K ∧ pairings strict o R H = pairings strict o R K := by
  have region_sub (A B : Subgroup G) (h : agree (moves o R) A B) :
      region o R A ⊆ region o R B := by
    intro x hx
    rcases hx with ⟨hx, hA⟩
    refine ⟨hx, fun g hg => ?_⟩
    by_contra! hn
    exact hn.not_ge (hA g ((h g (near_move hx hn.le)).mpr hg))
  have hs : agree (moves o R) K H := fun g hg => (ha g hg).symm
  have hr := Subset.antisymm (region_sub H K ha) (region_sub K H hs)
  refine ⟨hr, Subset.antisymm ?_ ?_⟩
  · intro g hg
    rcases hg with ⟨hgH, hg1, x, hx, he, ht⟩
    refine ⟨(ha g (near_move hx.1 he.le)).mp hgH, hg1, x, hr ▸ hx, he, ?_⟩
    intro hb h hh hh1 hhg
    by_contra! hn
    exact hn.not_gt (ht hb h ((ha h (near_move hx.1 hn)).mpr hh) hh1 hhg)
  · intro g hg
    rcases hg with ⟨hgK, hg1, x, hx, he, ht⟩
    refine ⟨(hs g (near_move hx.1 he.le)).mp hgK, hg1, x, hr.symm ▸ hx, he, ?_⟩
    intro hb h hh hh1 hhg
    by_contra! hn
    exact hn.not_gt (ht hb h ((hs h (near_move hx.1 hn)).mpr hh) hh1 hhg)

lemma recover {o : X} {R : ℝ} {H K : Subgroup G} {strict : Bool}
    (proper : (moves (G := G) o R).Finite)
    (free : Function.Injective (fun g : G => g • o))
    (mid : ∀ x y : X, ∃ m, dist m x = dist x y / 2 ∧ dist m y = dist x y / 2)
    (sharp : strict = true → Sharp X)
    (hp : pairings strict o R H ⊆ pairings strict o R K) :
    ∀ g ∈ moves o R, g ∈ H → g ∈ K := by
  classical
  let D (g : G) := dist o (g • o)
  let bad : Set G := {g ∈ moves o R | g ∈ H ∧ g ∉ K}
  have hf : bad.Finite := proper.subset fun _ h => h.1
  intro a ha haH
  by_contra haK
  obtain ⟨g, ⟨hgR, hgH, hgK⟩, hmin⟩ :=
    Set.exists_min_image bad D hf ⟨a, ha, haH, haK⟩
  have hg1 : g ≠ 1 := fun e => hgK (e ▸ K.one_mem)
  have hgR' : D g ≤ 2 * R := hgR
  obtain ⟨m, hm0, hmg⟩ := mid o (g • o)
  have hmR : dist m o ≤ R := by change dist m o = D g / 2 at hm0; linarith
  have earlier (h : G) (hh : h ∈ H) (hlt : D h < D g) : h ∈ K := by
    by_contra hn
    exact hlt.not_ge (hmin h ⟨hlt.le.trans hgR', hh, hn⟩)
  have forbid (h : G) (hh : h ∈ H) (h₁ : D h < D g)
      (h₂ : dist (g • o) (h • o) < D g) : False := by
    have hdist : D (h⁻¹ * g) = dist (g • o) (h • o) := by
      unfold D
      rw [dist_comm]
      simpa [mul_smul] using dist_smul h⁻¹ (g • o) (h • o)
    have hk := K.mul_mem (earlier h hh h₁)
      (earlier (h⁻¹ * g) (H.mul_mem (H.inv_mem hh) hgH) (hdist ▸ h₂))
    exact hgK (by simpa using hk)
  have bounds (h : G) :
      D h ≤ dist m o + dist m (h • o) ∧
      dist (g • o) (h • o) ≤ dist m (g • o) + dist m (h • o) := by
    constructor
    · simpa only [D, dist_comm o m] using dist_triangle o m (h • o)
    · simpa only [dist_comm (g • o) m] using dist_triangle (g • o) m (h • o)
  have hm : m ∈ region o R H := by
    refine ⟨hmR, fun h hh => ?_⟩
    by_contra! hn
    obtain ⟨h₁, h₂⟩ := bounds h
    exact forbid h hh (by unfold D at *; linarith) (by unfold D at *; linarith)
  have hgpair : g ∈ pairings strict o R H := by
    refine ⟨hgH, hg1, m, hm, hmg.trans hm0.symm, ?_⟩
    intro hb h hh hh1 hhg
    by_contra! hn
    obtain ⟨h₁, h₂⟩ := bounds h
    refine forbid h hh (lt_of_le_of_ne (by unfold D at *; linarith) ?_)
      (lt_of_le_of_ne (by unfold D at *; linarith) ?_)
    · intro he
      exact hhg (free (sharp hb o (g • o) m (h • o) hm0 hmg (hn.trans_eq hm0) he))
    · intro he
      have he' := sharp hb (g • o) o m (h • o)
        (by simpa only [dist_comm (g • o) o] using hmg)
        (by simpa only [dist_comm (g • o) o] using hm0)
        (by simpa only [dist_comm (g • o) o] using hn.trans_eq hm0)
        (by simpa only [dist_comm (g • o) o] using he)
      exact hh1 (free (by simpa using he'))
  exact hgK (hp hgpair).1

end OMA.P_mo_455953

open OMA.P_mo_455953

theorem OMA.solution : type_of% @OMA.S_mo_455953.main := by
  intro G _ X _ _ _ o proper free mid strict sharp
  have hdata (R : ℝ) (H K : Subgroup G) :=
    @local_data G X _ _ _ _ o R H K strict
  have hrec (R : ℝ) (H K : Subgroup G)
      (h : pairings strict o R H = pairings strict o R K) : agree (moves o R) H K := by
    intro g hg
    exact ⟨recover (proper R) free mid sharp h.le g hg,
      recover (proper R) free mid sharp h.ge g hg⟩
  have ht : geometric G = polyhedral strict o := by
    apply le_antisymm
    · apply le_generateFrom
      rintro _ ⟨H, R, rfl⟩
      have e : {K : Subgroup G | region o R H = region o R K ∧
          pairings strict o R H = pairings strict o R K} = {K | agree (moves o R) H K} :=
        Set.ext fun K => ⟨fun h => hrec R H K h.2, hdata R H K⟩
      rw [e]
      exact isOpen_generateFrom_of_mem ⟨H, moves o R, proper R, rfl⟩
    · apply le_generateFrom
      rintro _ ⟨H, s, hs, rfl⟩
      obtain ⟨b, hr⟩ := Set.exists_upper_bound_image s (fun g => dist o (g • o)) hs
      let r := dist o (b • o)
      letI : TopologicalSpace (Subgroup G) := polyhedral strict o
      apply isOpen_iff_forall_mem_open.mpr
      intro K hk
      refine ⟨{L | region o (r / 2) K = region o (r / 2) L ∧
        pairings strict o (r / 2) K = pairings strict o (r / 2) L}, ?_, ?_, ⟨rfl, rfl⟩⟩
      · intro L hL g hg
        have hm : g ∈ moves o (r / 2) := by
          change dist o (g • o) ≤ 2 * (r / 2)
          have hb : dist o (g • o) ≤ r := hr g hg
          linarith
        exact (hk g hg).trans (hrec (r / 2) K L hL.2 g hm)
      · exact isOpen_generateFrom_of_mem ⟨K, r / 2, rfl⟩
  exact ⟨fun R H K => ⟨⟨fun h => (hdata R H K h).2, hrec R H K⟩,
    fun h => (hdata R H K h).1⟩, ht, congrArg (@borel (Subgroup G)) ht⟩
