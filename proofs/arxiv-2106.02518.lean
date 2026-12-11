import OMAStatements.S_arxiv_2106_02518

open OMA.S_arxiv_2106_02518

namespace OMA.P_arxiv_2106_02518

lemma commute_pow {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (f : X →ₗ[ℂ] Y)
    (D : Module.End ℂ X) (E : Module.End ℂ Y)
    (h : ∀ x, E (f x) = f (D x)) (n : ℕ) (x : X) :
    (E ^ n) (f x) = f ((D ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', Module.End.mul_apply, ih, h]

end OMA.P_arxiv_2106_02518

open OMA.P_arxiv_2106_02518

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_02518.main := by
  intro J V₁ V V₂ _ _ _ _ _ _ _ _ i q hi hq he I N hIN A B C hA hC
  have ha j (x : V₁) : B j (i x) = i (A j x) := LinearMap.congr_fun (hA j) x
  have hc j (x : V) : C j (q x) = q (B j x) := LinearMap.congr_fun (hC j) x
  have bij j : Function.Bijective (B j) ↔
      Function.Bijective (A j) ∧ Function.Bijective (C j) := by
    constructor
    · intro hb
      have hinj : Function.Injective (A j) := by
        intro x y hxy
        apply hi
        apply hb.1
        rw [ha, ha, hxy]
      have hsurj : Function.Surjective (C j) := by
        intro z
        obtain ⟨x, rfl⟩ := hq z
        obtain ⟨y, rfl⟩ := hb.2 x
        exact ⟨q y, hc j y⟩
      exact ⟨⟨hinj, LinearMap.surjective_of_injective hinj⟩,
        ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩⟩
    · rintro ⟨hab, hcb⟩
      constructor
      · apply (injective_iff_map_eq_zero (B j)).2
        intro x hx
        have hqx : q x = 0 := hcb.1 (by rw [hc, hx, map_zero, map_zero])
        obtain ⟨y, rfl⟩ := (he x).mp hqx
        have hay : A j y = 0 := hi (by rw [← ha, hx, map_zero])
        have hy : y = 0 := hab.1 (by rw [hay, map_zero])
        rw [hy, map_zero]
      · intro x
        obtain ⟨z, hz⟩ := hcb.2 (q x)
        obtain ⟨y, rfl⟩ := hq z
        have hdiff : q (x - B j y) = 0 := by
          rw [map_sub, ← hc, hz, sub_self]
        obtain ⟨w, hw⟩ := (he _).mp hdiff
        obtain ⟨u, hu⟩ := hab.2 w
        refine ⟨i u + y, ?_⟩
        rw [map_add, ha, hu, hw, sub_add_cancel]
  have nil j : IsNilpotent (B j) ↔ IsNilpotent (A j) ∧ IsNilpotent (C j) := by
    constructor
    · rintro ⟨n, hn⟩
      constructor
      · refine ⟨n, LinearMap.ext fun x => hi ?_⟩
        simp only [← commute_pow i (A j) (B j) (ha j), hn, LinearMap.zero_apply, map_zero]
      · refine ⟨n, LinearMap.ext fun z => ?_⟩
        obtain ⟨x, rfl⟩ := hq z
        simp only [commute_pow q (B j) (C j) (hc j), hn, LinearMap.zero_apply, map_zero]
    · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
      refine ⟨m + n, LinearMap.ext fun x => ?_⟩
      have hx : q ((B j ^ n) x) = 0 := by
        rw [← commute_pow q (B j) (C j) (hc j), hn, LinearMap.zero_apply]
      obtain ⟨y, hy⟩ := (he _).mp hx
      rw [pow_add, Module.End.mul_apply, ← hy, commute_pow i (A j) (B j) (ha j),
        hm, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  constructor
  · rintro ⟨hb, hn⟩
    exact ⟨⟨fun j hj => ((bij j).mp (hb j hj)).1, fun j hj => ((nil j).mp (hn j hj)).1⟩,
      ⟨fun j hj => ((bij j).mp (hb j hj)).2, fun j hj => ((nil j).mp (hn j hj)).2⟩⟩
  · rintro ⟨⟨haI, haN⟩, ⟨hcI, hcN⟩⟩
    exact ⟨fun j hj => (bij j).mpr ⟨haI j hj, hcI j hj⟩,
      fun j hj => (nil j).mpr ⟨haN j hj, hcN j hj⟩⟩
