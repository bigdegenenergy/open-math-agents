import OMAReductions.R_mo_178643_R1

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_178643

private def involutionSubgroup {K : Type*} [Group K] (x : K) (hx : x * x = 1) :
    Subgroup K where
  carrier := {y | y = 1 ∨ y = x}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    change a = 1 ∨ a = x at ha
    change b = 1 ∨ b = x at hb
    change a * b = 1 ∨ a * b = x
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hx]
  inv_mem' := by
    intro a ha
    change a = 1 ∨ a = x at ha
    change a⁻¹ = 1 ∨ a⁻¹ = x
    rcases ha with rfl | rfl
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right hx)

private theorem involutionSubgroup_inf {K : Type*} [Group K] {x y : K}
    (hx : x * x = 1) (hy : y * y = 1) (hne : x ≠ y) :
    involutionSubgroup x hx ⊓ involutionSubgroup y hy = ⊥ := by
  refine le_antisymm ?_ bot_le
  rintro z ⟨hzx, hzy⟩
  change z = 1 ∨ z = x at hzx
  change z = 1 ∨ z = y at hzy
  exact Subgroup.mem_bot.mpr
    (hzx.elim id (fun h => hzy.elim id (fun h' => (hne (h.symm.trans h')).elim)))

private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

private theorem klein_obstruction : ¬ IsDistribInterval (⊥ : Subgroup Klein) ⊤ := by
  let u : Klein := Multiplicative.ofAdd (1, 0)
  let v : Klein := Multiplicative.ofAdd (0, 1)
  let w : Klein := Multiplicative.ofAdd (1, 1)
  have hu2 : u * u = 1 := by decide
  have hv2 : v * v = 1 := by decide
  have hw2 : w * w = 1 := by decide
  have huv : u ≠ v := by decide
  have huw : u ≠ w := by decide
  have hu1 : u ≠ 1 := by decide
  have hvw : v * w = u := by decide
  let U := involutionSubgroup u hu2
  let V := involutionSubgroup v hv2
  let W := involutionSubgroup w hw2
  have hUV : U ⊓ V = ⊥ := involutionSubgroup_inf hu2 hv2 huv
  have hUW : U ⊓ W = ⊥ := involutionSubgroup_inf hu2 hw2 huw
  have hu : u ∈ U ⊓ (V ⊔ W) := by
    refine ⟨Or.inr rfl, ?_⟩
    rw [← hvw]
    exact (V ⊔ W).mul_mem
      ((show V ≤ V ⊔ W from le_sup_left) (show v ∈ V from Or.inr rfl))
      ((show W ≤ V ⊔ W from le_sup_right) (show w ∈ W from Or.inr rfl))
  intro hd
  rw [hd U V W bot_le le_top bot_le le_top bot_le le_top, hUV, hUW, sup_idem] at hu
  exact hu1 (Subgroup.mem_bot.mp hu)

theorem OMA.solution : OMA.R_mo_178643_R1.H1 := by
  intro M _ H G L f hLG hH hsurj hd
  let lift (S : Subgroup Klein) : Subgroup M := (S.comap f).map L.subtype
  have hi : Function.Injective L.subtype := Subtype.val_injective
  have hinj : Function.Injective lift := by
    intro A B h
    exact Subgroup.comap_injective hsurj (Subgroup.map_injective hi h)
  have hInf (A B : Subgroup Klein) : lift (A ⊓ B) = lift A ⊓ lift B := by
    dsimp only [lift]
    rw [Subgroup.comap_inf, Subgroup.map_inf _ _ _ hi]
  have hSup (A B : Subgroup Klein) : lift (A ⊔ B) = lift A ⊔ lift B := by
    dsimp only [lift]
    rw [← Subgroup.comap_sup_eq f A B hsurj, Subgroup.map_sup]
  have hlow (A : Subgroup Klein) : H ≤ lift A :=
    hH.trans (Subgroup.map_mono (Subgroup.ker_le_comap f A))
  have hhigh (A : Subgroup Klein) : lift A ≤ G := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Subgroup.mem_map.mp hx
    exact hLG y.property
  apply klein_obstruction
  intro A B C _ _ _ _ _ _
  apply hinj
  simpa only [hInf, hSup] using
    hd (lift A) (lift B) (lift C) (hlow A) (hhigh A) (hlow B) (hhigh B) (hlow C) (hhigh C)
