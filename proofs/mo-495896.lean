import OMAStatements.S_mo_495896

open OMA.S_mo_495896

theorem OMA.solution : type_of% @OMA.S_mo_495896.main := by
  intro A B A' B' _ _ _ _ f g α β square
  have commute (x : A) : β (f x) = g (α x) :=
    congrArg (fun h : A →* B' => h x) square
  let γ : f.ker →* g.ker :=
    { toFun := fun x => ⟨α x.1, MonoidHom.mem_ker.mpr (by
        rw [← commute, MonoidHom.mem_ker.mp x.property, map_one])⟩
      map_one' := Subtype.ext (α.map_one)
      map_mul' := fun x y => Subtype.ext (α.map_mul x.1 y.1) }
  have inj (ha : Function.Injective α) : Function.Injective γ := by
    intro x y h
    exact Subtype.ext (ha (congrArg (fun z : g.ker => z.1) h))
  have surj (ha : Function.Surjective α) (hb : Function.Injective β) :
      Function.Surjective γ := by
    intro y
    obtain ⟨x, hx⟩ := ha y.1
    have hker : x ∈ f.ker := by
      apply MonoidHom.mem_ker.mpr
      apply hb
      rw [commute, hx, MonoidHom.mem_ker.mp y.property, map_one]
    exact ⟨⟨x, hker⟩, Subtype.ext hx⟩
  refine ⟨γ, ⟨fun _ => rfl, inj, surj, ?_⟩, ?_⟩
  · intro ha hb
    exact ⟨inj ha.1, surj ha.2 hb.1⟩
  · intro δ hδ
    apply DFunLike.ext
    intro x
    apply Subtype.ext
    exact hδ.1 x
