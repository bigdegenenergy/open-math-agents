import OMAReductions.R_mo_391468_R1

/- Credit: @bigdegenenergy. -/

theorem OMA.solution : OMA.R_mo_391468_R1.H1 := by
  classical
  intro X K 𝒜 hcover htrans hbound
  let R : X → X → Prop := fun x y => ∃ A ∈ 𝒜, x ∈ A ∧ y ∈ A
  have hrefl (x : X) : R x x := by
    have hx : x ∈ ⋃₀ 𝒜 := hcover.symm ▸ Set.mem_univ x
    obtain ⟨A, hA, hxA⟩ := Set.mem_sUnion.mp hx
    exact ⟨A, hA, hxA, hxA⟩
  have hsymm {x y : X} (h : R x y) : R y x := by
    obtain ⟨A, hA, hx, hy⟩ := h
    exact ⟨A, hA, hy, hx⟩
  let C (x : X) : Set X := {y | R x y}
  have hsmall (x : X) : Cardinal.mk (C x) ≤ Cardinal.mk K :=
    (hbound (C x) (fun _ hy _ hz _ => htrans (hsymm hy) hz)).le
  let emb (S : Set X) (hS : Cardinal.mk S ≤ Cardinal.mk K) : S ↪ K :=
    Classical.choice ((Cardinal.le_def S K).mp hS)
  refine ⟨fun x => emb (C x) (hsmall x) ⟨x, hrefl x⟩, ?_⟩
  intro A hA x hx y hy hcolor
  have hxy : R x y := ⟨A, hA, hx, hy⟩
  have hclasses : C x = C y := by
    ext z
    exact ⟨fun hz => htrans (hsymm hxy) hz, fun hz => htrans hxy hz⟩
  have compare (S T : Set X) (hS : Cardinal.mk S ≤ Cardinal.mk K)
      (hT : Cardinal.mk T ≤ Cardinal.mk K) (u : S) (v : T) (hST : S = T)
      (heq : emb S hS u = emb T hT v) : (u : X) = (v : X) := by
    subst T
    exact congrArg Subtype.val ((emb S hS).injective heq)
  exact compare (C x) (C y) (hsmall x) (hsmall y) ⟨x, hrefl x⟩ ⟨y, hrefl y⟩
    hclasses hcolor
