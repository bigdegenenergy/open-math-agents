import OMAStatements.S_mo_230380

open OMA.S_mo_230380
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_230380.main := by
  intro C D _ _ _ F _ _ h
  have essSurj : F.EssSurj := by
    constructor
    intro Y
    obtain ⟨X, ⟨t⟩⟩ := h Y
    have retract_assoc {Z : D} (f : Y ⟶ Z) : t.i ≫ t.r ≫ f = f := by
      rw [← Category.assoc, t.retract, Category.id_comp]
    let p := F.preimage (t.r ≫ t.i)
    have hp : F.map p = t.r ≫ t.i := F.map_preimage _
    have idem : p ≫ p = p := by
      apply F.map_injective
      rw [F.map_comp, hp, Category.assoc, retract_assoc]
    obtain ⟨W, i, e, hi, he⟩ := IsIdempotentComplete.idempotents_split X p idem
    have split : F.map e ≫ F.map i = t.r ≫ t.i := by
      rw [← F.map_comp, he, hp]
    have split_id : F.map i ≫ F.map e = 𝟙 (F.obj W) := by
      rw [← F.map_comp, hi, F.map_id]
    refine ⟨W, ⟨{ hom := F.map i ≫ t.r, inv := t.i ≫ F.map e
                  hom_inv_id := ?_, inv_hom_id := ?_ }⟩⟩
    · simp only [Category.assoc]
      rw [← Category.assoc t.r t.i (F.map e), ← split,
        Category.assoc (F.map e) (F.map i), split_id, Category.comp_id, split_id]
    · simp only [Category.assoc]
      rw [← Category.assoc (F.map e) (F.map i) t.r, split, Category.assoc,
        retract_assoc, t.retract]
  exact ⟨essSurj, { essSurj := essSurj }⟩
