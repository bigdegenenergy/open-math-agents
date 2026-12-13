import OMAStatements.S_mo_477361

open OMA.S_mo_477361
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_477361.main := by
  intro C _ F a X β naturality
  refine ⟨fun x => β a (𝟙 a, x), ?_, ?_⟩
  · intro h v x
    simpa only [Category.comp_id] using naturality h a v (𝟙 a) x
  · intro u hu
    funext x
    simpa only [Functor.map_id_apply] using hu a (𝟙 a) x
