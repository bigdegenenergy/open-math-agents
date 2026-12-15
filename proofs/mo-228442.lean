import OMAStatements.S_mo_228442

namespace OMA.P_mo_228442

open OMA.S_mo_228442
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Simplicial Opposite

variable {X Y Z K L : SSet.{0}} {f : X ⟶ Z} {g : Y ⟶ Z}

lemma along_comp {m n p : SimplexCategory} (a : m ⟶ n) (b : n ⟶ p) :
    along K (a ≫ b) = along K a ≫ along K b := by
  change K ◁ SSet.stdSimplex.{0}.map (a ≫ b) = along K a ≫ along K b
  rw [CategoryTheory.Functor.map_comp SSet.stdSimplex.{0}, whiskerLeft_comp]

lemma section_projection :
    pointSection K ≫ fst K (simplex ⦋0⦌) = 𝟙 K := by
  simp [pointSection]

lemma projection_section (n : SimplexCategory) :
    fst K (simplex n) ≫ pointSection K =
      along K (SimplexCategory.const n ⦋0⦌ 0) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [pointSection]
  · exact SSet.stdSimplex.ext₀

lemma along_endpoint (n : SimplexCategory) (i : Fin 2) :
    along K (endpoint n i) = fst K (simplex n) ≫ pathEndpoint K i := by
  rw [pathEndpoint, ← Category.assoc, projection_section, ← along_comp]
  exact congrArg (along K) (SimplexCategory.const_fac_thru_zero n ⦋1⦌ i)

lemma section_natural (u : L ⟶ K) :
    pointSection L ≫ u ▷ simplex ⦋0⦌ = u ≫ pointSection K := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [pointSection]
  · exact SSet.stdSimplex.ext₀

noncomputable def toPath (c : CobarCone f g K) : PathCone f g K where
  left := pointSection K ≫ c.left ⦋0⦌
  right := pointSection K ≫ c.right ⦋0⦌
  path := c.coord ⦋1⦌ (𝟙 _)
  path_left := by
    simp only [pathEndpoint, Category.assoc, c.coord_natural, Category.comp_id, c.coord_left]
  path_right := by
    simp only [pathEndpoint, Category.assoc, c.coord_natural, Category.comp_id, c.coord_right]

def fromPath (c : PathCone f g K) : CobarCone f g K where
  left n := fst K (simplex n) ≫ c.left
  right n := fst K (simplex n) ≫ c.right
  coord _ b := along K b ≫ c.path
  left_natural a := by simp only [whiskerLeft_fst_assoc]
  right_natural a := by simp only [whiskerLeft_fst_assoc]
  coord_natural a b := by rw [along_comp, Category.assoc]
  coord_left n := by rw [along_endpoint, Category.assoc, c.path_left, Category.assoc]
  coord_right n := by rw [along_endpoint, Category.assoc, c.path_right, Category.assoc]

lemma from_to (c : CobarCone f g K) : fromPath (toPath c) = c := by
  have hX (n : SimplexCategory) : (fromPath (toPath c)).left n = c.left n := by
    change fst K (simplex n) ≫ pointSection K ≫ c.left ⦋0⦌ = c.left n
    rw [← Category.assoc, projection_section, c.left_natural]
  have hY (n : SimplexCategory) : (fromPath (toPath c)).right n = c.right n := by
    change fst K (simplex n) ≫ pointSection K ≫ c.right ⦋0⦌ = c.right n
    rw [← Category.assoc, projection_section, c.right_natural]
  have hZ (n : SimplexCategory) (b : n ⟶ ⦋1⦌) :
      (fromPath (toPath c)).coord n b = c.coord n b := by
    change along K b ≫ c.coord ⦋1⦌ (𝟙 _) = c.coord n b
    rw [c.coord_natural, Category.comp_id]
  rcases c with ⟨l, r, z, hl, hr, hz, h0, h1⟩
  simp only [fromPath, toPath, CobarCone.mk.injEq]
  exact ⟨funext hX, funext hY, funext fun n => funext (hZ n)⟩

lemma to_from (c : PathCone f g K) : toPath (fromPath c) = c := by
  have h : along K (𝟙 ⦋1⦌) = 𝟙 _ := by
    change K ◁ SSet.stdSimplex.{0}.map (𝟙 ⦋1⦌) = _
    rw [CategoryTheory.Functor.map_id SSet.stdSimplex.{0}, whiskerLeft_id]
  cases c
  simp only [toPath, fromPath, PathCone.mk.injEq, ← Category.assoc,
    section_projection, h, Category.id_comp, and_self]

lemma toPath_natural (u : L ⟶ K) (c : CobarCone f g K) :
    toPath (c.precomp u) = (toPath c).precomp u := by
  simp only [toPath, CobarCone.precomp, PathCone.precomp, PathCone.mk.injEq]
  simp only [← Category.assoc, section_natural, and_self]

noncomputable def coneEquiv : CobarCone f g K ≃ PathCone f g K where
  toFun := toPath
  invFun := fromPath
  left_inv := from_to
  right_inv := to_from

end OMA.P_mo_228442

open OMA.S_mo_228442 OMA.P_mo_228442 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_228442.main := by
  intro X Y Z f g
  refine ⟨NatIso.ofComponents (fun _ => coneEquiv.toIso) ?_⟩
  intro m n a
  ext c
  exact toPath_natural (SSet.stdSimplex.map a.unop) c
