import OMAStatements.S_mo_499466

open OMA.S_mo_499466
open CategoryTheory Opposite

namespace OMA.P_mo_499466

abbrev D := SimplexCategory.Truncated 1
abbrev P := Dᵒᵖ ⥤ Type

lemma obj_cases (a : D) : a = pt ∨ a = seg := by
  rcases a with ⟨⟨n⟩, hn⟩
  change n ≤ 1 at hn
  interval_cases n
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma pp (f : pt ⟶ pt) : f = 𝟙 pt := by
  apply SimplexCategory.Truncated.Hom.ext
  apply OrderHom.ext
  funext i
  exact Subsingleton.elim (α := Fin 1) _ _

lemma ep (f : seg ⟶ pt) : f = ε := by
  apply SimplexCategory.Truncated.Hom.ext
  apply OrderHom.ext
  funext i
  exact Subsingleton.elim (α := Fin 1) _ _

lemma pe (f : pt ⟶ seg) : f = s ∨ f = t := by
  generalize h : f.hom.toOrderHom 0 = i
  fin_cases i
  · left
    apply SimplexCategory.Truncated.Hom.ext
    apply OrderHom.ext
    funext j
    fin_cases j
    exact h
  · right
    apply SimplexCategory.Truncated.Hom.ext
    apply OrderHom.ext
    funext j
    fin_cases j
    exact h

lemma ee (f : seg ⟶ seg) : f = 𝟙 seg ∨ f = ε ≫ s ∨ f = ε ≫ t := by
  rcases SimplexCategory.eq_of_one_to_one f.hom with ⟨i, hi⟩ | hi
  · fin_cases i
    · right; left
      apply ObjectProperty.hom_ext
      rw [hi]
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext j
      fin_cases j <;> rfl
    · right; right
      apply ObjectProperty.hom_ext
      rw [hi]
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext j
      fin_cases j <;> rfl
  · exact Or.inl (ObjectProperty.hom_ext _ hi)

def F : P ⥤ RGraph where
  obj := toRGraph
  map α := ⟨α.app (op pt), α.app (op seg),
    fun e => (α.naturality_apply s.op e).symm,
    fun e => (α.naturality_apply t.op e).symm,
    fun v => α.naturality_apply ε.op v⟩
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def preimageApp {X Y : P} (h : F.obj X ⟶ F.obj Y) (a : D) :
    X.obj (op a) ⟶ Y.obj (op a) := by
  classical
  exact if ha : a = pt then ha.symm ▸ @TypeCat.ofHom (X.obj (op pt)) (Y.obj (op pt)) h.fV else
    (Or.resolve_left (obj_cases a) ha).symm ▸ @TypeCat.ofHom (X.obj (op seg)) (Y.obj (op seg)) h.fE

lemma app_pt {X Y : P} (h : F.obj X ⟶ F.obj Y) :
    preimageApp h pt = @TypeCat.ofHom (X.obj (op pt)) (Y.obj (op pt)) h.fV := by simp [preimageApp] <;> rfl

lemma seg_ne_pt : seg ≠ pt := by
  intro h
  have := congrArg (fun a : D => a.obj.len) h
  contradiction

lemma app_seg {X Y : P} (h : F.obj X ⟶ F.obj Y) :
    preimageApp h seg = @TypeCat.ofHom (X.obj (op seg)) (Y.obj (op seg)) h.fE := by simp [preimageApp, seg_ne_pt] <;> rfl

lemma nat_s {X Y : P} (h : F.obj X ⟶ F.obj Y) :
    X.map s.op ≫ @TypeCat.ofHom (X.obj (op pt)) (Y.obj (op pt)) h.fV = @TypeCat.ofHom (X.obj (op seg)) (Y.obj (op seg)) h.fE ≫ Y.map s.op := by
  ext e
  exact (h.src_comm e).symm

lemma nat_t {X Y : P} (h : F.obj X ⟶ F.obj Y) :
    X.map t.op ≫ @TypeCat.ofHom (X.obj (op pt)) (Y.obj (op pt)) h.fV = @TypeCat.ofHom (X.obj (op seg)) (Y.obj (op seg)) h.fE ≫ Y.map t.op := by
  ext e
  exact (h.tgt_comm e).symm

lemma nat_ε {X Y : P} (h : F.obj X ⟶ F.obj Y) :
    X.map ε.op ≫ @TypeCat.ofHom (X.obj (op seg)) (Y.obj (op seg)) h.fE = @TypeCat.ofHom (X.obj (op pt)) (Y.obj (op pt)) h.fV ≫ Y.map ε.op := by
  ext v
  exact h.refl_comm v

noncomputable def preimage {X Y : P} (h : F.obj X ⟶ F.obj Y) : X ⟶ Y where
  app a := preimageApp h (unop a)
  naturality a b f := by
    have aux : ∀ (a b : D) (f : b ⟶ a),
        X.map f.op ≫ preimageApp h b = preimageApp h a ≫ Y.map f.op := by
      intro a b f
      rcases obj_cases a with rfl|rfl <;> rcases obj_cases b with rfl|rfl
      · rw [pp f]; rw [op_id, X.map_id, Y.map_id, Category.id_comp, Category.comp_id]
      · rw [ep f]; rw [app_seg, app_pt]; exact nat_ε h
      · rcases pe f with rfl|rfl
        · rw [app_seg, app_pt]; exact nat_s h
        · rw [app_seg, app_pt]; exact nat_t h
      · rcases ee f with rfl|rfl|rfl
        · rw [op_id, X.map_id, Y.map_id, Category.id_comp, Category.comp_id]
        · simp only [app_seg, op_comp, Functor.map_comp]
          rw [Category.assoc, nat_ε h, ← Category.assoc, nat_s h, Category.assoc]
        · simp only [app_seg, op_comp, Functor.map_comp]
          rw [Category.assoc, nat_ε h, ← Category.assoc, nat_t h, Category.assoc]
    exact aux (unop a) (unop b) f.unop

def graphObj (G : RGraph) (a : D) : Type :=
  match a.obj.len with
  | 0 => G.V
  | _ + 1 => G.E

def graphMap (G : RGraph) {a b : D} (f : a ⟶ b) : graphObj G b → graphObj G a :=
  match a, b, f with
  | ⟨⟨0⟩, _⟩, ⟨⟨0⟩, _⟩, _ => id
  | ⟨⟨0⟩, _⟩, ⟨⟨_n+1⟩, _⟩, f => if f.hom.toOrderHom 0 = 0 then G.src else G.tgt
  | ⟨⟨_n+1⟩, _⟩, ⟨⟨0⟩, _⟩, _ => G.refl
  | ⟨⟨_n+1⟩, _⟩, ⟨⟨_m+1⟩, _⟩, f =>
    if f.hom.toOrderHom 0 = f.hom.toOrderHom 1 then
      if f.hom.toOrderHom 0 = 0 then G.refl ∘ G.src else G.refl ∘ G.tgt
    else id

def fromGraph (G : RGraph) : P where
  obj a := graphObj G (unop a)
  map f := TypeCat.ofHom (graphMap G f.unop)
  map_id a := by
    have aux : ∀ a : D, graphMap G (𝟙 a) = id := by
      intro a
      rcases obj_cases a with rfl|rfl <;> rfl
    exact congrArg TypeCat.ofHom (aux (unop a))
  map_comp {a b c} f g := by
    have aux : ∀ (a b c : D) (f : a ⟶ b) (g : b ⟶ c),
        graphMap G (f ≫ g) = graphMap G f ∘ graphMap G g := by
      intro a b c f g
      rcases obj_cases a with rfl|rfl <;> rcases obj_cases b with rfl|rfl <;>
        rcases obj_cases c with rfl|rfl
      all_goals first | rw [pp f] | rw [ep f] | (rcases pe f with rfl | rfl) | (rcases ee f with rfl | rfl | rfl)
      all_goals first | rw [pp g] | rw [ep g] | (rcases pe g with rfl | rfl) | (rcases ee g with rfl | rfl | rfl)
      all_goals funext x
      all_goals first | rfl | exact (G.src_refl _).symm | exact (G.tgt_refl _).symm |
        simp (disch := decide) only [graphMap, graphObj, pt, seg, if_pos, if_neg, Function.comp_apply, id_eq, G.src_refl, G.tgt_refl]
      all_goals
        first | change G.V at x | change G.E at x
        simp only [Function.comp_apply, G.src_refl, G.tgt_refl]
    exact congrArg TypeCat.ofHom (aux _ _ _ g.unop f.unop)

lemma rg_ext {G H : RGraph} (f g : RGraph.Hom G H)
    (hv : f.fV = g.fV) (he : f.fE = g.fE) : f = g := by
  cases f
  cases g
  cases hv
  cases he
  rfl

end OMA.P_mo_499466

open OMA.P_mo_499466

theorem OMA.solution : type_of% @OMA.S_mo_499466.main := by
  refine ⟨pp _, pp _, ?_, ?_, F, ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩, fun _ => rfl⟩
  · intro h
    have h' := congrArg (fun f : seg ⟶ seg => f.hom.toOrderHom 1) h
    exact (by decide : (0 : Fin 2) ≠ 1) h'
  · intro h
    have h' := congrArg (fun f : seg ⟶ seg => f.hom.toOrderHom 0) h
    exact (by decide : (1 : Fin 2) ≠ 0) h'
  · intro X Y α β h
    apply NatTrans.ext
    funext a
    rcases obj_cases (unop a) with ha|ha
    · have : a = op pt := by rw [← ha]
      subst a
      exact congrArg (fun k => TypeCat.ofHom k.fV) h
    · have : a = op seg := by rw [← ha]
      subst a
      exact congrArg (fun k => TypeCat.ofHom k.fE) h
  · intro X Y h
    refine ⟨preimage h, ?_⟩
    have hv : (F.map (preimage h)).fV = h.fV := by
      change (preimageApp h pt : _ → _) = _
      rw [app_pt]
      rfl
    have he : (F.map (preimage h)).fE = h.fE := by
      change (preimageApp h seg : _ → _) = _
      rw [app_seg]
      rfl
    exact rg_ext _ _ hv he
  · intro G
    refine ⟨fromGraph G, ?_⟩
    have h : F.obj (fromGraph G) = G := by cases G; rfl
    exact ⟨eqToIso h⟩
