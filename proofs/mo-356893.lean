import OMAStatements.S_mo_356893

open OMA.S_mo_356893

namespace OMA.P_mo_356893

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite
open OMA.S_mo_356893

universe u

noncomputable section

abbrev Mn (n : ℕ) : Type u := ULift.{u} (Fin n → ℕ)

def L {m n : Γ.{u}} (g : m ⟶ n) : Mn.{u} m.down →* Mn.{u} n.down where
  toFun v := ⟨fun j => ∏ i, if g.hom.toFun (some i) = some j then v.down i else 1⟩
  map_one' := by
    apply ULift.ext; funext j
    simp
  map_mul' v w := by
    apply ULift.ext; funext j
    change (∏ i, if g.hom.toFun (some i) = some j then v.down i * w.down i else 1) =
      (∏ i, if g.hom.toFun (some i) = some j then v.down i else 1) *
      (∏ i, if g.hom.toFun (some i) = some j then w.down i else 1)
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    split_ifs <;> simp

lemma L_apply {m n : Γ.{u}} (g : m ⟶ n) (v : Mn.{u} m.down) (j : Fin n.down) :
    (L g v).down j = ∏ i, if g.hom.toFun (some i) = some j then v.down i else 1 := rfl

lemma L_id (n : Γ.{u}) : L (𝟙 n) = MonoidHom.id _ := by
  apply MonoidHom.ext; intro v; apply ULift.ext; funext j
  rw [L_apply]
  change (∏ i, if (some i : Option (Fin n.down)) = some j then v.down i else 1) = v.down j
  simp

lemma L_comp {a b c : Γ.{u}} (g : a ⟶ b) (g' : b ⟶ c) : L (g ≫ g') = (L g').comp (L g) := by
  apply MonoidHom.ext; intro v; apply ULift.ext; funext k
  rw [MonoidHom.comp_apply, L_apply, L_apply]
  have h1 : ∀ j : Fin b.down,
      (if g'.hom.toFun (some j) = some k then (L g v).down j else 1) =
      ∏ i, (if g'.hom.toFun (some j) = some k then
        (if g.hom.toFun (some i) = some j then v.down i else 1) else 1) := by
    intro j; rw [L_apply]; split_ifs <;> simp
  rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_comm]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have key : (g ≫ g').hom.toFun (some i) = g'.hom.toFun (g.hom.toFun (some i)) := rfl
  rw [key]
  have hp : g'.hom.toFun none = none := g'.hom.map_point
  rcases hgi : g.hom.toFun (some i) with _ | j0
  · simp [hp]
  · rw [Finset.prod_eq_single j0]
    · simp
    · intro j _ hj
      have : (some j0 : Option (Fin b.down)) ≠ some j := fun h => hj (Option.some_inj.mp h).symm
      simp [this]
    · simp

def W : Γ.{u} ⥤ SSet.{u} where
  obj n := nerve (SingleObj (Mn.{u} n.down))
  map g := nerveMap (SingleObj.mapHom _ _ (L g))
  map_id n := by rw [L_id]; rfl
  map_comp g g' := by rw [L_comp]; rfl

abbrev CA (n : ℕ) (d : ℕ) := ComposableArrows (SingleObj (Mn.{u} n)) d

def μ {M : Type u} [Monoid M] (x : (nerve (SingleObj M)) _⦋1⦌) : M :=
  ComposableArrows.map' (C := SingleObj M) (n := 1) x 0 1

lemma map_one_of_eq {M : Type u} [Monoid M] {n : ℕ} (F : ComposableArrows (SingleObj M) n)
    {p q : Fin (n + 1)} (h : p ⟶ q) (hpq : p = q) : (F.map h : M) = 1 := by
  subst hpq; rw [Subsingleton.elim h (𝟙 p), F.map_id]; rfl

lemma tri {M : Type u} [Monoid M] {Y : SSet.{u}} (P : Y ⟶ nerve (SingleObj M)) (σ : Y _⦋2⦌) :
    μ (P.app _ (Y.δ 1 σ)) = μ (P.app _ (Y.δ 0 σ)) * μ (P.app _ (Y.δ 2 σ)) := by
  rw [δ_naturality_apply, δ_naturality_apply, δ_naturality_apply]
  generalize P.app _ σ = s
  change ComposableArrows.map' (C := SingleObj M) (n := 2) s 0 2 =
    (ComposableArrows.map' (C := SingleObj M) (n := 2) s 0 1 ≫
      ComposableArrows.map' (C := SingleObj M) (n := 2) s 1 2 : M)
  exact ((show Fin (2+1) ⥤ SingleObj M from s).map_comp
    (homOfLE (by decide : (0 : Fin 3) ≤ 1)) (homOfLE (by decide : (1 : Fin 3) ≤ 2)))

lemma sq {M : Type u} [Monoid M] {X Y : SSet.{u}} (S : X ⊗ Y ⟶ nerve (SingleObj M))
    (x : X _⦋1⦌) (y : Y _⦋1⦌) :
    μ (S.app _ (X.σ 0 (X.δ 0 x), y)) * μ (S.app _ (x, Y.σ 0 (Y.δ 1 y))) =
    μ (S.app _ (x, Y.σ 0 (Y.δ 0 y))) * μ (S.app _ (X.σ 0 (X.δ 1 x), y)) := by
  have hU := tri S ((X.σ 1 x, Y.σ 0 y) : (X ⊗ Y) _⦋2⦌)
  have hL := tri S ((X.σ 0 x, Y.σ 1 y) : (X ⊗ Y) _⦋2⦌)
  have a1 : X.δ 0 (X.σ 1 x) = X.σ 0 (X.δ 0 x) :=
    SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) x
  have a2 : Y.δ 0 (Y.σ 0 y) = y := SSet.δ_comp_σ_self_apply (i := 0) y
  have a3 : X.δ 1 (X.σ 1 x) = x := SSet.δ_comp_σ_self_apply (i := 1) x
  have a4 : Y.δ 1 (Y.σ 0 y) = y := SSet.δ_comp_σ_succ_apply (i := 0) y
  have a5 : X.δ 2 (X.σ 1 x) = x := SSet.δ_comp_σ_succ_apply (i := 1) x
  have a6 : Y.δ 2 (Y.σ 0 y) = Y.σ 0 (Y.δ 1 y) :=
    SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) y
  have b1 : X.δ 0 (X.σ 0 x) = x := SSet.δ_comp_σ_self_apply (i := 0) x
  have b2 : Y.δ 0 (Y.σ 1 y) = Y.σ 0 (Y.δ 0 y) :=
    SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) y
  have b3 : X.δ 1 (X.σ 0 x) = x := SSet.δ_comp_σ_succ_apply (i := 0) x
  have b4 : Y.δ 1 (Y.σ 1 y) = y := SSet.δ_comp_σ_self_apply (i := 1) y
  have b5 : X.δ 2 (X.σ 0 x) = X.σ 0 (X.δ 1 x) :=
    SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) x
  have b6 : Y.δ 2 (Y.σ 1 y) = y := SSet.δ_comp_σ_succ_apply (i := 1) y
  change μ (S.app _ (X.δ 1 (X.σ 1 x), Y.δ 1 (Y.σ 0 y))) =
    μ (S.app _ (X.δ 0 (X.σ 1 x), Y.δ 0 (Y.σ 0 y))) *
      μ (S.app _ (X.δ 2 (X.σ 1 x), Y.δ 2 (Y.σ 0 y))) at hU
  change μ (S.app _ (X.δ 1 (X.σ 0 x), Y.δ 1 (Y.σ 1 y))) =
    μ (S.app _ (X.δ 0 (X.σ 0 x), Y.δ 0 (Y.σ 1 y))) *
      μ (S.app _ (X.δ 2 (X.σ 0 x), Y.δ 2 (Y.σ 1 y))) at hL
  rw [a1, a2, a3, a4, a5, a6] at hU
  rw [b1, b2, b3, b4, b5, b6] at hL
  rw [← hU, hL]

lemma sq' {M : Type u} [Monoid M] {X Y : SSet.{u}} (S : X ⊗ Y ⟶ nerve (SingleObj M))
    (x : X _⦋1⦌) (y : Y _⦋1⦌) {a b c d : M}
    (ha : μ (S.app _ (X.σ 0 (X.δ 0 x), y)) = a) (hb : μ (S.app _ (x, Y.σ 0 (Y.δ 1 y))) = b)
    (hc : μ (S.app _ (x, Y.σ 0 (Y.δ 0 y))) = c) (hd : μ (S.app _ (X.σ 0 (X.δ 1 x), y)) = d) :
    a * b = c * d := by
  subst ha hb hc hd; exact sq S x y

lemma nat_apply {X Y : SSet.{u}} (f : X ⟶ Y) {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m')
    (x : X.obj m) : f.app m' (X.map θ x) = Y.map θ (f.app m x) := by
  change (X.map θ ≫ f.app m') x = (f.app m ≫ Y.map θ) x
  exact ConcreteCategory.congr_hom (f.naturality θ) x

lemma app_eq {X Y : SSet.{u}} {f g : X ⟶ Y} (h : f = g) {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    f.app m x = g.app m x := by rw [h]

/-! The Segal maps are isomorphisms. -/

def cf {k : ℕ} {m : SimplexCategoryᵒᵖ} (x : (W.{u}.obj (ar k)).obj m) :
    Fin (m.unop.len + 1) ⥤ SingleObj (Mn.{u} k) := x

def Rfun (n : ℕ) (m : SimplexCategoryᵒᵖ) (x : (∏ᶜ fun _ : Fin n ↦ W.{u}.obj (ar 1)).obj m) :
    CA.{u} n m.unop.len where
  obj _ := SingleObj.star _
  map {a b} h := (⟨fun l => ((cf ((Pi.π (fun _ : Fin n ↦ W.{u}.obj (ar 1)) l).app m x)).map h).down 0⟩ : Mn.{u} n)
  map_id a := by
    apply ULift.ext; funext l
    change ((cf ((Pi.π (fun _ : Fin n ↦ W.{u}.obj (ar 1)) l).app m x)).map (𝟙 a)).down 0 = 1
    rw [CategoryTheory.Functor.map_id]; rfl
  map_comp {a b c} h h' := by
    apply ULift.ext; funext l
    change ((cf ((Pi.π (fun _ : Fin n ↦ W.{u}.obj (ar 1)) l).app m x)).map (h ≫ h')).down 0 = _
    rw [CategoryTheory.Functor.map_comp]; rfl

def R (n : ℕ) : (∏ᶜ fun _ : Fin n ↦ W.{u}.obj (ar 1)) ⟶ W.obj (ar n) where
  app m := ↾fun x => (Rfun n m x : (W.{u}.obj (ar n)).obj m)
  naturality m m' θ := by
    ext x
    change Rfun n m' ((∏ᶜ fun _ : Fin n ↦ W.{u}.obj (ar 1)).map θ x) =
      (W.{u}.obj (ar n)).map θ (Rfun n m x)
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun a b h => ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    apply ULift.ext; funext l
    change ((cf ((Pi.π (fun _ : Fin n ↦ W.{u}.obj (ar 1)) l).app m'
        ((∏ᶜ fun _ : Fin n ↦ W.{u}.obj (ar 1)).map θ x))).map h).down 0 = _
    rw [nat_apply]
    rfl

lemma pi_apply {n : ℕ} {X : SSet.{u}} (g : Fin n → (X ⟶ W.{u}.obj (ar 1))) (l : Fin n)
    {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    (Pi.π (fun _ : Fin n ↦ W.{u}.obj (ar 1)) l).app m ((Pi.lift g).app m x) = (g l).app m x :=
  app_eq (Pi.lift_π g l) x

lemma L_proj (n : ℕ) (l : Fin n) (v : Mn.{u} n) :
    (L (proj.{u} n l) (show Mn.{u} (ar.{u} n).down from v)).down (0 : Fin 1) = v.down l := by
  change (∏ i : Fin n, if (if (some i : Option (Fin n)) = some l then some (0 : Fin 1) else none) =
    some 0 then v.down i else 1) = v.down l
  rw [Finset.prod_eq_single l]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma sR (n : ℕ) : Pi.lift (fun i : Fin n ↦ W.{u}.map (proj n i)) ≫ R n = 𝟙 _ := by
  ext m x
  change Rfun n m ((Pi.lift (fun i : Fin n ↦ W.{u}.map (proj n i))).app m x) = x
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun a b h => ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply ULift.ext; funext l
  change ((cf ((Pi.π (fun _ : Fin n ↦ W.{u}.obj (ar 1)) l).app m
        ((Pi.lift (fun i : Fin n ↦ W.{u}.map (proj n i))).app m x))).map h).down 0 = _
  rw [pi_apply]
  exact L_proj n l _

lemma rS (n : ℕ) : R n ≫ Pi.lift (fun i : Fin n ↦ W.{u}.map (proj n i)) = 𝟙 _ := by
  refine Pi.hom_ext _ _ (fun l => ?_)
  rw [Category.assoc, Pi.lift_π, Category.id_comp]
  ext m x
  change (W.{u}.map (proj n l)).app m (Rfun n m x) =
    (Pi.π (fun _ : Fin n ↦ W.{u}.obj (ar 1)) l).app m x
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun a b h => ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply ULift.ext; funext j
  have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rw [hj]
  exact L_proj n l _

lemma same_refl {K X : SSet.{u}} (g : K ⟶ X) : same g g :=
  ⟨fst _ _ ≫ g, by simp, by simp⟩

lemma symmW : symmetricMonoidal W.{u} := by
  refine ⟨fun n => (inferInstance : Quasicategory (nerve _)), fun n => ?_⟩
  dsimp only
  refine ⟨R n, ?_, ?_⟩
  · rw [sR n]; exact same_refl _
  · rw [rS n]; exact same_refl _

/-! The trivial algebra. -/

def vtx (n : Γ.{u}) : (W.{u}.obj n) _⦋0⦌ :=
  ComposableArrows.mk₀ (C := SingleObj (Mn.{u} n.down)) (SingleObj.star _)

def A0 (X : SSet.{u}) : Family W.{u} X := fun n => SSet.const (vtx n)

lemma alg0 (X : SSet.{u}) : algebras W.{u} (A0 X) := by
  refine ⟨fun m n f => ?_, fun m n f _ k => ⟨SSet.const (vtx n), rfl⟩⟩
  simp only [A0, SSet.const_comp, SSet.comp_const]
  congr 1
  exact ComposableArrows.ext₀ rfl

lemma und0 (X : SSet.{u}) : underlying W.{u} (A0 X) = SSet.const (vtx (ar 1)) := by
  simp [underlying, A0]

lemma μ_const {X : SSet.{u}} (n : Γ.{u}) (y : X _⦋1⦌) :
    μ ((SSet.const (vtx.{u} n)).app (op ⦋1⦌) y) = 1 :=
  rfl

def bang : ar.{u} 0 ⟶ ar 1 := InducedCategory.homMk ⟨fun _ => none, rfl⟩

lemma μ_bang (x : (W.{u}.obj (ar 0)) _⦋1⦌) : μ ((W.{u}.map bang).app _ x) = 1 := by
  change L bang (μ x) = 1
  apply ULift.ext; funext j
  rw [L_apply]
  rfl

def a0 : Over (ar.{u} 1) := (Over.map bang).obj (Over.mk (𝟙 (ar 0)))
def b0 : Over (ar.{u} 1) := Over.mk (𝟙 (ar 1))
def e0 : a0.{u} ⟶ b0 := Over.homMk bang (by simp [a0, b0])

def zz : Mn.{u} 1 := ⟨fun _ => 0⟩

def e1 : (W.{u}.obj (ar 1)) _⦋1⦌ :=
  ComposableArrows.mk₁ (C := SingleObj (Mn.{u} 1)) (X₀ := SingleObj.star _) (X₁ := SingleObj.star _)
    (zz : Mn.{u} 1)

def fK : (Δ[0] ⊗ Δ[1] : SSet.{u}) ⟶ W.{u}.obj (ar 1) := snd _ _ ≫ yonedaEquiv.symm e1

def ι1 : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _)

def kk : (Δ[0] ⊗ Δ[1] : SSet.{u}) _⦋1⦌ := (stdSimplex.const 0 0 _, ι1)

lemma μ_f : μ (fK.{u}.app _ kk) = zz := rfl

lemma fin2 : ∀ a b j : Fin 2, a ≠ j → b ≠ j → a = b := by decide

abbrev JJ : (Δ[0] ⊗ Δ[1] : SSet.{u}).Subcomplex := (Δ[0].skeleton 0).unionProd ∂Δ[1]

lemma hf0 : JJ.{u}.ι ≫ fK.{u} = SSet.const (vtx (ar 1)) := by
  ext m x
  obtain ⟨⟨p, t⟩, hx⟩ := x
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  rcases hx with ⟨-, ht⟩ | ⟨hp, -⟩
  · rw [mem_boundary_iff_notMem_range] at ht
    obtain ⟨j, hj⟩ := ht
    change (nerve _).map (stdSimplex.objEquiv t).op e1 = (nerve _).map _ (vtx (ar 1))
    refine ComposableArrows.ext (fun _ => rfl) (fun i hi => ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    have hi' : i < d := hi
    have hti : t ⟨i, by omega⟩ = t ⟨i + 1, by omega⟩ :=
      fin2 _ _ j (fun h => hj ⟨_, h⟩) (fun h => hj ⟨_, h⟩)
    change _ = (1 : Mn.{u} 1)
    exact map_one_of_eq (n := 1) e1
      ((SimplexCategory.toCat.map (stdSimplex.objEquiv t).op.unop).toFunctor.map
        (homOfLE (Fin.mk_le_mk.2 (Nat.le_succ i)) :
          (⟨i, by omega⟩ : Fin (d + 1)) ⟶ ⟨i + 1, by omega⟩)) hti
  · simp [SSet.skeleton_zero] at hp

lemma memJ (i : Fin (0 + 2)) :
    (Δ[0] ⊗ Δ[1] : SSet.{u}).σ 0 ((Δ[0] ⊗ Δ[1] : SSet.{u}).δ i kk) ∈ JJ.{u}.obj (op ⦋1⦌) := by
  exact Or.inl ⟨trivial,
    (boundary 1).map (SimplexCategory.σ 0).op (by rw [boundary_obj_eq_univ 0 1]; trivial)⟩

theorem final : type_of% @OMA.S_mo_356893.main.{u} := by
  intro hall
  have h := hall W.{u} symmW Δ[0] (A0 _) (alg0 _) fK (by rw [und0]; exact hf0)
  obtain ⟨B, hB, hBA, H, h0, h1, hJ⟩ := h
  rw [und0, SSet.comp_const] at hJ
  -- the H square
  have hH : ∀ i : Fin (0 + 2),
      μ (H.app _ ((Δ[0] ⊗ Δ[1] : SSet.{u}).σ 0 ((Δ[0] ⊗ Δ[1] : SSet.{u}).δ i kk), ι1)) = 1 := by
    intro i
    have := app_eq hJ ((⟨_, memJ i⟩, ι1) : ((JJ.{u} : SSet.{u}) ⊗ Δ[1]).obj (op ⦋1⦌))
    exact (congrArg μ this).trans (μ_const _ _)
  have e0' : ι₀.app _ kk = (kk, (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 1 ι1)) :=
    Prod.ext rfl (by ext i; fin_cases i <;> rfl)
  have e1' : ι₁.app _ kk = (kk, (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 0 ι1)) :=
    Prod.ext rfl (by ext i; fin_cases i <;> rfl)
  have hf' : μ (H.app _ (kk, (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 1 ι1))) = zz := by
    rw [← e0']; exact (congrArg μ (app_eq h0 kk)).trans μ_f
  have hu' : μ (H.app _ (kk, (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 0 ι1))) =
      μ ((underlying W B).app _ kk) := by
    rw [← e1']; exact congrArg μ (app_eq h1 kk)
  have sqH := sq' H kk ι1 (hH 0) hf' hu' (hH 1)
  -- the B square
  let y : (nerve (Over (ar.{u} 1))) _⦋1⦌ := ComposableArrows.mk₁ e0
  have hB0 : ∀ i : Fin (0 + 2),
      μ ((B (ar 1)).app _ ((Δ[0] ⊗ Δ[1] : SSet.{u}).σ 0 ((Δ[0] ⊗ Δ[1] : SSet.{u}).δ i kk), y)) = 1 := by
    intro i
    have := app_eq (hBA (ar 1))
      ((⟨_, memJ i⟩, y) : ((JJ.{u} : SSet.{u}) ⊗ nerve (Over (ar.{u} 1))).obj (op ⦋1⦌))
    exact (congrArg μ this).trans (μ_const _ _)
  have hw : (nerveMap (Over.map bang)).app _ ((nerve (Over (ar.{u} 0))).σ 0
      (ComposableArrows.mk₀ (Over.mk (𝟙 (ar 0))))) =
      (nerve (Over (ar.{u} 1))).σ 0 ((nerve (Over (ar.{u} 1))).δ 1 y) := by
    refine (σ_naturality_apply (nerveMap (Over.map bang)) 0
      (ComposableArrows.mk₀ (Over.mk (𝟙 (ar.{u} 0))))).trans ?_
    congr 1
    exact ComposableArrows.ext₀ rfl
  have hBb : μ ((B (ar 1)).app _ (kk, (nerve (Over (ar.{u} 1))).σ 0
      ((nerve (Over (ar.{u} 1))).δ 1 y))) = 1 := by
    rw [← hw]
    have := app_eq (hB.1 (ar 0) (ar 1) bang)
      ((kk, (nerve (Over (ar.{u} 0))).σ 0 (ComposableArrows.mk₀ (Over.mk (𝟙 (ar 0))))) :
        ((Δ[0] ⊗ Δ[1] : SSet.{u}) ⊗ nerve (Over (ar.{u} 0))).obj (op ⦋1⦌))
    exact (congrArg μ this).symm.trans (μ_bang _)
  have hc : (SSet.const (nerveEquiv.symm (Over.mk (𝟙 (ar.{u} 1))))).app (op ⦋1⦌) kk =
      (nerve (Over (ar.{u} 1))).σ 0 ((nerve (Over (ar.{u} 1))).δ 0 y) := by
    have : (nerve (Over (ar.{u} 1))).δ 0 y = ComposableArrows.mk₀ (Over.mk (𝟙 (ar.{u} 1))) :=
      ComposableArrows.ext₀ rfl
    rw [this]
    exact congrArg (fun θ : op ⦋0⦌ ⟶ op ⦋1⦌ => (nerve (Over (ar.{u} 1))).map θ
      (ComposableArrows.mk₀ (Over.mk (𝟙 (ar.{u} 1))) : (nerve (Over (ar.{u} 1))).obj (op ⦋0⦌)))
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  have hBu : μ ((underlying W B).app _ kk) =
      μ ((B (ar 1)).app _ (kk, (nerve (Over (ar.{u} 1))).σ 0
        ((nerve (Over (ar.{u} 1))).δ 0 y))) := by
    rw [← hc]; rfl
  have sqB := sq' (B (ar 1)) kk y (hB0 0) hBb hBu.symm (hB0 1)
  have hz := (one_mul zz.{u}).symm.trans (sqH.trans (mul_one _))
  have hu := (one_mul (1 : Mn.{u} 1)).symm.trans (sqB.trans (mul_one _))
  have h01 := congrArg (fun v : Mn.{u} 1 => v.down 0) (hz.trans hu.symm)
  exact absurd h01 (by simp [zz])

end

end OMA.P_mo_356893

theorem OMA.solution : type_of% @OMA.S_mo_356893.main := OMA.P_mo_356893.final
