import OMAStatements.S_mo_270440
import Mathlib

open OMA.S_mo_270440

namespace OMA.P_mo_270440

theorem sm_ext {m n : Nat} {f g : SimplexMap m n} (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  obtain ⟨f1, f2⟩ := f
  obtain ⟨g1, g2⟩ := g
  have : f1 = g1 := funext h
  subst this
  rfl

theorem ssm_ext {X Y : SimpSet} {f g : SimpSetMap X Y} (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  obtain ⟨fa, fn⟩ := f
  obtain ⟨ga, gn⟩ := g
  have : fa = ga := funext (fun n => funext (fun x => h n x))
  subst this
  rfl

theorem fin1_eq (a b : Fin (0 + 1)) : a = b :=
  Fin.ext (by have := a.isLt; have := b.isLt; omega)

theorem map_comp_app (D : CosimpSimpSet) {a b c : Nat} (g : SimplexMap b c) (f : SimplexMap a b)
    (k : Nat) (u : (D.obj a).level k) :
    (D.map (SimplexMap.comp g f)).app k u = (D.map g).app k ((D.map f).app k u) :=
  congrFun (congrFun (congrArg SimpSetMap.app (D.map_comp g f)) k) u

theorem map_id_app (D : CosimpSimpSet) (n k : Nat) (u : (D.obj n).level k) :
    (D.map (SimplexMap.id n)).app k u = u :=
  congrFun (congrFun (congrArg SimpSetMap.app (D.map_id n)) k) u

def s10 : SimplexMap 1 0 := ⟨fun _ => ⟨0, Nat.zero_lt_succ 0⟩, fun _ _ _ => Nat.le_refl 0⟩

theorem s10_d (f : SimplexMap 0 1) : SimplexMap.comp s10 f = SimplexMap.id 0 :=
  sm_ext (fun _ => fin1_eq _ _)

theorem retr (D : CosimpSimpSet) (f : SimplexMap 0 1) (k : Nat) (x : (D.obj 0).level k) :
    (D.map s10).app k ((D.map f).app k x) = x := by
  rw [← map_comp_app, s10_d, map_id_app]

theorem part1 (D : CosimpSimpSet) : IsUnaugmentable D ↔ EmptyEqualizer D := by
  constructor
  · intro h k x hx
    have := h k (Sum.inl x) (Sum.inr x) hx
    cases this
  · intro h k u v huv
    rcases u with x | x <;> rcases v with y | y <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at huv <;>
      have hh := congrArg ((D.map s10).app k) huv <;>
      rw [retr, retr] at hh <;> subst hh <;>
      first | rfl | exact absurd huv (h k _) | exact absurd huv.symm (h k _)

/-! co-Yoneda for representables -/

def eTo (D : CosimpSimpSet) (n : Nat) : SimpSetMap (Realize (stdSimplex n) D) (D.obj n) where
  app k := Quot.lift (fun g => (D.map g.2.1).app k g.2.2) (fun _ _ h => by
    cases h with
    | step α x u => exact map_comp_app D x α k u)
  nat β q := by
    induction q using Quot.ind with
    | _ g => exact (D.map g.2.1).nat β g.2.2

def eInv (D : CosimpSimpSet) (n : Nat) : SimpSetMap (D.obj n) (Realize (stdSimplex n) D) where
  app k u := Quot.mk (RealizeRel (stdSimplex n) D k) ⟨n, (SimplexMap.id n, u)⟩
  nat _ _ := rfl

def eIso (D : CosimpSimpSet) (n : Nat) : SimpSetIso (Realize (stdSimplex n) D) (D.obj n) where
  toFun := eTo D n
  invFun := eInv D n
  left_inv := by
    apply ssm_ext
    intro k q
    obtain ⟨⟨m, σ, u⟩, rfl⟩ := Quot.exists_rep q
    exact (Quot.sound (RealizeRel.step (X := stdSimplex n) (D := D) (k := k) σ (SimplexMap.id n) u)).symm
  right_inv := by
    apply ssm_ext
    intro k u
    exact map_id_app D n k u

theorem eNatL (D : CosimpSimpSet) {m n : Nat} (α : SimplexMap m n) :
    SimpSetMap.comp (eTo D n) (realizeMapLeft (stdSimplexMap α) D) =
      SimpSetMap.comp (D.map α) (eTo D m) := by
  apply ssm_ext
  intro k q
  obtain ⟨⟨p, σ, u⟩, rfl⟩ := Quot.exists_rep q
  exact map_comp_app D α σ k u

theorem eNatR {A B : CosimpSimpSet} (g : CosimpSimpMap A B) (n : Nat) :
    SimpSetMap.comp (eTo B n) (realizeMapRight (stdSimplex n) g) =
      SimpSetMap.comp (g.app n) (eTo A n) := by
  apply ssm_ext
  intro k q
  obtain ⟨⟨p, σ, u⟩, rfl⟩ := Quot.exists_rep q
  exact (congrFun (congrFun (congrArg SimpSetMap.app (g.nat σ)) k) u).symm

theorem eL_app (D : CosimpSimpSet) {m n : Nat} (α : SimplexMap m n) (k : Nat)
    (q : (Realize (stdSimplex m) D).level k) :
    (eTo D n).app k ((realizeMapLeft (stdSimplexMap α) D).app k q) =
      (D.map α).app k ((eTo D m).app k q) :=
  congrFun (congrFun (congrArg SimpSetMap.app (eNatL D α)) k) q

theorem real_step' (X : SimpSet) (D : CosimpSimpSet) (k : Nat) {m n : Nat} (α : SimplexMap m n)
    (x : X.level n) (y : X.level m) (hy : X.reindex α x = y) (u : (D.obj m).level k) :
    (Quot.mk (RealizeRel X D k) ⟨m, (y, u)⟩ : Quot (RealizeRel X D k)) =
      Quot.mk (RealizeRel X D k) ⟨n, (x, (D.map α).app k u)⟩ := by
  subst hy
  exact Quot.sound (RealizeRel.step α x u)

/-! image factorization -/

theorem sm_inj {r n : Nat} {ι : SimplexMap r n} (h : ι.IsStrictMono) {a b : Fin (r + 1)}
    (e : ι.toFun a = ι.toFun b) : a = b := by
  rcases lt_trichotomy a.val b.val with hab | hab | hab
  · have := h a b hab
    rw [e] at this
    exact absurd this (lt_irrefl _)
  · exact Fin.ext hab
  · have := h b a hab
    rw [e] at this
    exact absurd this (lt_irrefl _)

noncomputable def liftThrough {m r n : Nat} (ι : SimplexMap r n) (hι : ι.IsStrictMono)
    (F : SimplexMap m n) (hF : ∀ i, ∃ j, ι.toFun j = F.toFun i) : SimplexMap m r where
  toFun i := Classical.choose (hF i)
  mono i j h := by
    show (Classical.choose (hF i)).val ≤ (Classical.choose (hF j)).val
    by_contra hc
    have h1 := hι _ _ (Nat.lt_of_not_le hc)
    rw [Classical.choose_spec (hF i), Classical.choose_spec (hF j)] at h1
    have := F.mono i j h
    omega

theorem liftThrough_spec {m r n : Nat} (ι : SimplexMap r n) (hι : ι.IsStrictMono)
    (F : SimplexMap m n) (hF : ∀ i, ∃ j, ι.toFun j = F.toFun i) (i : Fin (m + 1)) :
    ι.toFun ((liftThrough ι hι F hF).toFun i) = F.toFun i :=
  Classical.choose_spec (hF i)

noncomputable def imgS {m n : Nat} (F : SimplexMap m n) : Finset (Fin (n + 1)) :=
  Finset.univ.image F.toFun

noncomputable def sdim {m n : Nat} (F : SimplexMap m n) : Nat := (imgS F).card - 1

theorem imgS_card {m n : Nat} (F : SimplexMap m n) : (imgS F).card = sdim F + 1 := by
  have : 0 < (imgS F).card :=
    Finset.card_pos.mpr ⟨F.toFun 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  unfold sdim
  omega

noncomputable def rho {m n : Nat} (F : SimplexMap m n) : SimplexMap (sdim F) n where
  toFun i := (imgS F).orderEmbOfFin (imgS_card F) i
  mono i j h := ((imgS F).orderEmbOfFin (imgS_card F)).monotone (show i ≤ j from h)

theorem rho_strict {m n : Nat} (F : SimplexMap m n) : (rho F).IsStrictMono :=
  fun i j h => ((imgS F).orderEmbOfFin (imgS_card F)).strictMono (show i < j from h)

theorem rho_hit {m n : Nat} (F : SimplexMap m n) (i : Fin (m + 1)) :
    ∃ j, (rho F).toFun j = F.toFun i := by
  have hm : F.toFun i ∈ Set.range ((imgS F).orderEmbOfFin (imgS_card F)) := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  obtain ⟨j, hj⟩ := hm
  exact ⟨j, hj⟩

theorem rho_from {m n : Nat} (F : SimplexMap m n) (j : Fin (sdim F + 1)) :
    ∃ i, F.toFun i = (rho F).toFun j := by
  have := Finset.orderEmbOfFin_mem (imgS F) (imgS_card F) j
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp this
  exact ⟨i, hi⟩

noncomputable def tauF {m n : Nat} (F : SimplexMap m n) : SimplexMap m (sdim F) :=
  liftThrough (rho F) (rho_strict F) F (rho_hit F)

theorem tauF_spec {m n : Nat} (F : SimplexMap m n) (i : Fin (m + 1)) :
    (rho F).toFun ((tauF F).toFun i) = F.toFun i :=
  liftThrough_spec _ _ _ _ i

theorem sdim_lt_of {m r n : Nat} (ι : SimplexMap r n) (hr : r < n) (τ : SimplexMap m r)
    (F : SimplexMap m n) (hF : ∀ i, ι.toFun (τ.toFun i) = F.toFun i) : sdim F < n := by
  have hsub : imgS F ⊆ Finset.univ.image ι.toFun := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨τ.toFun i, Finset.mem_univ _, hF i⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin (r + 1)))) (f := ι.toFun)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  have h3 := imgS_card F
  omega

theorem bdim_lt {m n : Nat} (σ : {σ : SimplexMap m n // ¬ Function.Surjective σ.toFun}) :
    sdim σ.1 < n := by
  obtain ⟨y, hy⟩ : ∃ y, ∀ i, σ.1.toFun i ≠ y := by
    by_contra hc
    push_neg at hc
    exact σ.2 hc
  have hsub : imgS σ.1 ⊆ Finset.univ.erase y := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_erase.mpr ⟨hy i, Finset.mem_univ _⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
  have h3 := imgS_card σ.1
  omega

theorem lat_ns {m n : Nat} (ι : {ι : SimplexMap m n // m < n ∧ ι.IsStrictMono}) :
    ¬ Function.Surjective ι.1.toFun := by
  intro hs
  have h1 := Fintype.card_le_of_surjective _ hs
  rw [Fintype.card_fin, Fintype.card_fin] at h1
  have := ι.2.1
  omega

/-! the key latching lemma -/

theorem lat_H (n : Nat) (D : CosimpSimpSet) (k : Nat) {m r : Nat}
    (ι : {ι : SimplexMap r n // r < n ∧ ι.IsStrictMono}) (τ : SimplexMap m r) (F : SimplexMap m n)
    (hF : ∀ i, ι.1.toFun (τ.toFun i) = F.toFun i) (hs : sdim F < n) (u : (D.obj m).level k) :
    (Quot.mk (LatchingRel n D k) ⟨r, (ι, (D.map τ).app k u)⟩ : Quot (LatchingRel n D k)) =
      Quot.mk (LatchingRel n D k) ⟨sdim F, (⟨rho F, hs, rho_strict F⟩, (D.map (tauF F)).app k u)⟩ := by
  have hex : ∀ j, ∃ x, ι.1.toFun x = (rho F).toFun j := by
    intro j
    obtain ⟨i, hi⟩ := rho_from F j
    exact ⟨τ.toFun i, by rw [hF, hi]⟩
  obtain ⟨β, hβ⟩ : ∃ β : SimplexMap (sdim F) r, ∀ j, ι.1.toFun (β.toFun j) = (rho F).toFun j :=
    ⟨liftThrough ι.1 ι.2.2 (rho F) hex, liftThrough_spec ι.1 ι.2.2 (rho F) hex⟩
  have hβs : β.IsStrictMono := by
    intro a b hab
    have h1 := rho_strict F a b hab
    rw [← hβ a, ← hβ b] at h1
    by_contra hc
    have := ι.1.mono (β.toFun b) (β.toFun a) (Nat.le_of_not_lt hc)
    omega
  have hcomp : SimplexMap.comp ι.1 β = rho F := sm_ext (fun j => hβ j)
  have hτ : SimplexMap.comp β (tauF F) = τ := by
    apply sm_ext
    intro i
    apply sm_inj ι.2.2
    show ι.1.toFun (β.toFun ((tauF F).toFun i)) = ι.1.toFun (τ.toFun i)
    rw [hβ, tauF_spec, hF]
  rw [← hτ, map_comp_app]
  exact (Quot.sound (LatchingRel.step ⟨rho F, hs, rho_strict F⟩ ι β hβs hcomp _)).symm

theorem lat_W (n : Nat) (D : CosimpSimpSet) (k : Nat) {m r₁ r₂ : Nat}
    (ι₁ : {ι : SimplexMap r₁ n // r₁ < n ∧ ι.IsStrictMono})
    (ι₂ : {ι : SimplexMap r₂ n // r₂ < n ∧ ι.IsStrictMono})
    (τ₁ : SimplexMap m r₁) (τ₂ : SimplexMap m r₂)
    (h : ∀ i, ι₁.1.toFun (τ₁.toFun i) = ι₂.1.toFun (τ₂.toFun i)) (u : (D.obj m).level k) :
    (Quot.mk (LatchingRel n D k) ⟨r₁, (ι₁, (D.map τ₁).app k u)⟩ : Quot (LatchingRel n D k)) =
      Quot.mk (LatchingRel n D k) ⟨r₂, (ι₂, (D.map τ₂).app k u)⟩ := by
  have hs : sdim (SimplexMap.comp ι₁.1 τ₁) < n :=
    sdim_lt_of ι₁.1 ι₁.2.1 τ₁ _ (fun _ => rfl)
  rw [lat_H n D k ι₁ τ₁ (SimplexMap.comp ι₁.1 τ₁) (fun _ => rfl) hs u,
    lat_H n D k ι₂ τ₂ (SimplexMap.comp ι₁.1 τ₁) (fun i => (h i).symm) hs u]

/-! boundary iso -/

noncomputable def bgen (n : Nat) (D : CosimpSimpSet) (k m : Nat)
    (σ : {σ : SimplexMap m n // ¬ Function.Surjective σ.toFun}) (u : (D.obj m).level k) :
    LatchingGen n D k :=
  ⟨sdim σ.1, (⟨rho σ.1, bdim_lt σ, rho_strict σ.1⟩, (D.map (tauF σ.1)).app k u)⟩

theorem bgen_wd (n : Nat) (D : CosimpSimpSet) (k : Nat) {m m' : Nat} (α : SimplexMap m m')
    (x : {σ : SimplexMap m' n // ¬ Function.Surjective σ.toFun}) (u : (D.obj m).level k)
    (y : {σ : SimplexMap m n // ¬ Function.Surjective σ.toFun}) (hy : y.1 = SimplexMap.comp x.1 α) :
    (Quot.mk (LatchingRel n D k) (bgen n D k m y u) : Quot (LatchingRel n D k)) =
      Quot.mk (LatchingRel n D k) (bgen n D k m' x ((D.map α).app k u)) := by
  unfold bgen
  rw [← map_comp_app]
  exact lat_W n D k ⟨rho y.1, bdim_lt y, rho_strict y.1⟩ ⟨rho x.1, bdim_lt x, rho_strict x.1⟩
    (tauF y.1) (SimplexMap.comp (tauF x.1) α)
    (fun i => (tauF_spec y.1 i).trans
      ((congrArg (fun F => F.toFun i) hy).trans (tauF_spec x.1 (α.toFun i)).symm)) u

theorem bgen_nat (n : Nat) (D : CosimpSimpSet) {j k m : Nat} (β : SimplexMap j k)
    (σ : {σ : SimplexMap m n // ¬ Function.Surjective σ.toFun}) (u : (D.obj m).level k) :
    bgen n D j m σ ((D.obj m).reindex β u) =
      (⟨sdim σ.1, (⟨rho σ.1, bdim_lt σ, rho_strict σ.1⟩,
        (D.obj (sdim σ.1)).reindex β ((D.map (tauF σ.1)).app k u))⟩ : LatchingGen n D j) := by
  unfold bgen
  rw [(D.map (tauF σ.1)).nat β u]

noncomputable def bTo (n : Nat) (D : CosimpSimpSet) :
    SimpSetMap (Realize (boundarySimplex n) D) (LatchingObj n D) where
  app k := Quot.lift (fun g => Quot.mk (LatchingRel n D k) (bgen n D k g.1 g.2.1 g.2.2))
    (fun _ _ h => by
      cases h with
      | step α x u => exact bgen_wd n D k α x u ((boundarySimplex n).reindex α x) rfl)
  nat β q := by
    obtain ⟨⟨m, σ, u⟩, rfl⟩ := Quot.exists_rep q
    exact congrArg (Quot.mk (LatchingRel n D _)) (bgen_nat n D β σ u)

def bInv (n : Nat) (D : CosimpSimpSet) :
    SimpSetMap (LatchingObj n D) (Realize (boundarySimplex n) D) where
  app k := Quot.lift (fun g => Quot.mk (RealizeRel (boundarySimplex n) D k)
      ⟨g.1, (Subtype.mk g.2.1.1 (lat_ns g.2.1), g.2.2)⟩)
    (fun _ _ h => by
      cases h with
      | step ι₁ ι₂ α hα hcomp u =>
        exact real_step' (boundarySimplex n) D k α (Subtype.mk ι₂.1 (lat_ns ι₂))
          (Subtype.mk ι₁.1 (lat_ns ι₁)) (Subtype.ext hcomp) u)
  nat β q := by
    obtain ⟨⟨m, σ, u⟩, rfl⟩ := Quot.exists_rep q
    rfl

noncomputable def bIso (n : Nat) (D : CosimpSimpSet) :
    SimpSetIso (Realize (boundarySimplex n) D) (LatchingObj n D) where
  toFun := bTo n D
  invFun := bInv n D
  left_inv := by
    apply ssm_ext
    intro k q
    obtain ⟨⟨m, σ, u⟩, rfl⟩ := Quot.exists_rep q
    exact (real_step' (boundarySimplex n) D k (tauF σ.1)
      (Subtype.mk (rho σ.1) (lat_ns ⟨rho σ.1, bdim_lt σ, rho_strict σ.1⟩)) σ
      (Subtype.ext (sm_ext (tauF_spec σ.1))) u).symm
  right_inv := by
    apply ssm_ext
    intro k q
    obtain ⟨⟨m, ι, u⟩, rfl⟩ := Quot.exists_rep q
    have h := lat_W n D k ⟨rho ι.1, sdim_lt_of ι.1 ι.2.1 (SimplexMap.id m) ι.1 (fun _ => rfl),
      rho_strict ι.1⟩ ι (tauF ι.1) (SimplexMap.id m) (fun i => tauF_spec ι.1 i) u
    rw [map_id_app] at h
    exact h

theorem bCompat (n : Nat) (D : CosimpSimpSet) :
    SimpSetMap.comp (latchingMap n D) (bTo n D) =
      SimpSetMap.comp (eTo D n) (realizeMapLeft (boundaryIncl n) D) := by
  apply ssm_ext
  intro k q
  obtain ⟨⟨m, σ, u⟩, rfl⟩ := Quot.exists_rep q
  show (D.map (rho σ.1)).app k ((D.map (tauF σ.1)).app k u) = (D.map σ.1).app k u
  rw [← map_comp_app, show SimplexMap.comp (rho σ.1) (tauF σ.1) = σ.1 from sm_ext (tauF_spec σ.1)]

/-! part 3 -/

theorem sk0_faces (x : Fin 1) :
    (SimplexMap.face (n := 0) ⟨0, Nat.zero_lt_succ 1⟩).toFun x ≠
      (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩).toFun x := by
  have : x = 0 := Subsingleton.elim _ _
  subst this
  decide

theorem d1_ne (z : Fin 1) : (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩).toFun z ≠ (1 : Fin 2) := by
  have : z = 0 := Subsingleton.elim _ _
  subst this
  decide

theorem sk0_unaug : IsUnaugmentable sk0Simplex :=
  (part1 sk0Simplex).mpr (fun _ x => sk0_faces x)

theorem sk0_reedy : IsReedyCofibrant sk0Simplex := by
  intro n k x y hxy
  obtain ⟨⟨r₁, ι₁, u₁⟩, rfl⟩ := Quot.exists_rep x
  obtain ⟨⟨r₂, ι₂, u₂⟩, rfl⟩ := Quot.exists_rep y
  exact lat_W n sk0Simplex k ι₁ ι₂ (SimplexMap.vertex u₁) (SimplexMap.vertex u₂) (fun _ => hxy)
    (0 : Fin 1)

theorem d1_mono : IsMono (stdSimplexMap (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩)) :=
  fun _ _ _ _ => sm_ext (fun _ => fin1_eq _ _)

def hmin (n : Nat) (σ t : SimplexMap n 1) : SimplexMap n 1 where
  toFun i := if (t.toFun i).val = 1 then σ.toFun i else ⟨0, Nat.zero_lt_succ 1⟩
  mono i j h := by
    have h1 := t.mono i j h
    have h2 := σ.mono i j h
    have h3 := (t.toFun j).isLt
    try dsimp only
    split_ifs <;> first | exact h2 | exact Nat.zero_le _ | (exfalso; omega)

def hEquiv : SimpHomotopyEquiv (stdSimplex 0) (stdSimplex 1) where
  toFun := stdSimplexMap (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩)
  invFun := stdSimplexMap s10
  left_homotopy :=
    { homotopy := fun _ x _ => x
      nat := fun _ _ _ => rfl
      at_zero := fun _ _ => sm_ext (fun _ => fin1_eq _ _)
      at_one := fun _ _ => rfl }
  right_homotopy :=
    { homotopy := fun n σ t => hmin n σ t
      nat := fun _ _ _ => rfl
      at_zero := fun _ _ => sm_ext (fun _ => rfl)
      at_one := fun _ _ => sm_ext (fun _ => rfl) }

theorem sk0_inv_edge (x y : (Realize (stdSimplex 1) sk0Simplex).level 0)
    (h : SimpEdge (Realize (stdSimplex 1) sk0Simplex) x y) :
    (eTo sk0Simplex 1).app 0 x = (eTo sk0Simplex 1).app 0 y := by
  obtain ⟨e, rfl, rfl⟩ := h
  exact ((eTo sk0Simplex 1).nat (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩) e).trans
    ((eTo sk0Simplex 1).nat (SimplexMap.face (n := 0) ⟨0, Nat.zero_lt_succ 1⟩) e).symm

def pi0Inv : pi0 (Realize (stdSimplex 1) sk0Simplex) → (sk0Simplex.obj 1).level 0 :=
  Quot.lift (fun x => (eTo sk0Simplex 1).app 0 x) sk0_inv_edge

theorem notHit (a : (Realize (stdSimplex 0) sk0Simplex).level 0) :
    (eTo sk0Simplex 1).app 0 ((realizeMapLeft (stdSimplexMap
      (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩)) sk0Simplex).app 0 a) ≠ (1 : Fin 2) := by
  rw [eL_app]
  exact d1_ne _

theorem notBij : ¬ IsBijective (pi0Map (realizeMapLeft (stdSimplexMap
    (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩)) sk0Simplex)) := by
  rintro ⟨_, hs⟩
  obtain ⟨p, hp⟩ := hs (Quot.mk _ ((eInv sk0Simplex 1).app 0 (1 : Fin 2)))
  obtain ⟨a, rfl⟩ := Quot.exists_rep (r := SimpEdge (Realize (stdSimplex 0) sk0Simplex)) p
  exact notHit a (congrArg pi0Inv hp)

theorem cid_d1 : SimplexMap.comp (SimplexMap.id 1) (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩) =
    SimplexMap.constZero 0 :=
  sm_ext (fun i => by
    have : i = 0 := fin1_eq _ _
    subst this
    rfl)

theorem cid_d0 : SimplexMap.comp (SimplexMap.id 1) (SimplexMap.face (n := 0) ⟨0, Nat.zero_lt_succ 1⟩) =
    SimplexMap.constOne 0 :=
  sm_ext (fun i => by
    have : i = 0 := fin1_eq _ _
    subst this
    rfl)

theorem homot_sk0 {X : SimpSet} (Z : SimpSet) {f g : SimpSetMap X (Realize Z sk0Simplex)}
    (H : SimpHomotopy f g) (x : X.level 0) : f.app 0 x = g.app 0 x := by
  rw [← H.at_zero, ← H.at_one]
  have h1 := H.nat (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩) (X.reindex s10 x) (SimplexMap.id 1)
  have h0 := H.nat (SimplexMap.face (n := 0) ⟨0, Nat.zero_lt_succ 1⟩) (X.reindex s10 x) (SimplexMap.id 1)
  rw [← X.reindex_comp, s10_d, X.reindex_id, cid_d1] at h1
  rw [← X.reindex_comp, s10_d, X.reindex_id, cid_d0] at h0
  rw [h1, h0]
  generalize H.homotopy 1 (X.reindex s10 x) (SimplexMap.id 1) = w
  obtain ⟨gg, rfl⟩ := Quot.exists_rep w
  rfl

theorem notHE : ¬ ∃ h : SimpHomotopyEquiv (Realize (stdSimplex 0) sk0Simplex)
      (Realize (stdSimplex 1) sk0Simplex),
    h.toFun = realizeMapLeft (stdSimplexMap (SimplexMap.face (n := 0) ⟨1, Nat.lt_succ_self 1⟩))
      sk0Simplex := by
  rintro ⟨h, hto⟩
  have hy := homot_sk0 (stdSimplex 1) h.right_homotopy ((eInv sk0Simplex 1).app 0 (1 : Fin 2))
  rw [hto] at hy
  exact notHit _ (congrArg ((eTo sk0Simplex 1).app 0) hy)

/-! part 4 -/

theorem pi0Map_comp {X Y Z : SimpSet} (g : SimpSetMap Y Z) (f : SimpSetMap X Y) (p : pi0 X) :
    pi0Map (SimpSetMap.comp g f) p = pi0Map g (pi0Map f p) := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep (r := SimpEdge X) p
  rfl

theorem pi0Map_id (X : SimpSet) (p : pi0 X) : pi0Map (SimpSetMap.id X) p = p := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep (r := SimpEdge X) p
  rfl

theorem iso_bij {X Y : SimpSet} (i : SimpSetIso X Y) : Function.Bijective (pi0Map i.toFun) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨pi0Map i.invFun, fun p => ?_, fun p => ?_⟩
  · rw [← pi0Map_comp, i.left_inv, pi0Map_id]
  · rw [← pi0Map_comp, i.right_inv, pi0Map_id]

theorem part4a (D : CosimpSimpSet)
    (hyp : ∀ (n : Nat) (v : Fin (n + 1)),
      IsBijective (pi0Map (realizeMapLeft (stdSimplexMap (SimplexMap.vertex v)) D))) :
    ∀ {m n : Nat} (α : SimplexMap m n), IsBijective (pi0Map (D.map α)) := by
  have key : ∀ (n : Nat) (v : Fin (n + 1)),
      Function.Bijective (pi0Map (D.map (SimplexMap.vertex v))) := by
    intro n v
    have hv : Function.Bijective
        (pi0Map (realizeMapLeft (stdSimplexMap (SimplexMap.vertex v)) D)) := hyp n v
    have hb : Function.Bijective (pi0Map (eTo D n) ∘
        pi0Map (realizeMapLeft (stdSimplexMap (SimplexMap.vertex v)) D)) :=
      (iso_bij (eIso D n)).comp hv
    have heq : pi0Map (eTo D n) ∘ pi0Map (realizeMapLeft (stdSimplexMap (SimplexMap.vertex v)) D) =
        pi0Map (D.map (SimplexMap.vertex v)) ∘ pi0Map (eTo D 0) := by
      funext p
      rw [Function.comp_apply, Function.comp_apply, ← pi0Map_comp, ← pi0Map_comp, eNatL]
    rw [heq] at hb
    exact (Function.Bijective.of_comp_iff _ (iso_bij (eIso D 0))).mp hb
  intro m n α
  have h1 := key n (α.toFun 0)
  have h2 := key m 0
  have hv : SimplexMap.vertex (α.toFun 0) = SimplexMap.comp α (SimplexMap.vertex (0 : Fin (m + 1))) := rfl
  have hc : pi0Map (D.map (SimplexMap.vertex (α.toFun 0))) =
      pi0Map (D.map α) ∘ pi0Map (D.map (SimplexMap.vertex (0 : Fin (m + 1)))) := by
    rw [hv, D.map_comp]
    funext p
    exact pi0Map_comp _ _ p
  rw [hc] at h1
  exact (Function.Bijective.of_comp_iff _ h2).mp h1

theorem std_unaug : IsUnaugmentable cosimpStdSimplex :=
  (part1 cosimpStdSimplex).mpr (fun k x h =>
    sk0_faces (x.toFun 0) (congrArg (fun f : SimplexMap k 1 => f.toFun 0) h))

theorem std_reedy : IsReedyCofibrant cosimpStdSimplex := by
  intro n k x y hxy
  obtain ⟨⟨r₁, ι₁, u₁⟩, rfl⟩ := Quot.exists_rep x
  obtain ⟨⟨r₂, ι₂, u₂⟩, rfl⟩ := Quot.exists_rep y
  exact lat_W n cosimpStdSimplex k ι₁ ι₂ u₁ u₂
    (fun i => congrArg (fun f : SimplexMap k n => f.toFun i) hxy) (SimplexMap.id k)

def iTo (X : SimpSet) : SimpSetMap (Realize X cosimpStdSimplex) X where
  app k := Quot.lift (fun g => X.reindex g.2.2 g.2.1) (fun _ _ h => by
    cases h with
    | step α x u => exact (X.reindex_comp α u x).symm)
  nat β q := by
    obtain ⟨⟨m, x, σ⟩, rfl⟩ := Quot.exists_rep q
    exact X.reindex_comp σ β x

def iInv (X : SimpSet) : SimpSetMap X (Realize X cosimpStdSimplex) where
  app k x := Quot.mk (RealizeRel X cosimpStdSimplex k) ⟨k, (x, SimplexMap.id k)⟩
  nat β x := real_step' X cosimpStdSimplex _ β x _ rfl (SimplexMap.id _)

def iIso (X : SimpSet) : SimpSetIso (Realize X cosimpStdSimplex) X where
  toFun := iTo X
  invFun := iInv X
  left_inv := by
    apply ssm_ext
    intro k q
    obtain ⟨⟨n, x, σ⟩, rfl⟩ := Quot.exists_rep q
    exact real_step' X cosimpStdSimplex k σ x _ rfl (SimplexMap.id k)
  right_inv := by
    apply ssm_ext
    intro k x
    exact X.reindex_id x

theorem iNat {X Y : SimpSet} (f : SimpSetMap X Y) :
    SimpSetMap.comp (iTo Y) (realizeMapLeft f cosimpStdSimplex) =
      SimpSetMap.comp f (iTo X) := by
  apply ssm_ext
  intro k q
  obtain ⟨⟨n, x, σ⟩, rfl⟩ := Quot.exists_rep q
  exact (f.nat σ x).symm

end OMA.P_mo_270440

open OMA.P_mo_270440

theorem OMA.solution : type_of% @OMA.S_mo_270440.main := by
  refine ⟨part1, ⟨fun D n => eIso D n, fun D => eNatL D, fun g n => eNatR g n,
    fun D n => ⟨bIso n D, bCompat n D⟩⟩,
    ⟨sk0_unaug, sk0_reedy, d1_mono, ⟨hEquiv, rfl⟩, notBij, notHE⟩,
    ⟨part4a, std_unaug, std_reedy, ⟨fun X => iIso X, fun f => iNat f⟩⟩⟩
