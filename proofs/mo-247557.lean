import OMAStatements.S_mo_247557
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.Group

open OMA.S_mo_247557 Topology

namespace OMA.P_mo_247557

theorem om {P K : Type} [TopologicalSpace P] [Group K]
    (act : P → K → P) (s : Setoid P)
    (hc : ∀ k, Continuous (fun x => act x k))
    (h1 : ∀ x, act x 1 = x) (h2 : ∀ x k k', act (act x k) k' = act x (k * k'))
    (hs : ∀ x y, s x y ↔ ∃ k, act x k = y) :
    IsOpenMap (Quotient.mk s) := by
  intro S hS
  have hq : IsQuotientMap (Quotient.mk s) := isQuotientMap_quotient_mk'
  have e : Quotient.mk s ⁻¹' (Quotient.mk s '' S) = ⋃ k, (fun x => act x k) ⁻¹' S := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨k, hk⟩ := (hs x y).1 (Quotient.exact hxy)
      refine ⟨k⁻¹, ?_⟩
      rw [← hk, h2, mul_inv_cancel, h1]; exact hx
    · rintro ⟨k, hk⟩
      exact ⟨act y k, hk, (Quotient.sound ((hs y _).2 ⟨k, rfl⟩)).symm⟩
  rw [← hq.isOpen_preimage, e]
  exact isOpen_iUnion fun k => hS.preimage (hc k)

theorem qr {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (q : X → Y) (hqo : IsOpenMap q) (hqc : Continuous q) (hqs : Function.Surjective q)
    (U : Set Y) :
    IsQuotientMap (fun z : {x : X // q x ∈ U} × Z =>
      ((⟨q z.1.1, z.1.2⟩ : {y : Y // y ∈ U}), z.2)) := by
  refine IsOpenMap.isQuotientMap ?_ ?_ ?_
  · exact (hqo.restrictPreimage U).prodMap IsOpenMap.id
  · exact Continuous.prodMk
      (Continuous.subtype_mk (hqc.comp (continuous_subtype_val.comp continuous_fst)) _)
      continuous_snd
  · rintro ⟨⟨y, hy⟩, z⟩
    obtain ⟨x, rfl⟩ := hqs y
    exact ⟨(⟨x, hy⟩, z), rfl⟩

theorem qr2 {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (q : X → Y) (hqo : IsOpenMap q) (hqc : Continuous q) (hqs : Function.Surjective q) :
    IsQuotientMap (fun z : Z × X => (z.1, q z.2)) := by
  refine IsOpenMap.isQuotientMap ?_ ?_ ?_
  · exact IsOpenMap.id.prodMap hqo
  · exact Continuous.prodMk continuous_fst (hqc.comp continuous_snd)
  · rintro ⟨z, y⟩
    obtain ⟨x, rfl⟩ := hqs y
    exact ⟨(z, x), rfl⟩

theorem princA {P K : Type} [TopologicalSpace P] [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K]
    (act : P → K → P) (s : Setoid P)
    (hc : Continuous (fun x : P × K => act x.1 x.2))
    (h1 : ∀ x, act x 1 = x) (h2 : ∀ x k k', act (act x k) k' = act x (k * k'))
    (hs : ∀ x y, s x y ↔ ∃ k, act x k = y)
    (hloc : ∀ b : Quotient s, ∃ O : Set P, IsOpen O ∧ (∃ x ∈ O, Quotient.mk s x = b) ∧
      (∀ x k, x ∈ O → act x k ∈ O) ∧
      ∃ τ : {x // x ∈ O} → K, Continuous τ ∧
        ∀ (x : P) (k : K) (hx : x ∈ O) (hx' : act x k ∈ O), τ ⟨act x k, hx'⟩ = τ ⟨x, hx⟩ * k) :
    IsPrincipalBundle act (Quotient.mk s) := by
  have hck : ∀ k, Continuous (fun x => act x k) := fun k =>
    hc.comp (Continuous.prodMk continuous_id continuous_const)
  have hom := om act s hck h1 h2 hs
  have hinv : ∀ x k, Quotient.mk s (act x k) = Quotient.mk s x := fun x k =>
    (Quotient.sound ((hs x _).2 ⟨k, rfl⟩)).symm
  refine ⟨hc, h1, h2, continuous_quotient_mk', hinv, ?_⟩
  intro b
  obtain ⟨O, hO, ⟨x0, hx0, hxb⟩, hsat, τ, hτc, hτ⟩ := hloc b
  have memO : ∀ x, Quotient.mk s x ∈ Quotient.mk s '' O → x ∈ O := by
    rintro x ⟨y, hy, hyx⟩
    obtain ⟨k, hk⟩ := (hs y x).1 (Quotient.exact hyx)
    rw [← hk]; exact hsat y k hy
  have rel : ∀ x y, Quotient.mk s x = Quotient.mk s y → ∃ k, act x k = y := fun x y h =>
    (hs x y).1 (Quotient.exact h)
  have outO : ∀ u : {u // u ∈ Quotient.mk s '' O}, u.1.out ∈ O := fun u =>
    memO _ (by rw [Quotient.out_eq]; exact u.2)
  have indep : ∀ (x y : P) (hx : x ∈ O) (hy : y ∈ O) (k : K), (∃ k0, act y k0 = x) →
      act y ((τ ⟨y, hy⟩)⁻¹ * k) = act x ((τ ⟨x, hx⟩)⁻¹ * k) := by
    rintro x y hx hy k ⟨k0, rfl⟩
    rw [hτ _ _ hy, h2]
    congr 1
    simp [mul_assoc]
  have linv : ∀ (x y : P) (hx : x ∈ O) (hy : y ∈ O), (∃ k0, act y k0 = x) →
      act y ((τ ⟨y, hy⟩)⁻¹ * τ ⟨x, hx⟩) = x := by
    rintro x y hx hy ⟨k0, rfl⟩
    rw [hτ _ _ hy, inv_mul_cancel_left]
  let inv : {u // u ∈ Quotient.mk s '' O} × K → {x // Quotient.mk s x ∈ Quotient.mk s '' O} :=
    fun z => ⟨act z.1.1.out ((τ ⟨z.1.1.out, outO z.1⟩)⁻¹ * z.2), by
      rw [hinv, Quotient.out_eq]; exact z.1.2⟩
  have hR := qr (Z := K) (Quotient.mk s) hom continuous_quotient_mk' Quotient.mk_surjective
    (Quotient.mk s '' O)
  have hinvc : Continuous inv := by
    apply continuous_induced_rng.2
    rw [hR.continuous_iff]
    have e : ((Subtype.val ∘ inv) ∘ fun z : {x // Quotient.mk s x ∈ Quotient.mk s '' O} × K =>
        ((⟨Quotient.mk s z.1.1, z.1.2⟩ : {y // y ∈ Quotient.mk s '' O}), z.2)) =
        fun z => act z.1.1 ((τ ⟨z.1.1, memO _ z.1.2⟩)⁻¹ * z.2) := by
      funext ⟨⟨x, hx⟩, k⟩
      exact indep x _ (memO _ hx) _ k (rel _ _ (Quotient.out_eq (Quotient.mk s x)))
    rw [e]
    exact hc.comp (Continuous.prodMk (continuous_subtype_val.comp continuous_fst)
      (Continuous.mul (Continuous.inv (hτc.comp (Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_fst) _))) continuous_snd))
  refine ⟨Quotient.mk s '' O, hom O hO, ⟨x0, hx0, hxb⟩, ?_⟩
  refine ⟨{
    toFun := fun x => (⟨Quotient.mk s x.1, x.2⟩, τ ⟨x.1, memO _ x.2⟩)
    invFun := inv
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := hinvc }, fun x => rfl, ?_⟩
  · rintro ⟨x, hx⟩
    apply Subtype.ext
    exact linv x _ (memO _ hx) _ (rel _ _ (Quotient.out_eq (Quotient.mk s x)))
  · rintro ⟨⟨u, hu⟩, k⟩
    refine Prod.ext (Subtype.ext ?_) ?_
    · show Quotient.mk s (act u.out _) = u
      rw [hinv, Quotient.out_eq]
    · show τ ⟨act u.out ((τ ⟨u.out, outO ⟨u, hu⟩⟩)⁻¹ * k), _⟩ = k
      rw [hτ _ _ (outO ⟨u, hu⟩), mul_inv_cancel_left]
  · exact Continuous.prodMk
      (Continuous.subtype_mk (continuous_quotient_mk'.comp continuous_subtype_val) _)
      (hτc.comp (Continuous.subtype_mk continuous_subtype_val _))
  · rintro ⟨x, hx⟩ g hx'
    refine Prod.ext (Subtype.ext (hinv x g)) ?_
    exact hτ x g (memO _ hx) (memO _ hx')

theorem fiberB {P Y B F : Type} [TopologicalSpace P] [TopologicalSpace Y] [TopologicalSpace B]
    [TopologicalSpace F]
    (q : P → Y) (hqo : IsOpenMap q) (hqc : Continuous q) (hqs : Function.Surjective q)
    (f : Y → B) (hf : Continuous f) (U : Set B)
    (a : {x : P // f (q x) ∈ U} → F) (hac : Continuous a)
    (hai : ∀ x y : {x : P // f (q x) ∈ U}, q x.1 = q y.1 → a x = a y)
    (β : {u : B // u ∈ U} × F → Y) (hβc : Continuous β)
    (hβ1 : ∀ z, f (β z) = z.1.1)
    (hβ2 : ∀ x : {x : P // f (q x) ∈ U}, β (⟨f (q x.1), x.2⟩, a x) = q x.1)
    (hβ3 : ∀ z, ∃ x : {x : P // f (q x) ∈ U}, q x.1 = β z ∧ a x = z.2) :
    ∃ φ : {z : Y // f z ∈ U} ≃ₜ {u : B // u ∈ U} × F,
      (∀ z, (φ z).1.1 = f z.1) ∧ ∀ z, (φ.symm z).1 = β z := by
  have hr : IsQuotientMap (fun x : {x : P // f (q x) ∈ U} =>
      (⟨q x.1, x.2⟩ : {z : Y // f z ∈ U})) :=
    (hqo.restrictPreimage (f ⁻¹' U)).isQuotientMap
      (Continuous.subtype_mk (hqc.comp continuous_subtype_val) _)
      (by rintro ⟨z, hz⟩; obtain ⟨x, rfl⟩ := hqs z; exact ⟨⟨x, hz⟩, rfl⟩)
  let rep : {z : Y // f z ∈ U} → {x : P // f (q x) ∈ U} := fun z =>
    ⟨Function.surjInv hqs z.1, by rw [Function.surjInv_eq hqs]; exact z.2⟩
  have hrep : ∀ z, q (rep z).1 = z.1 := fun z => Function.surjInv_eq hqs z.1
  let a' : {z : Y // f z ∈ U} → F := fun z => a (rep z)
  have ha' : ∀ x, a' ⟨q x.1, x.2⟩ = a x := fun x => hai _ _ (hrep _)
  have ha'c : Continuous a' := by
    rw [hr.continuous_iff]
    have e : a' ∘ (fun x : {x : P // f (q x) ∈ U} => (⟨q x.1, x.2⟩ : {z : Y // f z ∈ U})) = a :=
      funext ha'
    rw [e]; exact hac
  refine ⟨{
    toFun := fun z => (⟨f z.1, z.2⟩, a' z)
    invFun := fun z => ⟨β z, by rw [hβ1]; exact z.1.2⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := (Continuous.subtype_mk (hf.comp continuous_subtype_val) _).prodMk ha'c
    continuous_invFun := Continuous.subtype_mk hβc (fun z => by rw [hβ1]; exact z.1.2) },
    fun z => rfl, fun z => rfl⟩
  · rintro ⟨z, hz⟩
    apply Subtype.ext
    have e : (⟨f z, hz⟩ : {u // u ∈ U}) = ⟨f (q (rep ⟨z, hz⟩).1), (rep ⟨z, hz⟩).2⟩ :=
      Subtype.ext (by show f z = f (q (rep ⟨z, hz⟩).1); rw [hrep])
    show β (⟨f z, hz⟩, a' ⟨z, hz⟩) = z
    rw [e]; exact (hβ2 _).trans (hrep _)
  · rintro ⟨u, c⟩
    obtain ⟨x, hx1, hx2⟩ := hβ3 (u, c)
    refine Prod.ext (Subtype.ext (hβ1 _)) ?_
    show a (rep ⟨β (u, c), _⟩) = c
    exact (hai _ _ ((hrep _).trans hx1.symm)).trans hx2

end OMA.P_mo_247557

open OMA.P_mo_247557

theorem OMA.solution : type_of% @OMA.S_mo_247557.main := by
  intro G EG BG EQ BQ _ _ _ H _ _ _ _ _ actG pG actQ pQ x₀ hGH hEG hPG hEQ hPQ
  have hcH : Continuous (fun x : EG × H => actG x.1 (x.2 : G)) :=
    hPG.1.comp (Continuous.prodMk continuous_fst (continuous_subtype_val.comp continuous_snd))
  have hcD : Continuous (fun x : (EG × EQ) × G => diagAct actG actQ x.1 x.2) :=
    Continuous.prodMk
      (hPG.1.comp (Continuous.prodMk (continuous_fst.comp continuous_fst) continuous_snd))
      (hPQ.1.comp (Continuous.prodMk (continuous_snd.comp continuous_fst)
        (hGH.2.2.2.1.comp continuous_snd)))
  have h1D : ∀ x, diagAct actG actQ x 1 = x := fun x => Prod.ext (hPG.2.1 x.1) (by
    show actQ x.2 (QuotientGroup.mk (1 : G)) = x.2
    rw [QuotientGroup.mk_one, hPQ.2.1])
  have h2D : ∀ x g g', diagAct actG actQ (diagAct actG actQ x g) g' =
      diagAct actG actQ x (g * g') :=
    fun x g g' => Prod.ext (hPG.2.2.1 _ _ _) (by
      show actQ (actQ x.2 (QuotientGroup.mk g)) (QuotientGroup.mk g') =
        actQ x.2 (QuotientGroup.mk (g * g'))
      rw [hPQ.2.2.1, QuotientGroup.mk_mul])
  have omH : IsOpenMap (Quotient.mk (subOrbitSetoid hPG H)) :=
    om (fun e (h : H) => actG e (h : G)) _
      (fun k => hcH.comp (Continuous.prodMk continuous_id continuous_const))
      (fun x => hPG.2.1 x) (fun x k k' => hPG.2.2.1 x k k') (fun x y => Iff.rfl)
  have omD : IsOpenMap (Quotient.mk (diagOrbitSetoid hPG hPQ)) :=
    om (diagAct actG actQ) _ (fun k => hcD.comp (Continuous.prodMk continuous_id continuous_const))
      h1D h2D (fun x y => Iff.rfl)
  have hinvH : ∀ (e : EG) (h : H),
      Quotient.mk (subOrbitSetoid hPG H) (actG e h) = Quotient.mk _ e :=
    fun e h => Eq.symm (Quotient.sound (show ∃ h' : H, actG e h' = actG e h from ⟨h, rfl⟩))
  -- Part 1
  have P1 : IsPrincipalBundle (fun (e : EG) (h : H) => actG e (h : G))
      (Quotient.mk (subOrbitSetoid hPG H)) := by
    refine princA (fun (e : EG) (h : H) => actG e (h : G)) _ hcH (fun x => hPG.2.1 x)
      (fun x k k' => hPG.2.2.1 x k k') (fun x y => Iff.rfl) ?_
    intro b
    obtain ⟨e, rfl⟩ := Quotient.exists_rep b
    obtain ⟨W, hW, heW, ψ, hψ1, hψ2⟩ := hPG.2.2.2.2.2 (pG e)
    obtain ⟨V, hV, hgV, χ, hχ1, hχ2⟩ := hGH.2.2.2.2.2 (QuotientGroup.mk (ψ ⟨e, heW⟩).2)
    refine ⟨{x | ∃ hx : pG x ∈ W, (QuotientGroup.mk (ψ ⟨x, hx⟩).2 : G ⧸ H) ∈ V}, ?_,
      ⟨e, (⟨heW, hgV⟩ : ∃ hx : pG e ∈ W, (QuotientGroup.mk (ψ ⟨e, hx⟩).2 : G ⧸ H) ∈ V), rfl⟩,
      ?_, ?_⟩
    · have hW' : IsOpen (pG ⁻¹' W) := hW.preimage hPG.2.2.2.1
      have ho := hW'.isOpenMap_subtype_val _
        (hV.preimage (hGH.2.2.2.1.comp (continuous_snd.comp ψ.continuous)))
      convert ho using 1
      ext x; constructor
      · rintro ⟨hx, hv⟩; exact ⟨⟨x, hx⟩, hv, rfl⟩
      · rintro ⟨⟨y, hy⟩, hv, rfl⟩; exact ⟨hy, hv⟩
    · rintro x k ⟨hx, hv⟩
      have hx' : pG (actG x k) ∈ W := by rw [hPG.2.2.2.2.1]; exact hx
      show ∃ hx : pG (actG x k) ∈ W, (QuotientGroup.mk (ψ ⟨actG x k, hx⟩).2 : G ⧸ H) ∈ V
      refine ⟨hx', ?_⟩
      have e1 := hψ2 ⟨x, hx⟩ (k : G) hx'
      rw [show (ψ ⟨actG x k, hx'⟩).2 = (ψ ⟨x, hx⟩).2 * k from congrArg Prod.snd e1,
        QuotientGroup.mk_mul_of_mem _ k.2]
      exact hv
    · refine ⟨fun x => (χ ⟨(ψ ⟨x.1, x.2.1⟩).2, x.2.2⟩).2, ?_, ?_⟩
      · exact continuous_snd.comp (χ.continuous.comp (Continuous.subtype_mk
          (continuous_snd.comp (ψ.continuous.comp
            (Continuous.subtype_mk continuous_subtype_val (fun x => x.2.1)))) (fun x => x.2.2)))
      · rintro x k ⟨hx, hv⟩ ⟨hx', hv'⟩
        have e1 := hψ2 ⟨x, hx⟩ (k : G) hx'
        have hm : (QuotientGroup.mk ((ψ ⟨x, hx⟩).2 * (k : G)) : G ⧸ H) ∈ V := by
          rw [QuotientGroup.mk_mul_of_mem _ k.2]; exact hv
        have e2 : (⟨(ψ ⟨actG x k, hx'⟩).2, hv'⟩ : {g : G // (QuotientGroup.mk g : G ⧸ H) ∈ V}) =
            ⟨(ψ ⟨x, hx⟩).2 * k, hm⟩ := Subtype.ext (congrArg Prod.snd e1)
        have e3 := hχ2 ⟨(ψ ⟨x, hx⟩).2, hv⟩ k hm
        show (χ ⟨(ψ ⟨actG x k, hx'⟩).2, hv'⟩).2 = (χ ⟨(ψ ⟨x, hx⟩).2, hv⟩).2 * k
        rw [e2, e3]
  -- Part 2
  have P2 : IsPrincipalBundle (diagAct actG actQ) (Quotient.mk (diagOrbitSetoid hPG hPQ)) := by
    refine princA (diagAct actG actQ) _ hcD h1D h2D (fun x y => Iff.rfl) ?_
    intro b
    obtain ⟨⟨e, x⟩, rfl⟩ := Quotient.exists_rep b
    obtain ⟨W, hW, heW, ψ, hψ1, hψ2⟩ := hPG.2.2.2.2.2 (pG e)
    refine ⟨{w | pG w.1 ∈ W}, hW.preimage (hPG.2.2.2.1.comp continuous_fst),
      ⟨(e, x), heW, rfl⟩, ?_, ?_⟩
    · intro w g hw
      show pG (actG w.1 g) ∈ W
      rw [hPG.2.2.2.2.1]; exact hw
    · refine ⟨fun w => (ψ ⟨w.1.1, w.2⟩).2, ?_, ?_⟩
      · exact continuous_snd.comp (ψ.continuous.comp (Continuous.subtype_mk
          (continuous_fst.comp continuous_subtype_val) (fun w => w.2)))
      · intro w g hw hw'
        exact congrArg Prod.snd (hψ2 ⟨w.1, hw⟩ g hw')
  have hfB : Continuous (projToBG hPG hPQ) :=
    Continuous.quotient_lift (hPG.2.2.2.1.comp continuous_fst) _
  have hfQ : Continuous (mapBProj hPG hPQ) :=
    Continuous.quotient_lift (hPQ.2.2.2.1.comp continuous_snd) _
  have P2c : IsFiberBundle (F := EQ) (projToBG hPG hPQ) := by
    refine ⟨hfB, fun b => ?_⟩
    obtain ⟨W, hW, hbW, ψ, hψ1, hψ2⟩ := hPG.2.2.2.2.2 b
    let aF : {w : EG × EQ // projToBG hPG hPQ (Quotient.mk _ w) ∈ W} → EQ :=
      fun w => actQ w.1.2 (QuotientGroup.mk ((ψ ⟨w.1.1, w.2⟩).2)⁻¹)
    have haFc : Continuous aF := hPQ.1.comp (Continuous.prodMk
      (continuous_snd.comp continuous_subtype_val)
      (hGH.2.2.2.1.comp (Continuous.inv (continuous_snd.comp (ψ.continuous.comp
        (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) (fun w => w.2)))))))
    have hai : ∀ x y : {w : EG × EQ // projToBG hPG hPQ (Quotient.mk _ w) ∈ W},
        Quotient.mk (diagOrbitSetoid hPG hPQ) x.1 = Quotient.mk _ y.1 → aF x = aF y := by
      rintro ⟨⟨x1, x2⟩, hx⟩ ⟨⟨y1, y2⟩, hy⟩ hq
      obtain ⟨g, hg⟩ := Quotient.exact hq
      simp only [diagAct, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      have e := hψ2 ⟨x1, hx⟩ g hy
      dsimp only at e
      show actQ x2 (QuotientGroup.mk ((ψ ⟨x1, hx⟩).2)⁻¹) =
        actQ (actQ x2 (QuotientGroup.mk g)) (QuotientGroup.mk ((ψ ⟨actG x1 g, hy⟩).2)⁻¹)
      rw [e, hPQ.2.2.1, ← QuotientGroup.mk_mul]
      congr 2
      simp
    let βF : {u : BG // u ∈ W} × EQ → Quotient (diagOrbitSetoid hPG hPQ) :=
      fun z => Quotient.mk _ ((ψ.symm (z.1, 1)).1, z.2)
    have hβc : Continuous βF := continuous_quotient_mk'.comp (Continuous.prodMk
      (continuous_subtype_val.comp (ψ.symm.continuous.comp
        (Continuous.prodMk continuous_fst continuous_const))) continuous_snd)
    have hβ1 : ∀ z, projToBG hPG hPQ (βF z) = z.1.1 := by
      intro z
      show pG (ψ.symm (z.1, 1)).1 = z.1.1
      rw [← hψ1, Homeomorph.apply_symm_apply]
    have hβ2 : ∀ w : {w : EG × EQ // projToBG hPG hPQ (Quotient.mk _ w) ∈ W},
        βF (⟨projToBG hPG hPQ (Quotient.mk _ w.1), w.2⟩, aF w) = Quotient.mk _ w.1 := by
      rintro ⟨⟨x1, x2⟩, hx⟩
      have hx1 : pG (actG x1 ((ψ ⟨x1, hx⟩).2)⁻¹) ∈ W := by rw [hPG.2.2.2.2.1]; exact hx
      have e := hψ2 ⟨x1, hx⟩ ((ψ ⟨x1, hx⟩).2)⁻¹ hx1
      dsimp only at e
      rw [mul_inv_cancel] at e
      have e2 : ψ.symm (⟨pG x1, hx⟩, 1) = ⟨actG x1 ((ψ ⟨x1, hx⟩).2)⁻¹, hx1⟩ := by
        rw [Homeomorph.symm_apply_eq, e]
        exact Prod.ext (Subtype.ext (hψ1 ⟨x1, hx⟩).symm) rfl
      show Quotient.mk _ ((ψ.symm (⟨pG x1, hx⟩, 1)).1,
        actQ x2 (QuotientGroup.mk ((ψ ⟨x1, hx⟩).2)⁻¹)) = Quotient.mk _ (x1, x2)
      rw [e2]
      exact Eq.symm (Quotient.sound (show ∃ g : G, diagAct actG actQ (x1, x2) g =
        (actG x1 ((ψ ⟨x1, hx⟩).2)⁻¹, actQ x2 (QuotientGroup.mk ((ψ ⟨x1, hx⟩).2)⁻¹)) from
        ⟨((ψ ⟨x1, hx⟩).2)⁻¹, rfl⟩))
    have hβ3 : ∀ z, ∃ w : {w : EG × EQ // projToBG hPG hPQ (Quotient.mk _ w) ∈ W},
        Quotient.mk _ w.1 = βF z ∧ aF w = z.2 := by
      rintro ⟨u, x⟩
      refine ⟨⟨((ψ.symm (u, 1)).1, x), (ψ.symm (u, 1)).2⟩, rfl, ?_⟩
      show actQ x (QuotientGroup.mk ((ψ ⟨(ψ.symm (u, 1)).1, (ψ.symm (u, 1)).2⟩).2)⁻¹) = x
      rw [Subtype.coe_eta, Homeomorph.apply_symm_apply]
      simp [hPQ.2.1]
    obtain ⟨φ, hφ1, -⟩ := fiberB (Quotient.mk (diagOrbitSetoid hPG hPQ)) omD
      continuous_quotient_mk' Quotient.mk_surjective (projToBG hPG hPQ) hfB W
      aF haFc hai βF hβc hβ1 hβ2 hβ3
    exact ⟨W, hW, hbW, φ, hφ1⟩
  -- Part 3
  have qH := qr2 (Z := EG) (QuotientGroup.mk : G → G ⧸ H) QuotientGroup.isOpenMap_coe
    hGH.2.2.2.1 QuotientGroup.mk_surjective
  let L : EG × (G ⧸ H) → Quotient (subOrbitSetoid hPG H) :=
    fun p => Quotient.mk _ (actG p.1 p.2.out)
  have hL : ∀ e (g : G), L (e, (g : G ⧸ H)) = Quotient.mk _ (actG e g) := by
    intro e g
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
    show Quotient.mk _ (actG e (g : G ⧸ H).out) = _
    rw [hh, ← hPG.2.2.1, hinvH]
  have hLc : Continuous L := by
    rw [qH.continuous_iff]
    have e : L ∘ (fun z : EG × G => (z.1, (z.2 : G ⧸ H))) =
        fun z => Quotient.mk (subOrbitSetoid hPG H) (actG z.1 z.2) :=
      funext fun z => hL z.1 z.2
    rw [e]; exact continuous_quotient_mk'.comp hPG.1
  have hLmul : ∀ e (g : G) r, L (actG e g, r) = L (e, (g : G ⧸ H) * r) := by
    intro e g r
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective r
    rw [← QuotientGroup.mk_mul, hL, hL, hPG.2.2.1]
  have triv3 : ∀ (V : Set BQ) (χ : {x : EQ // pQ x ∈ V} ≃ₜ {y : BQ // y ∈ V} × (G ⧸ H)),
      (∀ x, (χ x).1.1 = pQ x.1) →
      (∀ (x : {x : EQ // pQ x ∈ V}) (g : G ⧸ H) (hx : pQ (actQ x.1 g) ∈ V),
        χ ⟨actQ x.1 g, hx⟩ = ((χ x).1, (χ x).2 * g)) →
      ∀ (c : G ⧸ H) (U : Set BQ) (hUV : U ⊆ V),
      ∃ φ : {z // mapBProj hPG hPQ z ∈ U} ≃ₜ {u : BQ // u ∈ U} × Quotient (subOrbitSetoid hPG H),
        (∀ z, (φ z).1.1 = mapBProj hPG hPQ z.1) ∧
        ∀ (u : {u : BQ // u ∈ U}) (e : EG), (φ.symm (u, Quotient.mk _ e)).1 =
          Quotient.mk (diagOrbitSetoid hPG hPQ) (e, (χ.symm (⟨u.1, hUV u.2⟩, c)).1) := by
    intro V χ hχ1 hχ2 c U hUV
    let a3 : {w : EG × EQ // mapBProj hPG hPQ (Quotient.mk _ w) ∈ U} →
        Quotient (subOrbitSetoid hPG H) :=
      fun w => L (w.1.1, ((χ ⟨w.1.2, hUV w.2⟩).2)⁻¹ * c)
    have ha3c : Continuous a3 := hLc.comp (Continuous.prodMk
      (continuous_fst.comp continuous_subtype_val)
      (Continuous.mul (Continuous.inv (continuous_snd.comp (χ.continuous.comp
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val)
          (fun (w : {w : EG × EQ // mapBProj hPG hPQ (Quotient.mk _ w) ∈ U}) => hUV w.2)))))
        continuous_const))
    have ha3i : ∀ x y : {w : EG × EQ // mapBProj hPG hPQ (Quotient.mk _ w) ∈ U},
        Quotient.mk (diagOrbitSetoid hPG hPQ) x.1 = Quotient.mk _ y.1 → a3 x = a3 y := by
      rintro ⟨⟨x1, x2⟩, hx⟩ ⟨⟨y1, y2⟩, hy⟩ hq
      obtain ⟨g, hg⟩ := Quotient.exact hq
      simp only [diagAct, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      have e := hχ2 ⟨x2, hUV hx⟩ (g : G ⧸ H) (hUV hy)
      dsimp only at e
      show L (x1, ((χ ⟨x2, hUV hx⟩).2)⁻¹ * c) =
        L (actG x1 g, ((χ ⟨actQ x2 g, hUV hy⟩).2)⁻¹ * c)
      rw [e, hLmul]
      congr 2
      simp [mul_assoc]
    let β3 : {u : BQ // u ∈ U} × Quotient (subOrbitSetoid hPG H) →
        Quotient (diagOrbitSetoid hPG hPQ) :=
      fun z => Quotient.mk _ (z.2.out, (χ.symm (⟨z.1.1, hUV z.1.2⟩, c)).1)
    have hβ0 : ∀ u e, β3 (u, Quotient.mk _ e) =
        Quotient.mk (diagOrbitSetoid hPG hPQ) (e, (χ.symm (⟨u.1, hUV u.2⟩, c)).1) := by
      intro u e
      obtain ⟨h, hh⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (subOrbitSetoid hPG H) e))
      have h2 : actQ (χ.symm (⟨u.1, hUV u.2⟩, c)).1 (QuotientGroup.mk (h : G)) =
          (χ.symm (⟨u.1, hUV u.2⟩, c)).1 := by
        rw [(QuotientGroup.eq_one_iff (h : G)).mpr h.2, hPQ.2.1]
      exact Quotient.sound (show ∃ g : G, diagAct actG actQ
        ((Quotient.mk (subOrbitSetoid hPG H) e).out, (χ.symm (⟨u.1, hUV u.2⟩, c)).1) g =
        (e, (χ.symm (⟨u.1, hUV u.2⟩, c)).1) from ⟨h, Prod.ext hh h2⟩)
    have qF := qr2 (Z := {u : BQ // u ∈ U}) (Quotient.mk (subOrbitSetoid hPG H)) omH
      continuous_quotient_mk' Quotient.mk_surjective
    have hβ3c : Continuous β3 := by
      rw [qF.continuous_iff]
      have e : β3 ∘ (fun z : {u : BQ // u ∈ U} × EG =>
          (z.1, Quotient.mk (subOrbitSetoid hPG H) z.2)) =
          fun z => Quotient.mk (diagOrbitSetoid hPG hPQ)
            (z.2, (χ.symm (⟨z.1.1, hUV z.1.2⟩, c)).1) :=
        funext fun z => hβ0 z.1 z.2
      rw [e]
      exact continuous_quotient_mk'.comp (Continuous.prodMk continuous_snd
        (continuous_subtype_val.comp (χ.symm.continuous.comp (Continuous.prodMk
          (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst)
            (fun z => hUV z.1.2)) continuous_const))))
    have hβ1 : ∀ z, mapBProj hPG hPQ (β3 z) = z.1.1 := by
      intro z
      show pQ (χ.symm (⟨z.1.1, hUV z.1.2⟩, c)).1 = z.1.1
      rw [← hχ1, Homeomorph.apply_symm_apply]
    have hβ2 : ∀ w : {w : EG × EQ // mapBProj hPG hPQ (Quotient.mk _ w) ∈ U},
        β3 (⟨mapBProj hPG hPQ (Quotient.mk _ w.1), w.2⟩, a3 w) = Quotient.mk _ w.1 := by
      rintro ⟨⟨e, x⟩, hw⟩
      have hxV : pQ x ∈ V := hUV hw
      have hm : pQ (actQ x (QuotientGroup.mk ((((χ ⟨x, hxV⟩).2)⁻¹ * c).out))) ∈ V := by
        rw [hPQ.2.2.2.2.1]; exact hxV
      have e1 := hχ2 ⟨x, hxV⟩ _ hm
      dsimp only at e1
      have e2 : χ.symm (⟨pQ x, hxV⟩, c) =
          ⟨actQ x (QuotientGroup.mk ((((χ ⟨x, hxV⟩).2)⁻¹ * c).out)), hm⟩ := by
        rw [Homeomorph.symm_apply_eq, e1, QuotientGroup.out_eq', mul_inv_cancel_left]
        exact Prod.ext (Subtype.ext (hχ1 ⟨x, hxV⟩).symm) rfl
      show β3 (_, Quotient.mk _ (actG e ((((χ ⟨x, hxV⟩).2)⁻¹ * c).out))) = _
      rw [hβ0]
      show Quotient.mk _ (actG e _, (χ.symm (⟨pQ x, hxV⟩, c)).1) = _
      rw [e2]
      exact Eq.symm (Quotient.sound (show ∃ g : G, diagAct actG actQ (e, x) g =
        (actG e ((((χ ⟨x, hxV⟩).2)⁻¹ * c).out),
          actQ x (QuotientGroup.mk ((((χ ⟨x, hxV⟩).2)⁻¹ * c).out))) from
        ⟨((((χ ⟨x, hxV⟩).2)⁻¹ * c).out), rfl⟩))
    have hβ3 : ∀ z, ∃ w : {w : EG × EQ // mapBProj hPG hPQ (Quotient.mk _ w) ∈ U},
        Quotient.mk _ w.1 = β3 z ∧ a3 w = z.2 := by
      rintro ⟨u, y⟩
      obtain ⟨e, rfl⟩ := Quotient.exists_rep y
      have hpu : pQ (χ.symm (⟨u.1, hUV u.2⟩, c)).1 = u.1 := by
        rw [← hχ1, Homeomorph.apply_symm_apply]
      refine ⟨⟨(e, (χ.symm (⟨u.1, hUV u.2⟩, c)).1),
        (by show pQ (χ.symm (⟨u.1, hUV u.2⟩, c)).1 ∈ U; rw [hpu]; exact u.2)⟩,
        (hβ0 u e).symm, ?_⟩
      show L (e, ((χ ⟨(χ.symm (⟨u.1, hUV u.2⟩, c)).1, _⟩).2)⁻¹ * c) = _
      rw [Subtype.coe_eta, Homeomorph.apply_symm_apply, inv_mul_cancel, ← QuotientGroup.mk_one,
        hL, hPG.2.1]
    obtain ⟨φ, hφ1, hφ2⟩ := fiberB (Quotient.mk (diagOrbitSetoid hPG hPQ)) omD
      continuous_quotient_mk' Quotient.mk_surjective (mapBProj hPG hPQ) hfQ U a3 ha3c ha3i
      β3 hβ3c hβ1 hβ2 hβ3
    exact ⟨φ, hφ1, fun u e => (hφ2 _).trans (hβ0 u e)⟩
  have P3 : IsFiberBundle (F := Quotient (subOrbitSetoid hPG H)) (mapBProj hPG hPQ) := by
    refine ⟨hfQ, fun b => ?_⟩
    obtain ⟨V, hV, hbV, χ, hχ1, hχ2⟩ := hPQ.2.2.2.2.2 b
    obtain ⟨φ, hφ1, -⟩ := triv3 V χ hχ1 hχ2 1 V (fun _ h => h)
    exact ⟨V, hV, hbV, φ, hφ1⟩
  -- Part 4
  have hBI : Continuous (mapBIncl hPG hPQ x₀) :=
    Continuous.quotient_lift (continuous_quotient_mk'.comp
      (Continuous.prodMk continuous_id continuous_const)) _
  obtain ⟨V, hV, hx₀V, χ, hχ1, hχ2⟩ := hPQ.2.2.2.2.2 (pQ x₀)
  obtain ⟨Φ, -, hΦ2⟩ := triv3 V χ hχ1 hχ2 (χ ⟨x₀, hx₀V⟩).2 {pQ x₀}
    (by rintro _ rfl; exact hx₀V)
  have hsym : ∀ h, χ.symm (⟨pQ x₀, h⟩, (χ ⟨x₀, hx₀V⟩).2) = ⟨x₀, hx₀V⟩ := by
    intro h; rw [Homeomorph.symm_apply_eq]; exact Prod.ext (Subtype.ext (hχ1 ⟨x₀, hx₀V⟩).symm) rfl
  refine ⟨⟨hEG, P1⟩, ⟨inferInstance, P2, P2c⟩, P3, hBI, ?_, fun e => rfl, ?_⟩
  · intro y; obtain ⟨e, rfl⟩ := Quotient.exists_rep y; rfl
  · refine ⟨(Φ.trans (Homeomorph.uniqueProd _ _)).symm, ?_⟩
    intro y
    obtain ⟨e, rfl⟩ := Quotient.exists_rep y
    show (Φ.symm (default, Quotient.mk _ e)).1 = Quotient.mk _ (e, x₀)
    rw [hΦ2]
    show Quotient.mk _ (e, (χ.symm (⟨pQ x₀, _⟩, (χ ⟨x₀, hx₀V⟩).2)).1) = _
    rw [hsym]
