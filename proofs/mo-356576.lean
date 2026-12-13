import OMAStatements.S_mo_356576

open OMA.S_mo_356576

namespace OMA.P_mo_356576

lemma cov_of_all {C : Site} {U : C.Obj} {R : ∀ V, C.Hom V U → Prop}
    (hR : ∀ V (f : C.Hom V U), R V f) : C.Cov U R := by
  have h : R = fun _ _ => True := by
    funext V f
    exact propext ⟨fun _ => trivial, fun _ => hR V f⟩
  rw [h]
  exact C.cov_max U

lemma cov_mono_sieve {C : Site} {U : C.Obj} {S R : ∀ V, C.Hom V U → Prop}
    (hS : C.Cov U S) (hSR : ∀ V f, S V f → R V f)
    (hR : ∀ {V W} (f : C.Hom V U) (g : C.Hom W V), R V f → R W (C.comp f g)) :
    C.Cov U R :=
  C.cov_trans S R hS (fun V f hf => cov_of_all (fun W g => hR f g (hSR V f hf)))

lemma cov_bind {C : Site} {U : C.Obj} {S R : ∀ V, C.Hom V U → Prop}
    (hS : C.Cov U S)
    (hR : ∀ {V W} (f : C.Hom V U) (g : C.Hom W V), R V f → R W (C.comp f g))
    (hstep : ∀ V (f : C.Hom V U), S V f →
      ∃ T : ∀ W, C.Hom W V → Prop, C.Cov V T ∧ ∀ W (g : C.Hom W V), T W g → R W (C.comp f g)) :
    C.Cov U R := by
  apply C.cov_trans S R hS
  intro V f hf
  rcases hstep V f hf with ⟨T, hT, hTR⟩
  exact cov_mono_sieve hT hTR (fun {W Z} g k h => by rw [← C.comp_assoc]; exact hR (C.comp f g) k h)

lemma sieve_pullback {C : Site} {U V : C.Obj} (f : C.Hom V U) {R : ∀ W, C.Hom W U → Prop}
    (hR : ∀ {W Z} (g : C.Hom W U) (k : C.Hom Z W), R W g → R Z (C.comp g k))
    {W Z : C.Obj} (g : C.Hom W V) (k : C.Hom Z W) :
    R W (C.comp f g) → R Z (C.comp f (C.comp g k)) := by
  rw [← C.comp_assoc]
  exact hR (C.comp f g) k

lemma grp_mul_inv_cancel_right {C : Site} {P : PSh C} (G : GrpBundle C P) (U : C.Obj)
    (a b : G.toPSh.val U) (hab : G.base.app U a = G.base.app U b) :
    G.mul U (G.mul U a (G.inv U b)) b = a := by
  have hb1 : G.base.app U (G.inv U b) = G.base.app U b := G.base_inv U b
  rw [G.mul_assoc U a (G.inv U b) b (hab.trans hb1.symm) hb1]
  rw [G.mul_left_inv U b, ← hab, G.mul_one U a]

lemma grp_mul_inv_cancel_left {C : Site} {P : PSh C} (G : GrpBundle C P) (U : C.Obj)
    (a b : G.toPSh.val U) (hab : G.base.app U a = G.base.app U b) :
    G.mul U (G.mul U a b) (G.inv U b) = a := by
  have hb1 : G.base.app U (G.inv U b) = G.base.app U b := G.base_inv U b
  rw [G.mul_assoc U a b (G.inv U b) hab hb1.symm]
  rw [G.mul_right_inv U b, ← hab, G.mul_one U a]

lemma grp_mul_inv_eq_one_iff {C : Site} {P : PSh C} (G : GrpBundle C P) (U : C.Obj)
    (a b : G.toPSh.val U) (hab : G.base.app U a = G.base.app U b) :
    G.mul U a (G.inv U b) = G.one U (G.base.app U a) ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun z => G.mul U z b) h
    rw [grp_mul_inv_cancel_right G U a b hab, hab, G.one_mul U b] at h1
    exact h1
  · rintro rfl
    exact G.mul_right_inv U a

lemma secWeakEquiv_to_locWeakEquiv {C : Site} {X Y : HomotopyData C} (f : HomotopyHom X Y)
    (hf : SecWeakEquiv f) : LocWeakEquiv f := by
  rcases hf with ⟨⟨hf0s, hf0i⟩, hfn⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro U y
    exact cov_of_all (fun V g => hf0s V (Y.pi0.res g y))
  · intro U x₁ x₂ hx
    exact cov_of_all (fun _ g => by rw [hf0i U x₁ x₂ hx])
  · intro k
    rcases hfn k with ⟨hks, hki⟩
    refine ⟨?_, ?_⟩
    · intro U x b hb
      exact cov_of_all (fun V g => hks V (X.pi0.res g x) ((Y.pi k).toPSh.res g b)
        (by rw [(Y.pi k).base.nat, hb, f.f0.nat]))
    · intro U a₁ a₂ hbase happ
      exact cov_of_all (fun _ g => by rw [hki U a₁ a₂ hbase happ])

lemma locWeakEquiv_comp {C : Site} {X Y Z : HomotopyData C}
    (g : HomotopyHom Y Z) (f : HomotopyHom X Y)
    (hg : LocWeakEquiv g) (hf : LocWeakEquiv f) :
    LocWeakEquiv (HomotopyHom.comp g f) := by
  rcases hg with ⟨⟨hg0s, hg0i⟩, hgn⟩
  rcases hf with ⟨⟨hf0s, hf0i⟩, hfn⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro U z
    refine cov_bind (hg0s U z) ?_ ?_
    · intro V W m₁ m₂ ⟨x, hx⟩
      refine ⟨X.pi0.res m₂ x, ?_⟩
      change g.f0.app W (f.f0.app W (X.pi0.res m₂ x)) = Z.pi0.res (C.comp m₁ m₂) z
      change g.f0.app V (f.f0.app V x) = Z.pi0.res m₁ z at hx
      rw [f.f0.nat, g.f0.nat, hx, Z.pi0.res_comp]
    · intro V m₁ ⟨y, hy⟩
      refine ⟨_, hf0s V y, ?_⟩
      intro W m₂ ⟨x, hx⟩
      refine ⟨x, ?_⟩
      change g.f0.app W (f.f0.app W x) = Z.pi0.res (C.comp m₁ m₂) z
      rw [hx, g.f0.nat, hy, Z.pi0.res_comp]
  · intro U x₁ x₂ hgf
    refine cov_bind (hg0i U (f.f0.app U x₁) (f.f0.app U x₂) hgf) ?_ ?_
    · intro V W m₁ m₂ hm
      rw [X.pi0.res_comp, X.pi0.res_comp, hm]
    · intro V m₁ hm
      have hf' : f.f0.app V (X.pi0.res m₁ x₁) = f.f0.app V (X.pi0.res m₁ x₂) := by
        rw [f.f0.nat, f.f0.nat, hm]
      refine ⟨_, hf0i V (X.pi0.res m₁ x₁) (X.pi0.res m₁ x₂) hf', ?_⟩
      intro W m₂ hm₂
      rw [X.pi0.res_comp, X.pi0.res_comp]
      exact hm₂
  · intro k
    rcases hgn k with ⟨hgks, hgki⟩
    rcases hfn k with ⟨hfks, hfki⟩
    refine ⟨?_, ?_⟩
    · intro U x z hz
      refine cov_bind (hgks U (f.f0.app U x) z hz) ?_ ?_
      · intro V W m₁ m₂ ⟨a, ha₁, ha₂⟩
        refine ⟨(X.pi k).toPSh.res m₂ a, ?_, ?_⟩
        · rw [(X.pi k).base.nat, ha₁, X.pi0.res_comp]
        · change (g.fn k).toPShHom.app W ((f.fn k).toPShHom.app W ((X.pi k).toPSh.res m₂ a)) =
            (Z.pi k).toPSh.res (C.comp m₁ m₂) z
          change (g.fn k).toPShHom.app V ((f.fn k).toPShHom.app V a) = (Z.pi k).toPSh.res m₁ z at ha₂
          rw [(f.fn k).toPShHom.nat, (g.fn k).toPShHom.nat, ha₂, (Z.pi k).toPSh.res_comp]
      · intro V m₁ ⟨b, hb₁, hb₂⟩
        refine ⟨_, hfks V (X.pi0.res m₁ x) b (by rw [hb₁, f.f0.nat]), ?_⟩
        intro W m₂ ⟨a, ha₁, ha₂⟩
        refine ⟨a, ?_, ?_⟩
        · rw [ha₁, X.pi0.res_comp]
        · change (g.fn k).toPShHom.app W ((f.fn k).toPShHom.app W a) =
            (Z.pi k).toPSh.res (C.comp m₁ m₂) z
          rw [ha₂, (g.fn k).toPShHom.nat, hb₂, (Z.pi k).toPSh.res_comp]
    · intro U a₁ a₂ hbase happ
      have hbase_f : (Y.pi k).base.app U ((f.fn k).toPShHom.app U a₁) =
          (Y.pi k).base.app U ((f.fn k).toPShHom.app U a₂) := by
        rw [(f.fn k).comm_base, (f.fn k).comm_base, hbase]
      refine cov_bind (hgki U ((f.fn k).toPShHom.app U a₁) ((f.fn k).toPShHom.app U a₂) hbase_f happ) ?_ ?_
      · intro V W m₁ m₂ hm
        rw [(X.pi k).toPSh.res_comp, (X.pi k).toPSh.res_comp, hm]
      · intro V m₁ hm
        have hf_base : (X.pi k).base.app V ((X.pi k).toPSh.res m₁ a₁) =
            (X.pi k).base.app V ((X.pi k).toPSh.res m₁ a₂) := by
          rw [(X.pi k).base.nat, (X.pi k).base.nat, hbase]
        have hf_app : (f.fn k).toPShHom.app V ((X.pi k).toPSh.res m₁ a₁) =
            (f.fn k).toPShHom.app V ((X.pi k).toPSh.res m₁ a₂) := by
          rw [(f.fn k).toPShHom.nat, (f.fn k).toPShHom.nat, hm]
        refine ⟨_, hfki V _ _ hf_base hf_app, ?_⟩
        intro W m₂ hm₂
        rw [(X.pi k).toPSh.res_comp, (X.pi k).toPSh.res_comp]
        exact hm₂

lemma local_five_lemma_surj
    {C : Site} {P Q : PSh C} {φ : PShHom P Q}
    {A₁ A₂ A₃ A₄ A₅ : GrpBundle C P} {B₁ B₂ B₃ B₄ B₅ : GrpBundle C Q}
    (f₁ : GrpBundleHom A₁ A₂ (PShHom.id P)) (f₂ : GrpBundleHom A₂ A₃ (PShHom.id P))
    (f₃ : GrpBundleHom A₃ A₄ (PShHom.id P)) (f₄ : GrpBundleHom A₄ A₅ (PShHom.id P))
    (g₁ : GrpBundleHom B₁ B₂ (PShHom.id Q)) (g₂ : GrpBundleHom B₂ B₃ (PShHom.id Q))
    (g₃ : GrpBundleHom B₃ B₄ (PShHom.id Q)) (g₄ : GrpBundleHom B₄ B₅ (PShHom.id Q))
    (α₂ : GrpBundleHom A₂ B₂ φ) (α₃ : GrpBundleHom A₃ B₃ φ)
    (α₄ : GrpBundleHom A₄ B₄ φ) (α₅ : GrpBundleHom A₅ B₅ φ)
    (hef34 : ExactAt f₃ f₄)
    (heg23 : ExactAt g₂ g₃) (heg34 : ExactAt g₃ g₄)
    (hc2 : ∀ U a, α₃.toPShHom.app U (f₂.toPShHom.app U a) = g₂.toPShHom.app U (α₂.toPShHom.app U a))
    (hc3 : ∀ U a, α₄.toPShHom.app U (f₃.toPShHom.app U a) = g₃.toPShHom.app U (α₃.toPShHom.app U a))
    (hc4 : ∀ U a, α₅.toPShHom.app U (f₄.toPShHom.app U a) = g₄.toPShHom.app U (α₄.toPShHom.app U a))
    (hα₂ : FibLocSurj α₂) (hα₄ : FibLocSurj α₄) (hα₅ : FibLocInj α₅) :
    FibLocSurj α₃ := by
  intro U x b₃ hb₃
  have hRsieve : ∀ {V W} (m₁ : C.Hom V U) (m₂ : C.Hom W V),
      (∃ a₃ : A₃.toPSh.val V, A₃.base.app V a₃ = P.res m₁ x ∧
        α₃.toPShHom.app V a₃ = B₃.toPSh.res m₁ b₃) →
      (∃ a₃ : A₃.toPSh.val W, A₃.base.app W a₃ = P.res (C.comp m₁ m₂) x ∧
        α₃.toPShHom.app W a₃ = B₃.toPSh.res (C.comp m₁ m₂) b₃) := by
    intro V W m₁ m₂ ⟨a₃, ha₃b, ha₃v⟩
    refine ⟨A₃.toPSh.res m₂ a₃, ?_, ?_⟩
    · rw [A₃.base.nat, ha₃b, P.res_comp]
    · rw [α₃.toPShHom.nat, ha₃v, B₃.toPSh.res_comp]
  have hb₄ : B₄.base.app U (g₃.toPShHom.app U b₃) = φ.app U x := by
    rw [g₃.comm_base, hb₃]; rfl
  refine cov_bind (hα₄ U x (g₃.toPShHom.app U b₃) hb₄) hRsieve ?_
  intro V₁ m₁ ⟨a₄, ha₄b, ha₄v⟩
  have hα₅eq : α₅.toPShHom.app V₁ (f₄.toPShHom.app V₁ a₄) =
      α₅.toPShHom.app V₁ (A₅.one V₁ (P.res m₁ x)) := by
    rw [hc4, ha₄v, ← g₃.toPShHom.nat]
    have hg43 : g₄.toPShHom.app V₁ (g₃.toPShHom.app V₁ (B₃.toPSh.res m₁ b₃)) =
        B₅.one V₁ (B₄.base.app V₁ (g₃.toPShHom.app V₁ (B₃.toPSh.res m₁ b₃))) := by
      rw [heg34 V₁ (g₃.toPShHom.app V₁ (B₃.toPSh.res m₁ b₃))]
      exact ⟨B₃.toPSh.res m₁ b₃, (g₃.comm_base V₁ _).symm, rfl⟩
    rw [hg43, g₃.comm_base]
    change B₅.one V₁ (B₃.base.app V₁ (B₃.toPSh.res m₁ b₃)) = α₅.toPShHom.app V₁ (A₅.one V₁ (P.res m₁ x))
    rw [B₃.base.nat, hb₃, ← φ.nat, α₅.map_one]
  have ha₅b : A₅.base.app V₁ (f₄.toPShHom.app V₁ a₄) =
      A₅.base.app V₁ (A₅.one V₁ (P.res m₁ x)) := by
    rw [f₄.comm_base, A₅.base_one]; exact ha₄b
  refine ⟨_, cov_bind (hα₅ V₁ _ _ ha₅b hα₅eq) (sieve_pullback m₁ hRsieve) ?_, fun W g h => h⟩
  intro V₂ m₂ hm₂
  have hf₄_one : f₄.toPShHom.app V₂ (A₄.toPSh.res m₂ a₄) =
      A₅.one V₂ (A₄.base.app V₂ (A₄.toPSh.res m₂ a₄)) := by
    rw [f₄.toPShHom.nat, hm₂, A₅.res_one, A₄.base.nat, ha₄b]
  rcases (hef34 V₂ (A₄.toPSh.res m₂ a₄)).mp hf₄_one with ⟨a₃, ha₃b, ha₃f⟩
  have ha₃b' : A₃.base.app V₂ a₃ = P.res (C.comp m₁ m₂) x := by
    rw [ha₃b, A₄.base.nat, ha₄b, P.res_comp]
  let b₃' : B₃.toPSh.val V₂ := B₃.toPSh.res (C.comp m₁ m₂) b₃
  let d₃ : B₃.toPSh.val V₂ := B₃.mul V₂ b₃' (B₃.inv V₂ (α₃.toPShHom.app V₂ a₃))
  have hb₃'_base : B₃.base.app V₂ b₃' = φ.app V₂ (P.res (C.comp m₁ m₂) x) := by
    change B₃.base.app V₂ (B₃.toPSh.res (C.comp m₁ m₂) b₃) = _
    rw [B₃.base.nat, hb₃, φ.nat]
  have hαa₃_base : B₃.base.app V₂ (α₃.toPShHom.app V₂ a₃) = φ.app V₂ (P.res (C.comp m₁ m₂) x) := by
    rw [α₃.comm_base, ha₃b']
  have hd₃_base : B₃.base.app V₂ d₃ = φ.app V₂ (P.res (C.comp m₁ m₂) x) := by
    dsimp [d₃]
    rw [B₃.base_mul V₂ b₃' _ (by rw [hb₃'_base, B₃.base_inv, hαa₃_base]), hb₃'_base]
  have hg₃d₃ : g₃.toPShHom.app V₂ d₃ = B₄.one V₂ (B₃.base.app V₂ d₃) := by
    dsimp [d₃]
    rw [g₃.map_mul V₂ b₃' _ (by rw [hb₃'_base, B₃.base_inv, hαa₃_base])]
    rw [g₃.map_inv, ← hc3, ha₃f]
    have hg3b3' : g₃.toPShHom.app V₂ b₃' = α₄.toPShHom.app V₂ (A₄.toPSh.res m₂ a₄) := by
      dsimp [b₃']
      rw [B₃.toPSh.res_comp, g₃.toPShHom.nat, g₃.toPShHom.nat, ← ha₄v, ← α₄.toPShHom.nat]
    rw [hg3b3', B₄.mul_right_inv, α₄.comm_base, A₄.base.nat, ha₄b, ← P.res_comp, hd₃_base]
  rcases (heg23 V₂ d₃).mp hg₃d₃ with ⟨b₂, hb₂b, hb₂g⟩
  refine ⟨_, cov_bind (hα₂ V₂ (P.res (C.comp m₁ m₂) x) b₂ (by rw [hb₂b, hd₃_base]))
    (sieve_pullback (C.comp m₁ m₂) hRsieve) ?_, fun W g h => by rw [← C.comp_assoc]; exact h⟩
  intro V₃ m₃ ⟨a₂, ha₂b, ha₂v⟩
  refine ⟨_, C.cov_max V₃, ?_⟩
  intro V₄ m₄ _
  let a₃_new : A₃.toPSh.val V₄ :=
    A₃.mul V₄ (A₃.toPSh.res m₄ (f₂.toPShHom.app V₃ a₂)) (A₃.toPSh.res (C.comp m₃ m₄) a₃)
  refine ⟨a₃_new, ?_, ?_⟩
  · dsimp [a₃_new]
    have hb1 : A₃.base.app V₄ (A₃.toPSh.res m₄ (f₂.toPShHom.app V₃ a₂)) =
        P.res (C.comp (C.comp m₁ m₂) (C.comp m₃ m₄)) x := by
      rw [A₃.base.nat, f₂.comm_base, ha₂b, ← P.res_comp]
      change P.res m₄ (P.res (C.comp (C.comp m₁ m₂) m₃) x) = _
      rw [← P.res_comp, C.comp_assoc]
    have hb2 : A₃.base.app V₄ (A₃.toPSh.res (C.comp m₃ m₄) a₃) =
        P.res (C.comp (C.comp m₁ m₂) (C.comp m₃ m₄)) x := by
      rw [A₃.base.nat, ha₃b', ← P.res_comp]
    rw [A₃.base_mul V₄ _ _ (hb1.trans hb2.symm), hb1]
  · dsimp [a₃_new]
    have hb1 : A₃.base.app V₄ (A₃.toPSh.res m₄ (f₂.toPShHom.app V₃ a₂)) =
        A₃.base.app V₄ (A₃.toPSh.res (C.comp m₃ m₄) a₃) := by
      rw [A₃.base.nat, f₂.comm_base, ha₂b, A₃.base.nat, ha₃b', P.res_comp, P.res_comp]; rfl
    rw [α₃.map_mul V₄ _ _ hb1]
    rw [α₃.toPShHom.nat, hc2, ha₂v, ← g₂.toPShHom.nat, ← B₂.toPSh.res_comp,
        g₂.toPShHom.nat, hb₂g]
    dsimp [d₃]
    rw [B₃.res_mul (C.comp m₃ m₄) b₃' _ (by rw [hb₃'_base, B₃.base_inv, hαa₃_base])]
    rw [B₃.res_inv, α₃.toPShHom.nat, ← α₃.toPShHom.nat]
    have heq_base : B₃.base.app V₄ (B₃.toPSh.res (C.comp m₃ m₄) b₃') =
        B₃.base.app V₄ (α₃.toPShHom.app V₄ (A₃.toPSh.res (C.comp m₃ m₄) a₃)) := by
      rw [B₃.base.nat, hb₃'_base, α₃.comm_base, A₃.base.nat, ha₃b', ← φ.nat]
    rw [grp_mul_inv_cancel_right B₃ V₄ _ _ heq_base]
    dsimp [b₃']
    rw [← B₃.toPSh.res_comp, ← C.comp_assoc]

lemma local_five_lemma_inj
    {C : Site} {P Q : PSh C} {φ : PShHom P Q}
    {A₁ A₂ A₃ A₄ : GrpBundle C P} {B₁ B₂ B₃ B₄ : GrpBundle C Q}
    (f₁ : GrpBundleHom A₁ A₂ (PShHom.id P)) (f₂ : GrpBundleHom A₂ A₃ (PShHom.id P))
    (f₃ : GrpBundleHom A₃ A₄ (PShHom.id P))
    (g₁ : GrpBundleHom B₁ B₂ (PShHom.id Q)) (g₂ : GrpBundleHom B₂ B₃ (PShHom.id Q))
    (g₃ : GrpBundleHom B₃ B₄ (PShHom.id Q))
    (α₁ : GrpBundleHom A₁ B₁ φ) (α₂ : GrpBundleHom A₂ B₂ φ)
    (α₃ : GrpBundleHom A₃ B₃ φ) (α₄ : GrpBundleHom A₄ B₄ φ)
    (hef12 : ExactAt f₁ f₂) (hef23 : ExactAt f₂ f₃)
    (heg12 : ExactAt g₁ g₂)
    (hc1 : ∀ U a, α₂.toPShHom.app U (f₁.toPShHom.app U a) = g₁.toPShHom.app U (α₁.toPShHom.app U a))
    (hc2 : ∀ U a, α₃.toPShHom.app U (f₂.toPShHom.app U a) = g₂.toPShHom.app U (α₂.toPShHom.app U a))
    (hc3 : ∀ U a, α₄.toPShHom.app U (f₃.toPShHom.app U a) = g₃.toPShHom.app U (α₃.toPShHom.app U a))
    (hα₁ : FibLocSurj α₁) (hα₂ : FibLocInj α₂) (hα₄ : FibLocInj α₄) :
    FibLocInj α₃ := by
  intro U a₁ a₂ hbase happ
  have hRsieve : ∀ {V W} (m₁ : C.Hom V U) (m₂ : C.Hom W V),
      A₃.toPSh.res m₁ a₁ = A₃.toPSh.res m₁ a₂ →
      A₃.toPSh.res (C.comp m₁ m₂) a₁ = A₃.toPSh.res (C.comp m₁ m₂) a₂ := by
    intro V W m₁ m₂ h
    rw [A₃.toPSh.res_comp, A₃.toPSh.res_comp, h]
  let a : A₃.toPSh.val U := A₃.mul U a₁ (A₃.inv U a₂)
  have ha_base : A₃.base.app U a = A₃.base.app U a₁ := by
    dsimp [a]; rw [A₃.base_mul U a₁ _ (by rw [A₃.base_inv, hbase])]
  have hα₃a : α₃.toPShHom.app U a = B₃.one U (φ.app U (A₃.base.app U a₁)) := by
    dsimp [a]
    rw [α₃.map_mul U a₁ _ (by rw [A₃.base_inv, hbase])]
    rw [α₃.map_inv, happ, B₃.mul_right_inv, α₃.comm_base, hbase]
  have hf₃a_eq : α₄.toPShHom.app U (f₃.toPShHom.app U a) =
      α₄.toPShHom.app U (A₄.one U (A₃.base.app U a₁)) := by
    rw [hc3, hα₃a, g₃.map_one, α₄.map_one]; rfl
  have hf₃a_base : A₄.base.app U (f₃.toPShHom.app U a) =
      A₄.base.app U (A₄.one U (A₃.base.app U a₁)) := by
    rw [f₃.comm_base, A₄.base_one]; exact ha_base
  refine cov_bind (hα₄ U _ _ hf₃a_base hf₃a_eq) hRsieve ?_
  intro V₁ m₁ hm₁
  have hf₃_res : f₃.toPShHom.app V₁ (A₃.toPSh.res m₁ a) =
      A₄.one V₁ (A₃.base.app V₁ (A₃.toPSh.res m₁ a)) := by
    rw [f₃.toPShHom.nat, hm₁, A₄.res_one, A₃.base.nat, ha_base]
  rcases (hef23 V₁ (A₃.toPSh.res m₁ a)).mp hf₃_res with ⟨a₂', ha₂'b, ha₂'f⟩
  let b₂ : B₂.toPSh.val V₁ := α₂.toPShHom.app V₁ a₂'
  have hb₂g : g₂.toPShHom.app V₁ b₂ = B₃.one V₁ (B₂.base.app V₁ b₂) := by
    dsimp [b₂]
    rw [← hc2, ha₂'f, α₃.toPShHom.nat, hα₃a, B₃.res_one, α₂.comm_base, ha₂'b, A₃.base.nat, ha_base, φ.nat]
  rcases (heg12 V₁ b₂).mp hb₂g with ⟨b₁, hb₁b, hb₁g⟩
  have hb₁_base : B₁.base.app V₁ b₁ = φ.app V₁ (A₃.base.app V₁ (A₃.toPSh.res m₁ a)) := by
    rw [hb₁b, α₂.comm_base, ha₂'b]
  refine ⟨_, cov_bind (hα₁ V₁ _ b₁ hb₁_base) (sieve_pullback m₁ hRsieve) ?_, fun W g h => h⟩
  intro V₂ m₂ ⟨a₁', ha₁'b, ha₁'v⟩
  have hf₁_base : A₂.base.app V₂ (f₁.toPShHom.app V₂ a₁') =
      A₂.base.app V₂ (A₂.toPSh.res m₂ a₂') := by
    rw [f₁.comm_base, ha₁'b, A₂.base.nat, ha₂'b, A₃.base.nat]; rfl
  have hf₁_app : α₂.toPShHom.app V₂ (f₁.toPShHom.app V₂ a₁') =
      α₂.toPShHom.app V₂ (A₂.toPSh.res m₂ a₂') := by
    rw [hc1, ha₁'v, g₁.toPShHom.nat, hb₁g, α₂.toPShHom.nat]
  refine ⟨_, cov_bind (hα₂ V₂ _ _ hf₁_base hf₁_app)
    (sieve_pullback (C.comp m₁ m₂) hRsieve) ?_, fun W g h => by rw [← C.comp_assoc]; exact h⟩
  intro V₃ m₃ hm₃
  refine ⟨_, C.cov_max V₃, ?_⟩
  intro V₄ m₄ _
  have hm₃₄ : A₂.toPSh.res m₄ (A₂.toPSh.res m₃ (f₁.toPShHom.app V₂ a₁')) =
      A₂.toPSh.res m₄ (A₂.toPSh.res m₃ (A₂.toPSh.res m₂ a₂')) := by
    rw [hm₃]
  rw [← A₂.toPSh.res_comp, ← A₂.toPSh.res_comp, ← A₂.toPSh.res_comp] at hm₃₄
  have hx_eq : A₃.toPSh.res (C.comp (C.comp m₁ m₂) (C.comp m₃ m₄)) a =
      f₂.toPShHom.app V₄ (f₁.toPShHom.app V₄ (A₁.toPSh.res (C.comp m₃ m₄) a₁')) := by
    rw [A₃.toPSh.res_comp, A₃.toPSh.res_comp m₁ m₂ a, ← ha₂'f, ← A₃.toPSh.res_comp,
        ← f₂.toPShHom.nat, ← hm₃₄, ← f₁.toPShHom.nat]
  have hres_a : A₃.toPSh.res (C.comp (C.comp m₁ m₂) (C.comp m₃ m₄)) a =
      A₃.one V₄ (A₃.base.app V₄ (A₃.toPSh.res (C.comp (C.comp m₁ m₂) (C.comp m₃ m₄)) a)) := by
    rw [hx_eq, f₂.comm_base]
    exact (hef12 V₄ (f₁.toPShHom.app V₄ (A₁.toPSh.res (C.comp m₃ m₄) a₁'))).mpr
      ⟨A₁.toPSh.res (C.comp m₃ m₄) a₁', (f₁.comm_base V₄ _).symm, rfl⟩
  have ha_mul : A₃.toPSh.res (C.comp (C.comp m₁ m₂) (C.comp m₃ m₄)) a =
      A₃.mul V₄ (A₃.toPSh.res (C.comp (C.comp m₁ m₂) (C.comp m₃ m₄)) a₁)
        (A₃.inv V₄ (A₃.toPSh.res (C.comp (C.comp m₁ m₂) (C.comp m₃ m₄)) a₂)) := by
    dsimp [a]
    rw [A₃.res_mul _ a₁ (A₃.inv U a₂) (by rw [A₃.base_inv, hbase]), A₃.res_inv]
  rw [ha_mul] at hres_a
  have hbase_res : A₃.base.app V₄ (A₃.toPSh.res (C.comp (C.comp m₁ m₂) (C.comp m₃ m₄)) a₁) =
      A₃.base.app V₄ (A₃.toPSh.res (C.comp (C.comp m₁ m₂) (C.comp m₃ m₄)) a₂) := by
    rw [A₃.base.nat, A₃.base.nat, hbase]
  rw [A₃.base_mul V₄ _ _ (by rw [A₃.base_inv]; exact hbase_res)] at hres_a
  exact (grp_mul_inv_eq_one_iff A₃ V₄ _ _ hbase_res).mp hres_a

lemma local_five_lemma
    {C : Site} {P Q : PSh C} {φ : PShHom P Q}
    {A₁ A₂ A₃ A₄ A₅ : GrpBundle C P} {B₁ B₂ B₃ B₄ B₅ : GrpBundle C Q}
    (f₁ : GrpBundleHom A₁ A₂ (PShHom.id P)) (f₂ : GrpBundleHom A₂ A₃ (PShHom.id P))
    (f₃ : GrpBundleHom A₃ A₄ (PShHom.id P)) (f₄ : GrpBundleHom A₄ A₅ (PShHom.id P))
    (g₁ : GrpBundleHom B₁ B₂ (PShHom.id Q)) (g₂ : GrpBundleHom B₂ B₃ (PShHom.id Q))
    (g₃ : GrpBundleHom B₃ B₄ (PShHom.id Q)) (g₄ : GrpBundleHom B₄ B₅ (PShHom.id Q))
    (α₁ : GrpBundleHom A₁ B₁ φ) (α₂ : GrpBundleHom A₂ B₂ φ)
    (α₃ : GrpBundleHom A₃ B₃ φ) (α₄ : GrpBundleHom A₄ B₄ φ)
    (α₅ : GrpBundleHom A₅ B₅ φ)
    (hef12 : ExactAt f₁ f₂) (hef23 : ExactAt f₂ f₃) (hef34 : ExactAt f₃ f₄)
    (heg12 : ExactAt g₁ g₂) (heg23 : ExactAt g₂ g₃) (heg34 : ExactAt g₃ g₄)
    (hc1 : ∀ U a, α₂.toPShHom.app U (f₁.toPShHom.app U a) = g₁.toPShHom.app U (α₁.toPShHom.app U a))
    (hc2 : ∀ U a, α₃.toPShHom.app U (f₂.toPShHom.app U a) = g₂.toPShHom.app U (α₂.toPShHom.app U a))
    (hc3 : ∀ U a, α₄.toPShHom.app U (f₃.toPShHom.app U a) = g₃.toPShHom.app U (α₃.toPShHom.app U a))
    (hc4 : ∀ U a, α₅.toPShHom.app U (f₄.toPShHom.app U a) = g₄.toPShHom.app U (α₄.toPShHom.app U a))
    (hα₁ : FibLocBij α₁) (hα₂ : FibLocBij α₂) (hα₄ : FibLocBij α₄) (hα₅ : FibLocBij α₅) :
    FibLocBij α₃ :=
  ⟨local_five_lemma_surj f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ α₂ α₃ α₄ α₅
    hef34 heg23 heg34 hc2 hc3 hc4 hα₂.1 hα₄.1 hα₅.2,
   local_five_lemma_inj f₁ f₂ f₃ g₁ g₂ g₃ α₁ α₂ α₃ α₄
    hef12 hef23 heg12 hc1 hc2 hc3 hα₁.1 hα₂.2 hα₄.2⟩

structure PullbackElem {C : Site} {P Q : PSh C} (H : GrpBundle C Q) (ψ : PShHom P Q) (U : C.Obj) where
  pt : P.val U
  elem : H.toPSh.val U
  hbase : H.base.app U elem = ψ.app U pt

lemma PullbackElem.ext {C : Site} {P Q : PSh C} {H : GrpBundle C Q} {ψ : PShHom P Q} {U : C.Obj}
    {a b : PullbackElem H ψ U} (h1 : a.pt = b.pt) (h2 : a.elem = b.elem) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

abbrev pullbackPSh {C : Site} {P Q : PSh C} (H : GrpBundle C Q) (ψ : PShHom P Q) : PSh C where
  val := PullbackElem H ψ
  res f a := ⟨P.res f a.pt, H.toPSh.res f a.elem, by rw [H.base.nat, a.hbase, ψ.nat]⟩
  res_id U a := PullbackElem.ext (P.res_id U a.pt) (H.toPSh.res_id U a.elem)
  res_comp f g a := PullbackElem.ext (P.res_comp f g a.pt) (H.toPSh.res_comp f g a.elem)

open Classical in
noncomputable def pullbackMul {C : Site} {P Q : PSh C} (H : GrpBundle C Q) (ψ : PShHom P Q)
    (U : C.Obj) (a b : PullbackElem H ψ U) : PullbackElem H ψ U :=
  if h : a.pt = b.pt then
    ⟨a.pt, H.mul U a.elem b.elem, by
      rw [H.base_mul U a.elem b.elem (by rw [a.hbase, b.hbase, h]), a.hbase]⟩
  else
    ⟨a.pt, H.one U (ψ.app U a.pt), H.base_one U (ψ.app U a.pt)⟩

open Classical in
lemma pullbackMul_pt {C : Site} {P Q : PSh C} (H : GrpBundle C Q) (ψ : PShHom P Q)
    (U : C.Obj) (a b : PullbackElem H ψ U) (hab : a.pt = b.pt) :
    (pullbackMul H ψ U a b).pt = a.pt := by
  dsimp only [pullbackMul]; rw [dif_pos hab]

open Classical in
lemma pullbackMul_elem {C : Site} {P Q : PSh C} (H : GrpBundle C Q) (ψ : PShHom P Q)
    (U : C.Obj) (a b : PullbackElem H ψ U) (hab : a.pt = b.pt) :
    (pullbackMul H ψ U a b).elem = H.mul U a.elem b.elem := by
  dsimp only [pullbackMul]; rw [dif_pos hab]

noncomputable def pullbackGrpBundle {C : Site} {P Q : PSh C} (H : GrpBundle C Q) (ψ : PShHom P Q) : GrpBundle C P where
  toPSh := pullbackPSh H ψ
  base :=
    { app := fun _ a => a.pt
      nat := fun _ _ => rfl }
  one U x := ⟨x, H.one U (ψ.app U x), H.base_one U (ψ.app U x)⟩
  mul := pullbackMul H ψ
  inv U a := ⟨a.pt, H.inv U a.elem, by rw [H.base_inv, a.hbase]⟩
  base_one _ _ := rfl
  base_mul U a b hab := pullbackMul_pt H ψ U a b hab
  base_inv _ _ := rfl
  mul_assoc U a b c hab hbc := by
    change a.pt = b.pt at hab
    change b.pt = c.pt at hbc
    have h1 : (pullbackMul H ψ U a b).pt = c.pt :=
      (pullbackMul_pt H ψ U a b hab).trans (hab.trans hbc)
    have h2 : a.pt = (pullbackMul H ψ U b c).pt :=
      hab.trans (pullbackMul_pt H ψ U b c hbc).symm
    apply PullbackElem.ext
    · rw [pullbackMul_pt H ψ U _ c h1, pullbackMul_pt H ψ U a b hab, pullbackMul_pt H ψ U a _ h2]
    · rw [pullbackMul_elem H ψ U _ c h1, pullbackMul_elem H ψ U a b hab,
          pullbackMul_elem H ψ U a _ h2, pullbackMul_elem H ψ U b c hbc]
      exact H.mul_assoc U a.elem b.elem c.elem (by rw [a.hbase, b.hbase, hab]) (by rw [b.hbase, c.hbase, hbc])
  one_mul U a := by
    let o : PullbackElem H ψ U := ⟨a.pt, H.one U (ψ.app U a.pt), H.base_one U (ψ.app U a.pt)⟩
    apply PullbackElem.ext
    · exact pullbackMul_pt H ψ U o a rfl
    · refine (pullbackMul_elem H ψ U o a rfl).trans ?_
      dsimp only [o]; rw [← a.hbase, H.one_mul]
  mul_one U a := by
    let o : PullbackElem H ψ U := ⟨a.pt, H.one U (ψ.app U a.pt), H.base_one U (ψ.app U a.pt)⟩
    apply PullbackElem.ext
    · exact pullbackMul_pt H ψ U a o rfl
    · refine (pullbackMul_elem H ψ U a o rfl).trans ?_
      dsimp only [o]; rw [← a.hbase, H.mul_one]
  mul_left_inv U a := by
    let ia : PullbackElem H ψ U := ⟨a.pt, H.inv U a.elem, by rw [H.base_inv, a.hbase]⟩
    apply PullbackElem.ext
    · exact pullbackMul_pt H ψ U ia a rfl
    · refine (pullbackMul_elem H ψ U ia a rfl).trans ?_
      dsimp only [ia]; rw [H.mul_left_inv, a.hbase]
  mul_right_inv U a := by
    let ia : PullbackElem H ψ U := ⟨a.pt, H.inv U a.elem, by rw [H.base_inv, a.hbase]⟩
    apply PullbackElem.ext
    · exact pullbackMul_pt H ψ U a ia rfl
    · refine (pullbackMul_elem H ψ U a ia rfl).trans ?_
      dsimp only [ia]; rw [H.mul_right_inv, a.hbase]
  res_one f x := PullbackElem.ext rfl (by dsimp only [pullbackPSh]; rw [H.res_one, ψ.nat])
  res_mul {U V} f a b hab := by
    change a.pt = b.pt at hab
    have hres : P.res f a.pt = P.res f b.pt := congrArg (P.res f) hab
    apply PullbackElem.ext
    · dsimp only [pullbackPSh]; rw [pullbackMul_pt H ψ U a b hab, pullbackMul_pt H ψ V _ _ hres]
    · dsimp only [pullbackPSh]; rw [pullbackMul_elem H ψ U a b hab, pullbackMul_elem H ψ V _ _ hres]
      exact H.res_mul f a.elem b.elem (by rw [a.hbase, b.hbase, hab])
  res_inv f a := PullbackElem.ext rfl (H.res_inv f a.elem)

def constPt0 {C : Site} (P : PSh C) (B : HomotopyData C) : PShHom P B.pi0 where
  app U _ := B.pt0 U
  nat _ _ := (B.res_pt0 _).symm

open Classical in
lemma pullbackGrpBundle_mul_pt {C : Site} {P Q : PSh C} (H : GrpBundle C Q) (ψ : PShHom P Q)
    (U : C.Obj) (a b : (pullbackGrpBundle H ψ).toPSh.val U) (hab : a.pt = b.pt) :
    ((pullbackGrpBundle H ψ).mul U a b).pt = a.pt := by
  dsimp only [pullbackGrpBundle, pullbackMul]
  rw [dif_pos hab]

open Classical in
lemma pullbackGrpBundle_mul_elem {C : Site} {P Q : PSh C} (H : GrpBundle C Q) (ψ : PShHom P Q)
    (U : C.Obj) (a b : (pullbackGrpBundle H ψ).toPSh.val U) (hab : a.pt = b.pt) :
    ((pullbackGrpBundle H ψ).mul U a b).elem = H.mul U a.elem b.elem := by
  dsimp only [pullbackGrpBundle, pullbackMul]
  rw [dif_pos hab]

def pullbackPushP {C : Site} {F' E B : HomotopyData C} (S : KanFibSeq F' E B) (m : Nat) :
    GrpBundleHom (pullbackGrpBundle (E.pi m) S.i.f0)
      (pullbackGrpBundle (B.pi m) (constPt0 F'.pi0 B)) (PShHom.id F'.pi0) where
  toPShHom :=
    { app := fun U a =>
        ⟨a.pt, (S.p.fn m).toPShHom.app U a.elem, by
          rw [(S.p.fn m).comm_base, a.hbase, S.p_comp_i_f0]; rfl⟩
      nat := fun f a => PullbackElem.ext rfl ((S.p.fn m).toPShHom.nat f a.elem) }
  comm_base _ _ := rfl
  map_one U x := PullbackElem.ext rfl (by
    change (S.p.fn m).toPShHom.app U ((E.pi m).one U (S.i.f0.app U x)) = (B.pi m).one U (B.pt0 U)
    rw [(S.p.fn m).map_one, S.p_comp_i_f0])
  map_mul U a b hab := by
    change a.pt = b.pt at hab
    apply PullbackElem.ext
    · change ((pullbackGrpBundle (E.pi m) S.i.f0).mul U a b).pt =
        ((pullbackGrpBundle (B.pi m) (constPt0 F'.pi0 B)).mul U _ _).pt
      rw [pullbackGrpBundle_mul_pt (E.pi m) S.i.f0 U a b hab]
      rw [pullbackGrpBundle_mul_pt (B.pi m) (constPt0 F'.pi0 B) U _ _ hab]
    · change (S.p.fn m).toPShHom.app U ((pullbackGrpBundle (E.pi m) S.i.f0).mul U a b).elem =
        ((pullbackGrpBundle (B.pi m) (constPt0 F'.pi0 B)).mul U _ _).elem
      rw [pullbackGrpBundle_mul_elem (E.pi m) S.i.f0 U a b hab]
      rw [pullbackGrpBundle_mul_elem (B.pi m) (constPt0 F'.pi0 B) U _ _ hab]
      exact (S.p.fn m).map_mul U a.elem b.elem (by rw [a.hbase, b.hbase, hab])
  map_inv U a := PullbackElem.ext rfl ((S.p.fn m).map_inv U a.elem)

def pullbackConn {C : Site} {F' E B : HomotopyData C} (S : KanFibSeq F' E B) (k : Nat) :
    GrpBundleHom (pullbackGrpBundle (B.pi (k + 1)) (constPt0 F'.pi0 B)) (F'.pi k) (PShHom.id F'.pi0) where
  toPShHom :=
    { app := fun U a => S.conn k U a.pt a.elem a.hbase
      nat := fun f a => (S.conn_nat k f a.pt a.elem a.hbase).symm }
  comm_base U a := S.conn_base k U a.pt a.elem a.hbase
  map_one U x := S.conn_one k U x
  map_mul U a b hab := by
    change a.pt = b.pt at hab
    rcases a with ⟨pt1, e1, h1⟩
    rcases b with ⟨pt2, e2, h2⟩
    dsimp only at hab
    subst hab
    have hpt : ((pullbackGrpBundle (B.pi (k + 1)) (constPt0 F'.pi0 B)).mul U
        ⟨pt1, e1, h1⟩ ⟨pt1, e2, h2⟩).pt = pt1 :=
      pullbackGrpBundle_mul_pt (B.pi (k + 1)) (constPt0 F'.pi0 B) U ⟨pt1, e1, h1⟩ ⟨pt1, e2, h2⟩ rfl
    have helem : ((pullbackGrpBundle (B.pi (k + 1)) (constPt0 F'.pi0 B)).mul U
        ⟨pt1, e1, h1⟩ ⟨pt1, e2, h2⟩).elem = (B.pi (k + 1)).mul U e1 e2 :=
      pullbackGrpBundle_mul_elem (B.pi (k + 1)) (constPt0 F'.pi0 B) U ⟨pt1, e1, h1⟩ ⟨pt1, e2, h2⟩ rfl
    have hcongr : ∀ (x : F'.pi0.val U) (e : (B.pi (k + 1)).toPSh.val U)
        (he : (B.pi (k + 1)).base.app U e = (constPt0 F'.pi0 B).app U x)
        (he' : (B.pi (k + 1)).base.app U ((B.pi (k + 1)).mul U e1 e2) = B.pt0 U),
        x = pt1 → e = (B.pi (k + 1)).mul U e1 e2 →
        S.conn k U x e he = S.conn k U pt1 ((B.pi (k + 1)).mul U e1 e2) he' := by
      rintro _ _ _ _ rfl rfl; rfl
    exact (hcongr _ _ _ (by
      rw [(B.pi (k + 1)).base_mul U e1 e2 (h1.trans h2.symm)]
      exact h1) hpt helem).trans
      (S.conn_mul k U pt1 e1 e2 h1 h2)
  map_inv U a := S.conn_inv k U a.pt a.elem a.hbase

def pullbackPushI {C : Site} {F' E B : HomotopyData C} (S : KanFibSeq F' E B) (k : Nat) :
    GrpBundleHom (F'.pi k) (pullbackGrpBundle (E.pi k) S.i.f0) (PShHom.id F'.pi0) where
  toPShHom :=
    { app := fun U a => ⟨(F'.pi k).base.app U a, (S.i.fn k).toPShHom.app U a, (S.i.fn k).comm_base U a⟩
      nat := fun f a => PullbackElem.ext ((F'.pi k).base.nat f a) ((S.i.fn k).toPShHom.nat f a) }
  comm_base _ _ := rfl
  map_one U x := PullbackElem.ext ((F'.pi k).base_one U x) (by
    change (S.i.fn k).toPShHom.app U ((F'.pi k).one U x) = (E.pi k).one U (S.i.f0.app U x)
    rw [(S.i.fn k).map_one])
  map_mul U a b hab := by
    apply PullbackElem.ext
    · change (F'.pi k).base.app U ((F'.pi k).mul U a b) =
        ((pullbackGrpBundle (E.pi k) S.i.f0).mul U _ _).pt
      rw [pullbackGrpBundle_mul_pt _ _ U _ _ hab, (F'.pi k).base_mul U a b hab]
    · change (S.i.fn k).toPShHom.app U ((F'.pi k).mul U a b) =
        ((pullbackGrpBundle (E.pi k) S.i.f0).mul U _ _).elem
      rw [pullbackGrpBundle_mul_elem _ _ U _ _ hab]
      exact (S.i.fn k).map_mul U a b hab
  map_inv U a := PullbackElem.ext ((F'.pi k).base_inv U a) ((S.i.fn k).map_inv U a)

def pullbackMapE {C : Site} {F₁ E₁ B₁ F₂ E₂ B₂ : HomotopyData C}
    {S₁ : KanFibSeq F₁ E₁ B₁} {S₂ : KanFibSeq F₂ E₂ B₂} (M : KanFibSeqMap S₁ S₂) (m : Nat) :
    GrpBundleHom (pullbackGrpBundle (E₁.pi m) S₁.i.f0)
      (pullbackGrpBundle (E₂.pi m) S₂.i.f0) M.f.f0 where
  toPShHom :=
    { app := fun U a =>
        ⟨M.f.f0.app U a.pt, (M.g.fn m).toPShHom.app U a.elem, by
          rw [(M.g.fn m).comm_base, a.hbase, M.comm_i_f0]⟩
      nat := fun f a => PullbackElem.ext (M.f.f0.nat f a.pt) ((M.g.fn m).toPShHom.nat f a.elem) }
  comm_base _ _ := rfl
  map_one U x := PullbackElem.ext rfl (by
    change (M.g.fn m).toPShHom.app U ((E₁.pi m).one U (S₁.i.f0.app U x)) =
      (E₂.pi m).one U (S₂.i.f0.app U (M.f.f0.app U x))
    rw [(M.g.fn m).map_one, M.comm_i_f0])
  map_mul U a b hab := by
    change a.pt = b.pt at hab
    have hmap : M.f.f0.app U a.pt = M.f.f0.app U b.pt := congrArg (M.f.f0.app U) hab
    apply PullbackElem.ext
    · change M.f.f0.app U ((pullbackGrpBundle (E₁.pi m) S₁.i.f0).mul U a b).pt =
        ((pullbackGrpBundle (E₂.pi m) S₂.i.f0).mul U _ _).pt
      rw [pullbackGrpBundle_mul_pt _ _ U a b hab, pullbackGrpBundle_mul_pt _ _ U _ _ hmap]
    · change (M.g.fn m).toPShHom.app U ((pullbackGrpBundle (E₁.pi m) S₁.i.f0).mul U a b).elem =
        ((pullbackGrpBundle (E₂.pi m) S₂.i.f0).mul U _ _).elem
      rw [pullbackGrpBundle_mul_elem _ _ U a b hab, pullbackGrpBundle_mul_elem _ _ U _ _ hmap]
      exact (M.g.fn m).map_mul U a.elem b.elem (by rw [a.hbase, b.hbase, hab])
  map_inv U a := PullbackElem.ext rfl ((M.g.fn m).map_inv U a.elem)

def pullbackMapB {C : Site} {F₁ E₁ B₁ F₂ E₂ B₂ : HomotopyData C}
    {S₁ : KanFibSeq F₁ E₁ B₁} {S₂ : KanFibSeq F₂ E₂ B₂} (M : KanFibSeqMap S₁ S₂) (m : Nat) :
    GrpBundleHom (pullbackGrpBundle (B₁.pi m) (constPt0 F₁.pi0 B₁))
      (pullbackGrpBundle (B₂.pi m) (constPt0 F₂.pi0 B₂)) M.f.f0 where
  toPShHom :=
    { app := fun U a =>
        ⟨M.f.f0.app U a.pt, (M.h.fn m).toPShHom.app U a.elem, by
          change (B₂.pi m).base.app U ((M.h.fn m).toPShHom.app U a.elem) = B₂.pt0 U
          rw [(M.h.fn m).comm_base, a.hbase]
          change M.h.f0.app U (B₁.pt0 U) = B₂.pt0 U
          exact M.h.map_pt0 U⟩
      nat := fun f a => PullbackElem.ext (M.f.f0.nat f a.pt) ((M.h.fn m).toPShHom.nat f a.elem) }
  comm_base _ _ := rfl
  map_one U x := PullbackElem.ext rfl (by
    change (M.h.fn m).toPShHom.app U ((B₁.pi m).one U (B₁.pt0 U)) = (B₂.pi m).one U (B₂.pt0 U)
    rw [(M.h.fn m).map_one, M.h.map_pt0])
  map_mul U a b hab := by
    change a.pt = b.pt at hab
    have hmap : M.f.f0.app U a.pt = M.f.f0.app U b.pt := congrArg (M.f.f0.app U) hab
    apply PullbackElem.ext
    · change M.f.f0.app U ((pullbackGrpBundle (B₁.pi m) (constPt0 F₁.pi0 B₁)).mul U a b).pt =
        ((pullbackGrpBundle (B₂.pi m) (constPt0 F₂.pi0 B₂)).mul U _ _).pt
      rw [pullbackGrpBundle_mul_pt _ _ U a b hab, pullbackGrpBundle_mul_pt _ _ U _ _ hmap]
    · change (M.h.fn m).toPShHom.app U ((pullbackGrpBundle (B₁.pi m) (constPt0 F₁.pi0 B₁)).mul U a b).elem =
        ((pullbackGrpBundle (B₂.pi m) (constPt0 F₂.pi0 B₂)).mul U _ _).elem
      rw [pullbackGrpBundle_mul_elem _ _ U a b hab, pullbackGrpBundle_mul_elem _ _ U _ _ hmap]
      exact (M.h.fn m).map_mul U a.elem b.elem (by rw [a.hbase, b.hbase, hab])
  map_inv U a := PullbackElem.ext rfl ((M.h.fn m).map_inv U a.elem)

lemma fibLocBij_pullbackMapE {C : Site} {F₁ E₁ B₁ F₂ E₂ B₂ : HomotopyData C}
    {S₁ : KanFibSeq F₁ E₁ B₁} {S₂ : KanFibSeq F₂ E₂ B₂} (M : KanFibSeqMap S₁ S₂) (m : Nat)
    (hg : FibLocBij (M.g.fn m)) :
    FibLocBij (pullbackMapE M m) := by
  constructor
  · intro U x b hb
    change b.pt = M.f.f0.app U x at hb
    have hb_base : (E₂.pi m).base.app U b.elem = M.g.f0.app U (S₁.i.f0.app U x) := by
      rw [b.hbase, hb, M.comm_i_f0]
    refine cov_mono_sieve (hg.1 U (S₁.i.f0.app U x) b.elem hb_base) ?_ ?_
    · intro V f ⟨e, heb, hev⟩
      refine ⟨⟨F₁.pi0.res f x, e, by rw [heb, S₁.i.f0.nat]⟩, rfl, ?_⟩
      exact PullbackElem.ext (by change M.f.f0.app V (F₁.pi0.res f x) = F₂.pi0.res f b.pt; rw [hb, M.f.f0.nat]) hev
    · intro V W f g ⟨a, hab, hav⟩
      refine ⟨(pullbackGrpBundle (E₁.pi m) S₁.i.f0).toPSh.res g a, ?_, ?_⟩
      · rw [(pullbackGrpBundle (E₁.pi m) S₁.i.f0).base.nat, hab, F₁.pi0.res_comp]
      · rw [(pullbackMapE M m).toPShHom.nat, hav, (pullbackGrpBundle (E₂.pi m) S₂.i.f0).toPSh.res_comp]
  · intro U a₁ a₂ hbase happ
    change a₁.pt = a₂.pt at hbase
    have hebase : (E₁.pi m).base.app U a₁.elem = (E₁.pi m).base.app U a₂.elem := by
      rw [a₁.hbase, a₂.hbase, hbase]
    have heapp : (M.g.fn m).toPShHom.app U a₁.elem = (M.g.fn m).toPShHom.app U a₂.elem :=
      congrArg PullbackElem.elem happ
    refine cov_mono_sieve (hg.2 U a₁.elem a₂.elem hebase heapp) ?_ ?_
    · intro V f hf
      exact PullbackElem.ext (by change F₁.pi0.res f a₁.pt = F₁.pi0.res f a₂.pt; rw [hbase]) hf
    · intro V W f g h
      rw [(pullbackGrpBundle (E₁.pi m) S₁.i.f0).toPSh.res_comp,
          (pullbackGrpBundle (E₁.pi m) S₁.i.f0).toPSh.res_comp, h]

lemma fibLocBij_pullbackMapB {C : Site} {F₁ E₁ B₁ F₂ E₂ B₂ : HomotopyData C}
    {S₁ : KanFibSeq F₁ E₁ B₁} {S₂ : KanFibSeq F₂ E₂ B₂} (M : KanFibSeqMap S₁ S₂) (m : Nat)
    (hh : FibLocBij (M.h.fn m)) :
    FibLocBij (pullbackMapB M m) := by
  constructor
  · intro U x b hb
    change b.pt = M.f.f0.app U x at hb
    have hb_base : (B₂.pi m).base.app U b.elem = M.h.f0.app U (B₁.pt0 U) := by
      rw [b.hbase, M.h.map_pt0]; rfl
    refine cov_mono_sieve (hh.1 U (B₁.pt0 U) b.elem hb_base) ?_ ?_
    · intro V f ⟨b', hbb', hbv'⟩
      refine ⟨⟨F₁.pi0.res f x, b', by rw [hbb', B₁.res_pt0]; rfl⟩, rfl, ?_⟩
      exact PullbackElem.ext (by change M.f.f0.app V (F₁.pi0.res f x) = F₂.pi0.res f b.pt; rw [hb, M.f.f0.nat]) hbv'
    · intro V W f g ⟨a, hab, hav⟩
      refine ⟨(pullbackGrpBundle (B₁.pi m) (constPt0 F₁.pi0 B₁)).toPSh.res g a, ?_, ?_⟩
      · rw [(pullbackGrpBundle (B₁.pi m) (constPt0 F₁.pi0 B₁)).base.nat, hab, F₁.pi0.res_comp]
      · rw [(pullbackMapB M m).toPShHom.nat, hav,
            (pullbackGrpBundle (B₂.pi m) (constPt0 F₂.pi0 B₂)).toPSh.res_comp]
  · intro U a₁ a₂ hbase happ
    change a₁.pt = a₂.pt at hbase
    have hebase : (B₁.pi m).base.app U a₁.elem = (B₁.pi m).base.app U a₂.elem := by
      rw [a₁.hbase, a₂.hbase]; rfl
    have heapp : (M.h.fn m).toPShHom.app U a₁.elem = (M.h.fn m).toPShHom.app U a₂.elem :=
      congrArg PullbackElem.elem happ
    refine cov_mono_sieve (hh.2 U a₁.elem a₂.elem hebase heapp) ?_ ?_
    · intro V f hf
      exact PullbackElem.ext (by change F₁.pi0.res f a₁.pt = F₁.pi0.res f a₂.pt; rw [hbase]) hf
    · intro V W f g h
      rw [(pullbackGrpBundle (B₁.pi m) (constPt0 F₁.pi0 B₁)).toPSh.res_comp,
          (pullbackGrpBundle (B₁.pi m) (constPt0 F₁.pi0 B₁)).toPSh.res_comp, h]

lemma exact_PB_conn {C : Site} {F' E B : HomotopyData C} (S : KanFibSeq F' E B) (k : Nat) :
    ExactAt (pullbackPushP S (k + 1)) (pullbackConn S k) := by
  intro U ⟨x, b, hb⟩
  constructor
  · intro h
    rcases (S.exact_B k U x b hb).mp h with ⟨e, heb, hep⟩
    exact ⟨⟨x, e, heb⟩, rfl, PullbackElem.ext rfl hep⟩
  · rintro ⟨⟨x', e, heb⟩, hx, he⟩
    change x' = x at hx
    subst hx
    have hep : (S.p.fn (k + 1)).toPShHom.app U e = b := congrArg PullbackElem.elem he
    exact (S.exact_B k U x' b hb).mpr ⟨e, heb, hep⟩

lemma exact_conn_I {C : Site} {F' E B : HomotopyData C} (S : KanFibSeq F' E B) (k : Nat) :
    ExactAt (pullbackConn S k) (pullbackPushI S k) := by
  intro U a
  constructor
  · intro h
    have hi : (S.i.fn k).toPShHom.app U a = (E.pi k).one U (S.i.f0.app U ((F'.pi k).base.app U a)) :=
      congrArg PullbackElem.elem h
    rcases (S.exact_F k U a).mp hi with ⟨b, hb, hconn⟩
    exact ⟨⟨(F'.pi k).base.app U a, b, hb⟩, rfl, hconn⟩
  · rintro ⟨⟨x, b, hb⟩, hx, hconn⟩
    change x = (F'.pi k).base.app U a at hx
    subst hx
    have hi := (S.exact_F k U a).mpr ⟨b, hb, hconn⟩
    exact PullbackElem.ext rfl hi

lemma exact_I_P {C : Site} {F' E B : HomotopyData C} (S : KanFibSeq F' E B) (k : Nat) :
    ExactAt (pullbackPushI S k) (pullbackPushP S k) := by
  intro U ⟨x, e, he⟩
  constructor
  · intro h
    have hp : (S.p.fn k).toPShHom.app U e = (B.pi k).one U (B.pt0 U) :=
      congrArg PullbackElem.elem h
    rcases (S.exact_E k U x e he).mp hp with ⟨a, hab, hai⟩
    exact ⟨a, hab, PullbackElem.ext hab hai⟩
  · rintro ⟨a, hab, ha⟩
    change (F'.pi k).base.app U a = x at hab
    have hai : (S.i.fn k).toPShHom.app U a = e := congrArg PullbackElem.elem ha
    have hp := (S.exact_E k U x e he).mpr ⟨a, hab, hai⟩
    exact PullbackElem.ext rfl hp

lemma kanFibSeqMap_locBij_f0_surj
    {C : Site} {F' E B Ftilde Etilde Btilde : HomotopyData C}
    {S₁ : KanFibSeq F' E B} {S₂ : KanFibSeq Ftilde Etilde Btilde}
    (M : KanFibSeqMap S₁ S₂)
    (hg : LocWeakEquiv M.g) (hh : LocWeakEquiv M.h) :
    LocSurj M.f.f0 := by
  intro U y
  have hRsieve : ∀ {V W} (m₁ : C.Hom V U) (m₂ : C.Hom W V),
      (∃ x : F'.pi0.val V, M.f.f0.app V x = Ftilde.pi0.res m₁ y) →
      (∃ x : F'.pi0.val W, M.f.f0.app W x = Ftilde.pi0.res (C.comp m₁ m₂) y) := by
    intro V W m₁ m₂ ⟨x, hx⟩
    refine ⟨F'.pi0.res m₂ x, ?_⟩
    rw [M.f.f0.nat, hx, Ftilde.pi0.res_comp]
  refine cov_bind (hg.1.1 U (S₂.i.f0.app U y)) hRsieve ?_
  intro V₁ m₁ ⟨e₁, he₁⟩
  have hpe₁ : M.h.f0.app V₁ (S₁.p.f0.app V₁ e₁) = M.h.f0.app V₁ (B.pt0 V₁) := by
    rw [M.comm_p_f0, he₁, ← S₂.i.f0.nat, S₂.p_comp_i_f0, M.h.map_pt0]
  refine ⟨_, cov_bind (hh.1.2 V₁ _ _ hpe₁) (sieve_pullback m₁ hRsieve) ?_, fun W g h => h⟩
  intro V₂ m₂ hm₂
  have hp_pt0 : S₁.p.f0.app V₂ (E.pi0.res m₂ e₁) = B.pt0 V₂ := by
    rw [S₁.p.f0.nat, hm₂, B.res_pt0]
  rcases (S₁.im_eq_ker V₂ (E.pi0.res m₂ e₁)).mp hp_pt0 with ⟨x₁, hx₁⟩
  let y₂ : Ftilde.pi0.val V₂ := Ftilde.pi0.res (C.comp m₁ m₂) y
  have him_eq : S₂.i.f0.app V₂ (M.f.f0.app V₂ x₁) = S₂.i.f0.app V₂ y₂ := by
    dsimp [y₂]
    rw [← M.comm_i_f0, hx₁, M.g.f0.nat, he₁, ← Etilde.pi0.res_comp, S₂.i.f0.nat]
  rcases (S₂.same_im_iff_orbit V₂ (M.f.f0.app V₂ x₁) y₂).mp him_eq with ⟨γtilde, hγtilde, hact⟩
  have hγ_base : (Btilde.pi 0).base.app V₂ γtilde = M.h.f0.app V₂ (B.pt0 V₂) := by
    rw [hγtilde, M.h.map_pt0]
  refine ⟨_, cov_bind ((hh.2 0).1 V₂ (B.pt0 V₂) γtilde hγ_base)
    (sieve_pullback (C.comp m₁ m₂) hRsieve) ?_, fun W g h => by rw [← C.comp_assoc]; exact h⟩
  intro V₃ m₃ ⟨γ, hγb, hγv⟩
  refine ⟨_, C.cov_max V₃, ?_⟩
  intro V₄ m₄ _
  let γ' : (B.pi 0).toPSh.val V₄ := (B.pi 0).toPSh.res m₄ γ
  have hγ'b : (B.pi 0).base.app V₄ γ' = B.pt0 V₄ := by
    dsimp [γ']; rw [(B.pi 0).base.nat, hγb, B.res_pt0, B.res_pt0]
  refine ⟨S₁.act V₄ γ' hγ'b (F'.pi0.res (C.comp m₃ m₄) x₁), ?_⟩
  rw [M.comm_act]
  have hγ'v : (M.h.fn 0).toPShHom.app V₄ γ' = (Btilde.pi 0).toPSh.res (C.comp m₃ m₄) γtilde := by
    dsimp [γ']; rw [(M.h.fn 0).toPShHom.nat, hγv, (Btilde.pi 0).toPSh.res_comp]
  have hact_nat := S₂.act_nat (C.comp m₃ m₄) γtilde hγtilde (M.f.f0.app V₂ x₁)
  rw [hact] at hact_nat
  have hact_eq : S₂.act V₄ ((M.h.fn 0).toPShHom.app V₄ γ')
      (by rw [(M.h.fn 0).comm_base, hγ'b, M.h.map_pt0])
      (M.f.f0.app V₄ (F'.pi0.res (C.comp m₃ m₄) x₁)) =
      S₂.act V₄ ((Btilde.pi 0).toPSh.res (C.comp m₃ m₄) γtilde)
        (by rw [(Btilde.pi 0).base.nat, hγtilde, Btilde.res_pt0])
        (Ftilde.pi0.res (C.comp m₃ m₄) (M.f.f0.app V₂ x₁)) := by
    rw [M.f.f0.nat (C.comp m₃ m₄) x₁]
    have hcongr : ∀ (g₁ g₂ : (Btilde.pi 0).toPSh.val V₄)
        (hg₁ : (Btilde.pi 0).base.app V₄ g₁ = Btilde.pt0 V₄)
        (hg₂ : (Btilde.pi 0).base.app V₄ g₂ = Btilde.pt0 V₄),
        g₁ = g₂ →
        S₂.act V₄ g₁ hg₁ (Ftilde.pi0.res (C.comp m₃ m₄) (M.f.f0.app V₂ x₁)) =
        S₂.act V₄ g₂ hg₂ (Ftilde.pi0.res (C.comp m₃ m₄) (M.f.f0.app V₂ x₁)) := by
      rintro _ _ _ _ rfl; rfl
    exact hcongr _ _ _ _ hγ'v
  calc S₂.act V₄ ((M.h.fn 0).toPShHom.app V₄ γ') _ (M.f.f0.app V₄ (F'.pi0.res (C.comp m₃ m₄) x₁))
      = S₂.act V₄ ((Btilde.pi 0).toPSh.res (C.comp m₃ m₄) γtilde)
          (by rw [(Btilde.pi 0).base.nat, hγtilde, Btilde.res_pt0])
          (Ftilde.pi0.res (C.comp m₃ m₄) (M.f.f0.app V₂ x₁)) := hact_eq
    _ = Ftilde.pi0.res (C.comp m₃ m₄) y₂ := hact_nat.symm
    _ = Ftilde.pi0.res (C.comp (C.comp m₁ m₂) (C.comp m₃ m₄)) y := by
          dsimp [y₂]; rw [← Ftilde.pi0.res_comp]

lemma kanFibSeqMap_locBij_f0_inj
    {C : Site} {F' E B Ftilde Etilde Btilde : HomotopyData C}
    {S₁ : KanFibSeq F' E B} {S₂ : KanFibSeq Ftilde Etilde Btilde}
    (M : KanFibSeqMap S₁ S₂)
    (hg : LocWeakEquiv M.g) (hh : LocWeakEquiv M.h) :
    LocInj M.f.f0 := by
  intro U x₁ x₂ hfx
  have hRsieve : ∀ {V W} (m₁ : C.Hom V U) (m₂ : C.Hom W V),
      F'.pi0.res m₁ x₁ = F'.pi0.res m₁ x₂ →
      F'.pi0.res (C.comp m₁ m₂) x₁ = F'.pi0.res (C.comp m₁ m₂) x₂ := by
    intro V W m₁ m₂ h
    rw [F'.pi0.res_comp, F'.pi0.res_comp, h]
  have hgx : M.g.f0.app U (S₁.i.f0.app U x₁) = M.g.f0.app U (S₁.i.f0.app U x₂) := by
    rw [M.comm_i_f0, M.comm_i_f0, hfx]
  refine cov_bind (hg.1.2 U _ _ hgx) hRsieve ?_
  intro V₁ m₁ hm₁
  have him : S₁.i.f0.app V₁ (F'.pi0.res m₁ x₁) = S₁.i.f0.app V₁ (F'.pi0.res m₁ x₂) := by
    rw [S₁.i.f0.nat, S₁.i.f0.nat, hm₁]
  rcases (S₁.same_im_iff_orbit V₁ (F'.pi0.res m₁ x₁) (F'.pi0.res m₁ x₂)).mp him with ⟨γ, hγ, hact⟩
  let γtilde : (Btilde.pi 0).toPSh.val V₁ := (M.h.fn 0).toPShHom.app V₁ γ
  have hγtilde : (Btilde.pi 0).base.app V₁ γtilde = Btilde.pt0 V₁ := by
    dsimp [γtilde]; rw [(M.h.fn 0).comm_base, hγ, M.h.map_pt0]
  have hstab : S₂.act V₁ γtilde hγtilde (M.f.f0.app V₁ (F'.pi0.res m₁ x₁)) =
      M.f.f0.app V₁ (F'.pi0.res m₁ x₁) := by
    dsimp [γtilde]
    rw [← M.comm_act V₁ γ hγ, hact, M.f.f0.nat, M.f.f0.nat, hfx]
  rcases (S₂.stab_eq_im V₁ (M.f.f0.app V₁ (F'.pi0.res m₁ x₁)) γtilde hγtilde).mp hstab with
    ⟨etilde, hetilde_b, hetilde_p⟩
  have hetilde_b' : (Etilde.pi 0).base.app V₁ etilde = M.g.f0.app V₁ (S₁.i.f0.app V₁ (F'.pi0.res m₁ x₁)) := by
    rw [hetilde_b, M.comm_i_f0]
  refine ⟨_, cov_bind ((hg.2 0).1 V₁ (S₁.i.f0.app V₁ (F'.pi0.res m₁ x₁)) etilde hetilde_b')
    (sieve_pullback m₁ hRsieve) ?_, fun W g h => h⟩
  intro V₂ m₂ ⟨e, heb, hev⟩
  have hpe_base : (B.pi 0).base.app V₂ ((S₁.p.fn 0).toPShHom.app V₂ e) =
      (B.pi 0).base.app V₂ ((B.pi 0).toPSh.res m₂ γ) := by
    rw [(S₁.p.fn 0).comm_base, heb, ← S₁.i.f0.nat, S₁.p_comp_i_f0, (B.pi 0).base.nat, hγ, B.res_pt0]
  have hpe_app : (M.h.fn 0).toPShHom.app V₂ ((S₁.p.fn 0).toPShHom.app V₂ e) =
      (M.h.fn 0).toPShHom.app V₂ ((B.pi 0).toPSh.res m₂ γ) := by
    rw [M.comm_p_fn, hev, (S₂.p.fn 0).toPShHom.nat, hetilde_p]
    dsimp [γtilde]
    rw [(M.h.fn 0).toPShHom.nat]
  refine ⟨_, cov_bind ((hh.2 0).2 V₂ _ _ hpe_base hpe_app)
    (sieve_pullback (C.comp m₁ m₂) hRsieve) ?_, fun W g h => by rw [← C.comp_assoc]; exact h⟩
  intro V₃ m₃ hm₃
  refine ⟨_, C.cov_max V₃, ?_⟩
  intro V₄ m₄ _
  let m34 := C.comp m₃ m₄
  let m234 := C.comp m₂ m34
  let m1234 := C.comp (C.comp m₁ m₂) m34
  have hm1234_eq : m1234 = C.comp m₁ m234 := by
    dsimp [m1234, m234, m34]; exact C.comp_assoc m₁ m₂ m34
  let γ₄ : (B.pi 0).toPSh.val V₄ := (B.pi 0).toPSh.res m234 γ
  have hγ₄ : (B.pi 0).base.app V₄ γ₄ = B.pt0 V₄ := by
    dsimp [γ₄]; rw [(B.pi 0).base.nat, hγ, B.res_pt0]
  have hpe₄ : (S₁.p.fn 0).toPShHom.app V₄ ((E.pi 0).toPSh.res m34 e) = γ₄ := by
    dsimp [γ₄, m234, m34]
    rw [(S₁.p.fn 0).toPShHom.nat, (B.pi 0).toPSh.res_comp, hm₃,
        ← (B.pi 0).toPSh.res_comp, ← (B.pi 0).toPSh.res_comp]
  have he₄_base : (E.pi 0).base.app V₄ ((E.pi 0).toPSh.res m34 e) =
      S₁.i.f0.app V₄ (F'.pi0.res m1234 x₁) := by
    rw [(E.pi 0).base.nat, heb, ← S₁.i.f0.nat, ← F'.pi0.res_comp,
        ← S₁.i.f0.nat, ← F'.pi0.res_comp]
  have hstab₄ : S₁.act V₄ γ₄ hγ₄ (F'.pi0.res m1234 x₁) = F'.pi0.res m1234 x₁ :=
    (S₁.stab_eq_im V₄ (F'.pi0.res m1234 x₁) γ₄ hγ₄).mpr ⟨_, he₄_base, hpe₄⟩
  have hact_nat := S₁.act_nat m234 γ hγ (F'.pi0.res m₁ x₁)
  rw [hact] at hact_nat
  have hact_eq : S₁.act V₄ γ₄ hγ₄ (F'.pi0.res m1234 x₁) = F'.pi0.res m1234 x₂ := by
    dsimp [γ₄]
    calc S₁.act V₄ ((B.pi 0).toPSh.res m234 γ) hγ₄ (F'.pi0.res m1234 x₁)
        = S₁.act V₄ ((B.pi 0).toPSh.res m234 γ) _ (F'.pi0.res m234 (F'.pi0.res m₁ x₁)) := by
            congr 1
            rw [← F'.pi0.res_comp, hm1234_eq]
      _ = F'.pi0.res m234 (F'.pi0.res m₁ x₂) := hact_nat.symm
      _ = F'.pi0.res m1234 x₂ := by rw [← F'.pi0.res_comp, hm1234_eq]
  exact hstab₄.symm.trans hact_eq

lemma kanFibSeqMap_locWeakEquiv
    {C : Site} {F' E B Ftilde Etilde Btilde : HomotopyData C}
    {S₁ : KanFibSeq F' E B} {S₂ : KanFibSeq Ftilde Etilde Btilde}
    (M : KanFibSeqMap S₁ S₂)
    (hg : LocWeakEquiv M.g) (hh : LocWeakEquiv M.h) :
    LocWeakEquiv M.f := by
  refine ⟨⟨kanFibSeqMap_locBij_f0_surj M hg hh, kanFibSeqMap_locBij_f0_inj M hg hh⟩, ?_⟩
  intro k
  exact local_five_lemma
    (pullbackPushP S₁ (k + 1)) (pullbackConn S₁ k) (pullbackPushI S₁ k) (pullbackPushP S₁ k)
    (pullbackPushP S₂ (k + 1)) (pullbackConn S₂ k) (pullbackPushI S₂ k) (pullbackPushP S₂ k)
    (pullbackMapE M (k + 1)) (pullbackMapB M (k + 1)) (M.f.fn k) (pullbackMapE M k) (pullbackMapB M k)
    (exact_PB_conn S₁ k) (exact_conn_I S₁ k) (exact_I_P S₁ k)
    (exact_PB_conn S₂ k) (exact_conn_I S₂ k) (exact_I_P S₂ k)
    (fun U a => PullbackElem.ext rfl (M.comm_p_fn (k + 1) U a.elem))
    (fun U a => M.comm_conn k U a.pt a.elem a.hbase)
    (fun U a => PullbackElem.ext ((M.f.fn k).comm_base U a).symm (M.comm_i_fn k U a))
    (fun U a => PullbackElem.ext rfl (M.comm_p_fn k U a.elem))
    (fibLocBij_pullbackMapE M (k + 1) (hg.2 (k + 1)))
    (fibLocBij_pullbackMapB M (k + 1) (hh.2 (k + 1)))
    (fibLocBij_pullbackMapE M k (hg.2 k))
    (fibLocBij_pullbackMapB M k (hh.2 k))

def unitPSh : PSh pairSite where
  val _ := PUnit
  res _ _ := PUnit.unit
  res_id _ _ := rfl
  res_comp _ _ _ := rfl

def trivGrpBundle {C : Site} (P : PSh C) : GrpBundle C P where
  toPSh := P
  base := PShHom.id P
  one _ x := x
  mul _ a _ := a
  inv _ a := a
  base_one _ _ := rfl
  base_mul _ _ _ _ := rfl
  base_inv _ _ := rfl
  mul_assoc _ _ _ _ _ _ := rfl
  one_mul _ _ := rfl
  mul_one _ _ := rfl
  mul_left_inv _ _ := rfl
  mul_right_inv _ _ := rfl
  res_one _ _ := rfl
  res_mul _ _ _ _ := rfl
  res_inv _ _ := rfl

def trivHomotopyData : HomotopyData pairSite where
  pi0 := unitPSh
  pt0 _ := PUnit.unit
  res_pt0 _ := rfl
  pi _ := trivGrpBundle unitPSh

def splitVal : Fin 3 → Type
  | ⟨0, _⟩ => PUnit
  | ⟨1, _⟩ => PUnit
  | ⟨2, _⟩ => Bool

def splitPt0 : ∀ U, splitVal U
  | ⟨0, _⟩ => PUnit.unit
  | ⟨1, _⟩ => PUnit.unit
  | ⟨2, _⟩ => false

def splitRes {U V : Fin 3} (f : pairSite.Hom V U) (x : splitVal U) : splitVal V :=
  match V with
  | ⟨0, _⟩ => PUnit.unit
  | ⟨1, _⟩ => PUnit.unit
  | ⟨2, _⟩ =>
    match U with
    | ⟨2, _⟩ => x
    | ⟨0, _⟩ => False.elim (by rcases f.down with h | h <;> cases (congrArg Fin.val h))
    | ⟨1, _⟩ => False.elim (by rcases f.down with h | h <;> cases (congrArg Fin.val h))

def splitPSh : PSh pairSite where
  val := splitVal
  res := @splitRes
  res_id U := by
    rcases U with ⟨u, hu⟩
    match u, hu with
    | 0, _ => intro _; rfl
    | 1, _ => intro _; rfl
    | 2, _ => intro _; rfl
  res_comp {U V W} f g := by
    rcases W with ⟨w, hw⟩
    match w, hw with
    | 0, _ => intro _; rfl
    | 1, _ => intro _; rfl
    | 2, _ =>
      rcases V with ⟨v, hv⟩
      match v, hv with
      | 0, _ => exact False.elim (by rcases g.down with h | h <;> cases (congrArg Fin.val h))
      | 1, _ => exact False.elim (by rcases g.down with h | h <;> cases (congrArg Fin.val h))
      | 2, _ =>
        rcases U with ⟨u, hu⟩
        match u, hu with
        | 0, _ => exact False.elim (by rcases f.down with h | h <;> cases (congrArg Fin.val h))
        | 1, _ => exact False.elim (by rcases f.down with h | h <;> cases (congrArg Fin.val h))
        | 2, _ => intro _; rfl

def splitHomotopyData : HomotopyData pairSite where
  pi0 := splitPSh
  pt0 := splitPt0
  res_pt0 {U V} f := by
    rcases V with ⟨v, hv⟩
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ =>
      rcases U with ⟨u, hu⟩
      match u, hu with
      | 0, _ => exact False.elim (by rcases f.down with h | h <;> cases (congrArg Fin.val h))
      | 1, _ => exact False.elim (by rcases f.down with h | h <;> cases (congrArg Fin.val h))
      | 2, _ => rfl
  pi _ := trivGrpBundle splitPSh

def trivToSplitHom : HomotopyHom trivHomotopyData splitHomotopyData where
  f0 :=
    { app := fun U _ => splitPt0 U
      nat := fun f _ => (splitHomotopyData.res_pt0 f).symm }
  map_pt0 _ := rfl
  fn _ :=
    { toPShHom :=
        { app := fun U _ => splitPt0 U
          nat := fun f _ => (splitHomotopyData.res_pt0 f).symm }
      comm_base := fun _ _ => rfl
      map_one := fun _ _ => rfl
      map_mul := fun _ _ _ _ => rfl
      map_inv := fun _ _ => rfl }

def HomotopyHom.id {C : Site} (X : HomotopyData C) : HomotopyHom X X where
  f0 := PShHom.id X.pi0
  map_pt0 _ := rfl
  fn k :=
    { toPShHom := PShHom.id (X.pi k).toPSh
      comm_base := fun _ _ => rfl
      map_one := fun _ _ => rfl
      map_mul := fun _ _ _ _ => rfl
      map_inv := fun _ _ => rfl }

def splitToTrivHom : HomotopyHom splitHomotopyData trivHomotopyData where
  f0 :=
    { app := fun _ _ => PUnit.unit
      nat := fun _ _ => rfl }
  map_pt0 _ := rfl
  fn _ :=
    { toPShHom :=
        { app := fun _ _ => PUnit.unit
          nat := fun _ _ => rfl }
      comm_base := fun _ _ => rfl
      map_one := fun _ _ => rfl
      map_mul := fun _ _ _ _ => rfl
      map_inv := fun _ _ => rfl }

def splitSeq : KanFibSeq trivHomotopyData splitHomotopyData splitHomotopyData where
  i := trivToSplitHom
  p := HomotopyHom.id splitHomotopyData
  p_comp_i_f0 _ _ := rfl
  conn _ _ _ _ _ := PUnit.unit
  conn_base _ _ _ _ _ := rfl
  conn_nat _ _ _ _ _ _ _ := rfl
  conn_one _ _ _ := rfl
  conn_mul _ _ _ _ _ _ _ := rfl
  conn_inv _ _ _ _ _ := rfl
  exact_F _ U _ := ⟨fun _ => ⟨splitPt0 U, rfl, rfl⟩, fun _ => rfl⟩
  exact_E _ _ _ _ he := ⟨fun _ => ⟨PUnit.unit, rfl, he.symm⟩, fun _ => he⟩
  exact_B _ _ _ b hb := ⟨fun _ => ⟨b, hb, rfl⟩, fun _ => rfl⟩
  act _ _ _ _ := PUnit.unit
  act_nat _ _ _ _ := rfl
  im_eq_ker _ _ := ⟨fun he => ⟨PUnit.unit, he.symm⟩, fun ⟨_, hx⟩ => hx.symm⟩
  same_im_iff_orbit _ _ _ := ⟨fun _ => ⟨splitPt0 _, rfl, rfl⟩, fun _ => rfl⟩
  stab_eq_im _ _ γ hγ := ⟨fun _ => ⟨γ, hγ, rfl⟩, fun _ => rfl⟩

def trivSeq : KanFibSeq trivHomotopyData trivHomotopyData trivHomotopyData where
  i := HomotopyHom.id trivHomotopyData
  p := HomotopyHom.id trivHomotopyData
  p_comp_i_f0 _ _ := rfl
  conn _ _ _ _ _ := PUnit.unit
  conn_base _ _ _ _ _ := rfl
  conn_nat _ _ _ _ _ _ _ := rfl
  conn_one _ _ _ := rfl
  conn_mul _ _ _ _ _ _ _ := rfl
  conn_inv _ _ _ _ _ := rfl
  exact_F _ _ _ := ⟨fun _ => ⟨PUnit.unit, rfl, rfl⟩, fun _ => rfl⟩
  exact_E _ _ _ _ _ := ⟨fun _ => ⟨PUnit.unit, rfl, rfl⟩, fun _ => rfl⟩
  exact_B _ _ _ _ _ := ⟨fun _ => ⟨PUnit.unit, rfl, rfl⟩, fun _ => rfl⟩
  act _ _ _ _ := PUnit.unit
  act_nat _ _ _ _ := rfl
  im_eq_ker _ _ := ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ => rfl⟩
  same_im_iff_orbit _ _ _ := ⟨fun _ => ⟨PUnit.unit, rfl, rfl⟩, fun _ => rfl⟩
  stab_eq_im _ _ _ _ := ⟨fun _ => ⟨PUnit.unit, rfl, rfl⟩, fun _ => rfl⟩

def splitToTrivMap : KanFibSeqMap splitSeq trivSeq where
  f := HomotopyHom.id trivHomotopyData
  g := splitToTrivHom
  h := splitToTrivHom
  comm_i_f0 _ _ := rfl
  comm_p_f0 _ _ := rfl
  comm_i_fn _ _ _ := rfl
  comm_p_fn _ _ _ := rfl
  comm_conn _ _ _ _ _ := rfl
  comm_act _ _ _ _ := rfl

lemma splitToTriv_locWeakEquiv : LocWeakEquiv splitToTrivHom := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro U _
    exact cov_of_all (fun V _ => ⟨splitPt0 V, rfl⟩)
  · intro U x₁ x₂ _
    rcases U with ⟨u, hu⟩
    match u, hu with
    | 0, _ => exact rfl
    | 1, _ => exact rfl
    | 2, _ => exact ⟨rfl, rfl⟩
  · intro k
    refine ⟨?_, ?_⟩
    · intro U x _ _
      exact cov_of_all (fun V f => ⟨splitPSh.res f x, rfl, rfl⟩)
    · intro U a₁ a₂ hbase _
      exact cov_of_all (fun V f => congrArg (splitPSh.res f) hbase)

lemma splitToTriv_not_secWeakEquiv : ¬SecWeakEquiv splitToTrivHom := by
  intro ⟨⟨_, hinj⟩, _⟩
  have h := hinj ⟨2, by omega⟩ true false rfl
  cases h

end OMA.P_mo_356576

theorem OMA.solution : type_of% @OMA.S_mo_356576.main := by
  refine ⟨OMA.P_mo_356576.secWeakEquiv_to_locWeakEquiv,
    OMA.P_mo_356576.locWeakEquiv_comp, ?_, ?_, ?_⟩
  · intro C P Q φ A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅
      f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ α₁ α₂ α₃ α₄ α₅
      hef12 hef23 hef34 heg12 heg23 heg34 hc1 hc2 hc3 hc4 hα₁ hα₂ hα₄ hα₅
    exact OMA.P_mo_356576.local_five_lemma f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ α₁ α₂ α₃ α₄ α₅
      hef12 hef23 hef34 heg12 heg23 heg34 hc1 hc2 hc3 hc4 hα₁ hα₂ hα₄ hα₅
  · intro C F F' E B Ftilde Etilde Btilde S₁ S₂ e M he hg hh
    have hMf := OMA.P_mo_356576.kanFibSeqMap_locWeakEquiv M hg hh
    exact ⟨hMf, OMA.P_mo_356576.locWeakEquiv_comp M.f e hMf
      (OMA.P_mo_356576.secWeakEquiv_to_locWeakEquiv e he)⟩
  · refine ⟨OMA.P_mo_356576.trivHomotopyData, OMA.P_mo_356576.splitHomotopyData,
      OMA.P_mo_356576.splitHomotopyData, OMA.P_mo_356576.trivHomotopyData,
      OMA.P_mo_356576.trivHomotopyData, OMA.P_mo_356576.trivHomotopyData,
      OMA.P_mo_356576.splitSeq, OMA.P_mo_356576.trivSeq, OMA.P_mo_356576.splitToTrivMap,
      OMA.P_mo_356576.splitToTriv_locWeakEquiv, OMA.P_mo_356576.splitToTriv_locWeakEquiv, ?_,
      OMA.P_mo_356576.splitToTriv_not_secWeakEquiv⟩
    exact OMA.P_mo_356576.secWeakEquiv_to_locWeakEquiv _
      ⟨⟨fun _ _ => ⟨PUnit.unit, rfl⟩, fun _ _ _ _ => rfl⟩,
       fun _ => ⟨fun _ _ _ _ => ⟨PUnit.unit, rfl, rfl⟩, fun _ _ _ _ _ => rfl⟩⟩
