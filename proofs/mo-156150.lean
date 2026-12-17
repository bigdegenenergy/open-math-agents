import OMAStatements.S_mo_156150
import Mathlib

open OMA.S_mo_156150

namespace OMA.P_mo_156150

def grpInst (G : Grp) : Group G.Carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.mul_left_inv

theorem ginv_mul (G : Grp) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  letI := grpInst G
  exact mul_inv_rev a b

theorem ginv_inv (G : Grp) (a : G.Carrier) : G.inv (G.inv a) = a := by
  letI := grpInst G
  exact inv_inv a

theorem gconj_iff (G : Grp) (e x y : G.Carrier) :
    G.mul (G.mul (G.inv e) y) (G.inv (G.inv e)) = x ↔ G.mul (G.mul e x) (G.inv e) = y := by
  letI := grpInst G
  show (e⁻¹ * y) * e⁻¹⁻¹ = x ↔ e * x * e⁻¹ = y
  constructor
  · rintro rfl
    group
  · rintro rfl
    group

theorem gslide (G : Grp) (e x : G.Carrier) :
    G.mul (G.mul (G.mul e (G.mul x G.one)) x) (G.inv (G.mul e (G.mul x G.one)))
      = G.mul (G.mul e x) (G.inv e) := by
  letI := grpInst G
  show (e * (x * 1)) * x * (e * (x * 1))⁻¹ = e * x * e⁻¹
  group

theorem gabel (G : Grp) (hc : ∀ x y, G.mul x y = G.mul y x) (e x : G.Carrier) :
    G.mul (G.mul e x) (G.inv e) = x := by
  rw [hc e x, G.mul_assoc, G.mul_right_inv, G.mul_one]

def R (G : Grp) {m : Nat} (ρ : Fin m → G.Carrier) (b : BandRel m) : Prop :=
  G.mul (G.mul (evalWord G ρ b.conj) (ρ b.src)) (G.inv (evalWord G ρ b.conj)) = ρ b.dst

theorem evalWord_append (G : Grp) {m : Nat} (ρ : Fin m → G.Carrier) (u v : Word m) :
    evalWord G ρ (u ++ v) = G.mul (evalWord G ρ u) (evalWord G ρ v) := by
  induction u with
  | nil => simp [evalWord, G.one_mul]
  | cons p ws ih =>
    obtain ⟨i, b⟩ := p
    cases b <;> simp [evalWord, ih, G.mul_assoc]

theorem evalWord_invert (G : Grp) {m : Nat} (ρ : Fin m → G.Carrier) (w : Word m) :
    evalWord G ρ (invertWord w) = G.inv (evalWord G ρ w) := by
  induction w with
  | nil =>
    show G.one = G.inv G.one
    have := G.mul_left_inv G.one
    rw [G.mul_one] at this
    exact this.symm
  | cons p ws ih =>
    obtain ⟨i, b⟩ := p
    cases b <;> simp [invertWord, evalWord, evalWord_append, ih, ginv_mul, ginv_inv, G.mul_one]

theorem evalWord_map (G : Grp) {n : Nat} (ρ' : Fin (n + 1) → G.Carrier) (w : Word n) :
    evalWord G ρ' (w.map (fun p => (p.1.castSucc, p.2)))
      = evalWord G (fun i => ρ' i.castSucc) w := by
  induction w with
  | nil => rfl
  | cons p ws ih =>
    obtain ⟨i, b⟩ := p
    cases b <;> simp [evalWord, ih]

theorem R_invert (G : Grp) {m : Nat} (ρ : Fin m → G.Carrier) (b : BandRel m) :
    R G ρ (invertBand b) ↔ R G ρ b := by
  unfold R invertBand
  dsimp only
  rw [evalWord_invert]
  exact gconj_iff G _ _ _

theorem R_slide (G : Grp) {m : Nat} (ρ : Fin m → G.Carrier) (b : BandRel m) :
    R G ρ { src := b.src, dst := b.dst, conj := b.conj ++ [(b.src, true)] } ↔ R G ρ b := by
  unfold R
  dsimp only
  rw [evalWord_append]
  show G.mul (G.mul (G.mul _ (G.mul (ρ b.src) G.one)) _) (G.inv (G.mul _ (G.mul (ρ b.src) G.one))) = _ ↔ _
  rw [gslide]

theorem R_lift (G : Grp) {n : Nat} (ρ' : Fin (n + 1) → G.Carrier) (b : BandRel n) :
    R G ρ' { src := b.src.castSucc, dst := b.dst.castSucc, conj := b.conj.map (fun p => (p.1.castSucc, p.2)) } ↔ R G (fun i => ρ' i.castSucc) b := by
  unfold R
  dsimp only
  rw [evalWord_map]

theorem repBij_of_iff (P : RibbonPres) (l : List (BandRel (P.numDisks + 1))) (G : Grp)
    (h : ∀ ρ, IsRibbonRep P G ρ ↔ (∀ c ∈ l, R G ρ c)) :
    RepBijection P { numDisks := P.numDisks, bands := l } G :=
  ⟨fun x => ⟨x.1, (h _).1 x.2⟩, fun y => ⟨y.1, (h _).2 y.2⟩, fun _ => rfl, fun _ => rfl⟩

theorem stab_iff (P : RibbonPres) (a : Fin (P.numDisks + 1)) (w : Word (P.numDisks + 1)) (G : Grp)
    (ρ' : Fin (P.numDisks + 1 + 1) → G.Carrier) :
    IsRibbonRep (stabilize P a w) G ρ' ↔
      (G.mul (G.mul (evalWord G (fun i => ρ' i.castSucc) w) (ρ' a.castSucc))
          (G.inv (evalWord G (fun i => ρ' i.castSucc) w)) = ρ' (Fin.last _)) ∧
      IsRibbonRep P G (fun i => ρ' i.castSucc) := by
  have h0 : R G ρ' ⟨a.castSucc, Fin.last (P.numDisks + 1), w.map (fun p => (p.1.castSucc, p.2))⟩ ↔
      (G.mul (G.mul (evalWord G (fun i => ρ' i.castSucc) w) (ρ' a.castSucc))
          (G.inv (evalWord G (fun i => ρ' i.castSucc) w)) = ρ' (Fin.last _)) := by
    unfold R
    dsimp only
    rw [evalWord_map]
  constructor
  · intro h
    refine ⟨h0.1 (h _ (List.mem_cons.2 (Or.inl rfl))), fun b hb => ?_⟩
    exact (R_lift G ρ' b).1 (h _ (List.mem_cons.2 (Or.inr (List.mem_map.2 ⟨b, hb, rfl⟩))))
  · rintro ⟨h1, h2⟩ c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h0.2 h1
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
      exact (R_lift G ρ' b).2 (h2 b hb)

theorem stab_bij (P : RibbonPres) (a : Fin (P.numDisks + 1)) (w : Word (P.numDisks + 1)) (G : Grp) :
    RepBijection P (stabilize P a w) G := by
  refine ⟨fun x => ⟨Fin.snoc (n := P.numDisks + 1) (α := fun _ => G.Carrier) x.1
      (G.mul (G.mul (evalWord G x.1 w) (x.1 a)) (G.inv (evalWord G x.1 w))), ?_⟩,
    fun y => ⟨fun i => y.1 i.castSucc, ((stab_iff P a w G y.1).1 y.2).2⟩, ?_, ?_⟩
  · refine (stab_iff P a w G _).2 ?_
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    first | exact ⟨rfl, x.2⟩ | exact x.2 | exact ⟨trivial, x.2⟩
  · intro x
    apply Subtype.ext
    funext i
    exact Fin.snoc_castSucc (α := fun _ => G.Carrier) _ _ _
  · intro y
    apply Subtype.ext
    have h1 := ((stab_iff P a w G y.1).1 y.2).1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · show Fin.snoc (n := P.numDisks + 1) (α := fun _ => G.Carrier) _ _ (Fin.last _) = _
      rw [Fin.snoc_last]
      exact h1
    · show Fin.snoc (n := P.numDisks + 1) (α := fun _ => G.Carrier) _ _ j.castSucc = _
      exact Fin.snoc_castSucc (α := fun _ => G.Carrier) _ _ _

theorem part1 : ∀ P Q : RibbonPres, StableEquiv P Q → ∀ G : Grp, RepBijection P Q G := by
  intro P Q h G
  induction h with
  | refl P => exact ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  | symm _ ih =>
    obtain ⟨f, g, h1, h2⟩ := ih
    exact ⟨g, f, h2, h1⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨f1, g1, h1, h1'⟩ := ih1
    obtain ⟨f2, g2, h2, h2'⟩ := ih2
    exact ⟨f2 ∘ f1, g1 ∘ g2, fun x => by simp [h1, h2], fun y => by simp [h1', h2']⟩
  | stab P a w => exact stab_bij P a w G
  | invBand P pre post b hb =>
    apply repBij_of_iff
    intro ρ
    show (∀ c ∈ P.bands, R G ρ c) ↔ _
    rw [hb]
    simp only [List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq, R_invert]
  | swapBands P pre post b₁ b₂ hb =>
    apply repBij_of_iff
    intro ρ
    show (∀ c ∈ P.bands, R G ρ c) ↔ _
    rw [hb]
    simp only [List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq]
    tauto
  | selfSlide P pre post b hb =>
    apply repBij_of_iff
    intro ρ
    show (∀ c ∈ P.bands, R G ρ c) ↔ _
    rw [hb]
    simp only [List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq, R_slide]

theorem part2 : ∀ P : RibbonPres, IsConnectedRibbon P →
      ∀ G : Grp, (∀ x y, G.mul x y = G.mul y x) →
      ∀ ρ, IsRibbonRep P G ρ → ∀ i, ρ i = ρ ⟨0, Nat.zero_lt_succ _⟩ := by
  intro P hP G hc ρ hρ i
  have key : ∀ j k, BandReach P j k → ρ j = ρ k := by
    intro j k h
    induction h with
    | refl _ => rfl
    | step_fwd hb _ ih =>
      have := hρ _ hb
      rw [gabel G hc] at this
      rw [this, ih]
    | step_bwd hb _ ih =>
      have := hρ _ hb
      rw [gabel G hc] at this
      rw [← this, ih]
  exact (key _ _ (hP.2 i)).symm

def B1 : BandRel 2 := ⟨0, 1, []⟩
def B2 : BandRel 2 := ⟨0, 1, [(0, true), (1, true)]⟩
def P1 : RibbonPres := ⟨1, [B1]⟩
def P2 : RibbonPres := ⟨1, [B2]⟩

def S3G : Grp where
  Carrier := Equiv.Perm (Fin 3)
  one := 1
  mul := (· * ·)
  inv := (·⁻¹)
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  mul_left_inv := inv_mul_cancel
  mul_right_inv := mul_inv_cancel

theorem conn1 : IsConnectedRibbon P1 := by
  refine ⟨rfl, fun i => ?_⟩
  fin_cases i
  · exact BandReach.refl _
  · exact BandReach.step_fwd (P := P1) (b := B1) (List.mem_singleton_self _) (BandReach.refl _)

theorem conn2 : IsConnectedRibbon P2 := by
  refine ⟨rfl, fun i => ?_⟩
  fin_cases i
  · exact BandReach.refl _
  · exact BandReach.step_fwd (P := P2) (b := B2) (List.mem_singleton_self _) (BandReach.refl _)

theorem abel_iff (P : RibbonPres) (G : Grp) (hc : ∀ x y, G.mul x y = G.mul y x)
    (ρ : Fin (P.numDisks + 1) → G.Carrier) :
    IsRibbonRep P G ρ ↔ ∀ b ∈ P.bands, ρ b.src = ρ b.dst := by
  unfold IsRibbonRep
  simp only [gabel G hc]

theorem abel_bij (G : Grp) (hc : ∀ x y, G.mul x y = G.mul y x) : RepBijection P1 P2 G := by
  apply repBij_of_iff P1 [B2] G
  intro ρ
  refine (abel_iff P1 G hc ρ).trans (Iff.trans ?_ (abel_iff P2 G hc ρ).symm)
  constructor
  · intro h b hb
    rcases List.mem_singleton.1 hb with rfl
    exact h B1 (List.mem_singleton_self _)
  · intro h b hb
    rcases List.mem_singleton.1 hb with rfl
    exact h B2 (List.mem_singleton_self _)

theorem card1 : Fintype.card {ρ : Fin 2 → Equiv.Perm (Fin 3) // ρ 1 = ρ 0} = 6 := by
  decide +kernel

theorem card2 : Fintype.card {ρ : Fin 2 → Equiv.Perm (Fin 3) //
    (ρ 0 * (ρ 1 * 1)) * ρ 0 * (ρ 0 * (ρ 1 * 1))⁻¹ = ρ 1} = 12 := by
  decide +kernel

theorem notStab : ¬ StableEquiv P1 P2 := by
  intro h
  obtain ⟨f, g, h1, h2⟩ := part1 P1 P2 h S3G
  have e1 : ∀ ρ : Fin 2 → Equiv.Perm (Fin 3), IsRibbonRep P1 S3G ρ ↔ ρ 1 = ρ 0 := by
    intro ρ
    show (∀ c ∈ [B1], R S3G ρ c) ↔ _
    simp only [List.mem_singleton, forall_eq]
    show ((1 : Equiv.Perm (Fin 3)) * ρ 0) * (1 : Equiv.Perm (Fin 3))⁻¹ = ρ 1 ↔ _
    rw [one_mul, inv_one, mul_one]
    exact eq_comm
  have e2 : ∀ ρ : Fin 2 → Equiv.Perm (Fin 3), IsRibbonRep P2 S3G ρ ↔
      (ρ 0 * (ρ 1 * 1)) * ρ 0 * (ρ 0 * (ρ 1 * 1))⁻¹ = ρ 1 := by
    intro ρ
    show (∀ c ∈ [B2], R S3G ρ c) ↔ _
    simp only [List.mem_singleton, forall_eq]
    rfl
  let e : {ρ // IsRibbonRep P1 S3G ρ} ≃ {ρ // IsRibbonRep P2 S3G ρ} := ⟨f, g, h1, h2⟩
  let e' : {ρ : Fin 2 → Equiv.Perm (Fin 3) // ρ 1 = ρ 0} ≃
      {ρ : Fin 2 → Equiv.Perm (Fin 3) // (ρ 0 * (ρ 1 * 1)) * ρ 0 * (ρ 0 * (ρ 1 * 1))⁻¹ = ρ 1} :=
    (Equiv.subtypeEquivRight e1).symm.trans (e.trans (Equiv.subtypeEquivRight e2))
  have := Fintype.card_congr e'
  rw [card1, card2] at this
  omega

end OMA.P_mo_156150

open OMA.P_mo_156150 in
theorem OMA.solution : type_of% @OMA.S_mo_156150.main :=
  ⟨part1, part2, ⟨P1, P2, rfl, rfl, conn1, conn2, abel_bij, notStab⟩⟩
