import OMAStatements.S_mo_510202

open OMA.S_mo_510202

namespace OMA.P_mo_510202

variable {Ob : Type} {Hom : Ob → Ob → Type}
variable {cid : ∀ x : Ob, Hom x x}
variable {ccomp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z}
variable {u c : Ob} {M : Type} {act : Hom u u → M → M}

lemma eval_action (cat : IsCategory Hom cid ccomp)
    {φ : Hom u u → M} (hf : IsEndModHom (fun a b => ccomp a b) act φ)
    (a : Hom u u) : act a (φ (cid u)) = φ a := by
  exact (hf a (cid u)).symm.trans (congrArg φ (cat.2.1 a))

lemma identify
    (cat : IsCategory Hom cid ccomp)
    (modAct : IsEndModule Hom cid ccomp u act)
    {toHom : {φ : Hom u u → M // IsEndModHom (fun a b => ccomp a b) act φ} → Hom u c}
    {ofHom : Hom u c → {φ : Hom u u → M // IsEndModHom (fun a b => ccomp a b) act φ}}
    (adj : IsRightAdjointAt Hom ccomp u c act toHom ofHom) :
    ∃ (psi : M → Hom u c) (psiInv : Hom u c → M),
      (∀ g, psiInv (psi g) = g) ∧
      (∀ h, psi (psiInv h) = h) ∧
      IsEndModHom act (homAct Hom ccomp u c) psi ∧
      IsEndModHom (homAct Hom ccomp u c) act psiInv := by
  let lift (m : M) : {φ : Hom u u → M // IsEndModHom (fun a b => ccomp a b) act φ} :=
    ⟨fun a => act a m, fun a b => modAct.2 a b m⟩
  let psi (m : M) := toHom (lift m)
  let psiInv (h : Hom u c) := (ofHom h).val (cid u)
  have leftInv (m : M) : psiInv (psi m) = m := by
    change (ofHom (toHom (lift m))).val (cid u) = m
    rw [adj.1]
    exact modAct.1 m
  have rightInv (h : Hom u c) : psi (psiInv h) = h := by
    have hl : lift (psiInv h) = ofHom h :=
      Subtype.ext (funext (fun a => eval_action cat (ofHom h).property a))
    change toHom (lift (psiInv h)) = h
    rw [hl, adj.2.1]
  have equivariant : IsEndModHom act (homAct Hom ccomp u c) psi := by
    intro a m
    have hn : IsEndModHom (fun r x => ccomp r x) act
        (fun x => (lift m).val (rightMul Hom ccomp u a x)) := by
      intro r x
      change act (ccomp (ccomp r x) a) m = act r (act (ccomp x a) m)
      exact (congrArg (fun b => act b m) (cat.2.2 r x a)).trans
        (modAct.2 r (ccomp x a) m)
    have hl : lift (act a m) = ⟨fun x => (lift m).val (rightMul Hom ccomp u a x), hn⟩ :=
      Subtype.ext (funext (fun x => (modAct.2 x a m).symm))
    change toHom (lift (act a m)) = ccomp (toHom (lift m)) a
    rw [hl]
    exact adj.2.2 (lift m) a hn
  refine ⟨psi, psiInv, leftInv, rightInv, equivariant, ?_⟩
  intro a h
  have hh := equivariant a (psiInv h)
  rw [rightInv] at hh
  rw [← hh, leftInv]

end OMA.P_mo_510202

open OMA.P_mo_510202

theorem OMA.solution : type_of% @OMA.S_mo_510202.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Ob Hom cid ccomp u cat comm
    refine ⟨?_, ?_, ?_⟩
    · intro c
      refine ⟨fun h => cat.2.1 h, ?_⟩
      intro a b h
      change ccomp h (ccomp a b) = ccomp (ccomp h b) a
      rw [comm a b]
      exact (cat.2.2 h b a).symm
    · intro c1 c2 f a h
      exact (cat.2.2 f h a).symm
    · intro M act modAct
      refine ⟨fun m a b => modAct.2 a b m, ?_⟩
      intro φ hf
      refine ⟨eval_action cat hf, ?_⟩
      intro a
      change φ (ccomp (cid u) a) = act a (φ (cid u))
      exact (congrArg φ (cat.1 a)).trans (eval_action cat hf a).symm
  · intro Ob Hom cid ccomp u c M act toHom ofHom cat modAct adj
    exact identify cat modAct adj
  · intro Ob Hom cid ccomp u c G1 G2 act1 act2 to1 of1 to2 of2 cat mod1 mod2 adj1 adj2
    obtain ⟨p1, q1, l1, r1, ep1, eq1⟩ := identify cat mod1 adj1
    obtain ⟨p2, q2, l2, r2, ep2, eq2⟩ := identify cat mod2 adj2
    refine ⟨fun g => q2 (p1 g), fun g => q1 (p2 g), ?_, ?_, ?_, ?_⟩
    · intro g
      change q1 (p2 (q2 (p1 g))) = g
      rw [r2, l1]
    · intro g
      change q2 (p1 (q1 (p2 g))) = g
      rw [r1, l2]
    · intro a g
      change q2 (p1 (act1 a g)) = act2 a (q2 (p1 g))
      rw [ep1, eq2]
    · intro a g
      change q1 (p2 (act2 a g)) = act1 a (q1 (p2 g))
      rw [ep2, eq1]
  · intro Ob Hom cid ccomp x1 x2 e eInv cat leftInv rightInv nat natInv
    refine ⟨eInv x2 (cid x2), e x1 (cid x1), ?_, ?_⟩
    · have h := natInv (e x1 (cid x1)) (cid x2)
      exact h.symm.trans ((congrArg (eInv x1) (cat.2.1 (e x1 (cid x1)))).trans
        (leftInv x1 (cid x1)))
    · have h := nat (eInv x2 (cid x2)) (cid x1)
      exact h.symm.trans ((congrArg (e x2) (cat.2.1 (eInv x2 (cid x2)))).trans
        (rightInv x2 (cid x2)))
  · intro Ob Hom cid ccomp u cat comm
    constructor
    · intro P Pmap ps
      refine ⟨ps.1 u, ?_⟩
      intro a b s
      change Pmap (ccomp a b) s = Pmap a (Pmap b s)
      rw [comm a b]
      exact ps.2 b a s
    · intro c
      refine ⟨⟨fun x h => cat.2.1 h, fun g f h => (cat.2.2 h g f).symm⟩, ?_⟩
      intro P Pmap eta hn a h
      exact hn a h
