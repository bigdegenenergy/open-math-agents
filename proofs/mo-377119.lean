import OMAStatements.S_mo_377119

open OMA.S_mo_377119

theorem OMA.solution : type_of% @OMA.S_mo_377119.main := by
  intro A X _ _ _ x G
  let multiply : G × MulAction.stabilizer A x → A := fun p => (p.1 : A) * (p.2 : A)
  change Function.Bijective multiply ↔ _
  have act (p : G × MulAction.stabilizer A x) : multiply p • x = (p.1 : A) • x := by
    have hp := (MulAction.mem_stabilizer_iff.mp p.2.property)
    change ((p.1 : A) * (p.2 : A)) • x = _
    rw [mul_smul, hp]
  have factor (a : A) (g : G) (h : (g : A) • x = a • x) :
      ∃ k : MulAction.stabilizer A x, multiply (g, k) = a := by
    have hk : (g : A)⁻¹ * a ∈ MulAction.stabilizer A x := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, ← h, inv_smul_smul]
    refine ⟨⟨(g : A)⁻¹ * a, hk⟩, ?_⟩
    change (g : A) * ((g : A)⁻¹ * a) = a
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  constructor
  · intro h y
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq A x y
    obtain ⟨p, hp⟩ := h.surjective a
    refine ⟨p.1, (act p).symm.trans (hp ▸ ha), ?_⟩
    intro g hg
    obtain ⟨k, hk⟩ := factor a g (hg.trans ha.symm)
    exact congrArg Prod.fst (h.injective (hk.trans hp.symm))
  · intro h
    constructor
    · intro p q hpq
      have hq : (q.1 : A) • x = (p.1 : A) • x :=
        (act q).symm.trans ((congrArg (fun a : A => a • x) hpq.symm).trans (act p))
      obtain ⟨g, _, hg⟩ := h ((p.1 : A) • x)
      have hfst : p.1 = q.1 := (hg p.1 rfl).trans (hg q.1 hq).symm
      refine Prod.ext hfst (Subtype.ext ?_)
      change (p.1 : A) * (p.2 : A) = (q.1 : A) * (q.2 : A) at hpq
      rw [hfst] at hpq
      exact mul_left_cancel hpq
    · intro a
      obtain ⟨g, hg, _⟩ := h (a • x)
      obtain ⟨k, hk⟩ := factor a g hg
      exact ⟨(g, k), hk⟩
