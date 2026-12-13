import OMAStatements.S_mo_275163

open OMA.S_mo_275163

namespace OMA.P_mo_275163

variable {C E : ℤ → Type*} [∀ p, AddCommGroup (C p)] [∀ p, AddCommGroup (E p)]
variable {d : ∀ p : ℤ, C p →+ C (p + 1)} {e : ∀ p : ℤ, E p →+ E (p + 1)}

def onCycles (f : ∀ p, C p →+ E p)
    (hf : ∀ p x, e p (f p x) = f (p + 1) (d p x)) (p : ℤ) :
    (d (p + 1)).ker →+ (e (p + 1)).ker where
  toFun z := ⟨f (p + 1) z.val, by
    change e (p + 1) (f (p + 1) z.val) = 0
    rw [hf, z.property, map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)

def onCohom (f : ∀ p, C p →+ E p)
    (hf : ∀ p x, e p (f p x) = f (p + 1) (d p x)) (p : ℤ) :
    Cohom d p →+ Cohom e p :=
  QuotientAddGroup.map (coboundarySubgroup d p) (coboundarySubgroup e p)
    (onCycles f hf p) (by
      intro z hz
      obtain ⟨y, hy⟩ := hz
      exact ⟨f p y, (hf p y).trans (congrArg (f (p + 1)) hy)⟩)

theorem inverseOnCohom (f : ∀ p, C p →+ E p) (g : ∀ p, E p →+ C p)
    (hf : ∀ p x, e p (f p x) = f (p + 1) (d p x))
    (hg : ∀ p x, d p (g p x) = g (p + 1) (e p x))
    (A : ∀ p : ℤ, C (p + 1) →+ C p)
    (h : ∀ p x, x - g (p + 1) (f (p + 1) x) =
      d p (A p x) + A (p + 1) (d (p + 1) x))
    (p : ℤ) (q : Cohom d p) :
    onCohom g hg p (onCohom f hf p q) = q := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
  change QuotientAddGroup.mk (onCycles g hg p (onCycles f hf p z)) =
    QuotientAddGroup.mk z
  symm
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨A p z.val, ?_⟩
  change d p (A p z.val) = z.val - g (p + 1) (f (p + 1) z.val)
  have hz := h p z.val
  rw [z.property, map_zero, add_zero] at hz
  exact hz.symm

end OMA.P_mo_275163

open OMA.P_mo_275163

theorem OMA.solution : type_of% @OMA.S_mo_275163.main := by
  intro Ω D _ _ dΩ dD i R AΩ AD hi hR hΩ hD p
  let F := onCohom i hi p
  refine ⟨{
    toFun := F
    invFun := onCohom R hR p
    left_inv := inverseOnCohom i R hi hR AΩ hΩ p
    right_inv := inverseOnCohom R i hR hi AD hD p
    map_add' := F.map_add
  }, ?_⟩
  intro z
  rfl
