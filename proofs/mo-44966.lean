import OMAStatements.S_mo_44966

open OMA.S_mo_44966

namespace OMA.P_mo_44966

universe u

variable {k K : Type u} [Field k] [Field K]

lemma zeros_baseChange {ι A : Type*} (f : k →+* K) (coord : A → ι → K)
    (equations : Set (MvPolynomial ι k)) :
    zeros (RingHom.id K) coord (MvPolynomial.map f '' equations) = zeros f coord equations := by
  ext a
  change (∀ p ∈ MvPolynomial.map f '' equations,
    MvPolynomial.eval₂ (RingHom.id K) (coord a) p = 0) ↔
    (∀ p ∈ equations, MvPolynomial.eval₂ f (coord a) p = 0)
  constructor
  · intro h p hp
    simpa only [MvPolynomial.eval₂_map, RingHom.id_comp] using
      h (MvPolynomial.map f p) ⟨p, hp, rfl⟩
  · intro h _ hp
    obtain ⟨p, hp, rfl⟩ := hp
    simpa only [MvPolynomial.eval₂_map, RingHom.id_comp] using h p hp

variable {n d : ℕ} (P : Presentation k n d) (f : k →+* K)

lemma groupPoints_baseChange :
    (P.baseChange f).groupPoints (RingHom.id K) = P.groupPoints f :=
  zeros_baseChange f coordinates P.groupEquations

lemma varietyPoints_baseChange :
    (P.baseChange f).varietyPoints (RingHom.id K) = P.varietyPoints f :=
  zeros_baseChange f id P.varietyEquations

lemma act_baseChange (g : MatrixGroup n K) (y : Fin d → K) :
    (P.baseChange f).act (RingHom.id K) g y = P.act f g y := by
  funext i
  simp only [Presentation.act, Presentation.baseChange, MvPolynomial.eval₂_map, RingHom.id_comp]

lemma isAction_baseChange (h : P.IsAction f) : (P.baseChange f).IsAction (RingHom.id K) := by
  constructor
  · simpa only [groupPoints_baseChange] using h.one_mem
  · simpa only [groupPoints_baseChange] using h.mul_mem
  · simpa only [groupPoints_baseChange] using h.inv_mem
  · simpa only [groupPoints_baseChange, varietyPoints_baseChange, act_baseChange] using h.act_mem
  · simpa only [varietyPoints_baseChange, act_baseChange] using h.one_act
  · simpa only [groupPoints_baseChange, varietyPoints_baseChange, act_baseChange] using h.mul_act

lemma point_baseChange (x : Fin d → k) (hx : x ∈ P.varietyPoints (RingHom.id k)) :
    f ∘ x ∈ P.varietyPoints f := by
  change ∀ p ∈ P.varietyEquations, MvPolynomial.eval₂ f (f ∘ x) p = 0
  intro p hp
  have hz : MvPolynomial.eval x p = 0 := hx p hp
  rw [← MvPolynomial.eval₂_comp, hz, map_zero]

lemma orbit_baseChange (y : Fin d → K) :
    (P.baseChange f).orbit (RingHom.id K) y = P.orbit f y := by
  simp only [Presentation.orbit, groupPoints_baseChange, act_baseChange]

lemma stabilizer_baseChange (y : Fin d → K) :
    (P.baseChange f).stabilizer (RingHom.id K) y = P.stabilizer f y := by
  simp only [Presentation.stabilizer, groupPoints_baseChange, act_baseChange]

end OMA.P_mo_44966

open OMA.P_mo_44966

theorem OMA.solution : type_of% @OMA.S_mo_44966.main := by
  intro closedCase k _ _ n d P
  dsimp only
  intro hAction hConnected hReductive x hx hClosed
  let f := algebraMap k (AlgebraicClosure k)
  change reductive (P.stabilizer f (f ∘ x))
  rw [← stabilizer_baseChange P f (f ∘ x)]
  exact closedCase (AlgebraicClosure k) n d (P.baseChange f)
    (isAction_baseChange P f hAction)
    (by simpa only [groupPoints_baseChange] using hConnected)
    (by simpa only [groupPoints_baseChange] using hReductive)
    (f ∘ x) (by simpa only [varietyPoints_baseChange] using point_baseChange P f x hx)
    (by simpa only [orbit_baseChange] using hClosed)
