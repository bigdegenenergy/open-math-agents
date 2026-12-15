import OMAStatements.S_mo_308400

namespace OMA.P_mo_308400

open OMA.S_mo_308400

variable {a b n m : ℕ}
variable {K : Geometry.SimplicialComplex ℝ (Euc a)}
variable {L : Geometry.SimplicialComplex ℝ (Euc b)}

/-- A vertex assignment determines the map on each convex hull. -/
private theorem realization_unique (eK : ↥K.space ≃ₜ Sphere n)
    (eL : ↥L.space ≃ₜ Sphere m) (p : ↥K.vertices → ↥L.vertices)
    {f g : C(Sphere n, Sphere m)}
    (hf : Realizes eK eL p f) (hg : Realizes eK eL p g) : f = g := by
  apply ContinuousMap.ext
  intro y
  let x := eK.symm y
  obtain ⟨s, hs, hx⟩ := K.mem_space_iff.mp x.property
  obtain ⟨ι, hι, w, z, hw, hsum, hz, hzsum⟩ :=
    mem_convexHull_iff_exists_fintype.mp hx
  letI : Fintype ι := hι
  have hzs (i : ι) : z i ∈ s := by simpa using hz i
  have heq := (hf s hs ι w z hzs x hw hsum hzsum).trans
    (hg s hs ι w z hzs x hw hsum hzsum).symm
  apply eL.symm.injective
  apply Subtype.val_injective
  simpa [x] using heq

/-- Each vertex supplies a distinct singleton face. -/
private def vertexFace (K : Geometry.SimplicialComplex ℝ (Euc a)) :
    ↥K.vertices → ↥K.faces :=
  fun v => ⟨{v.val}, K.mem_vertices.mp v.property⟩

private theorem vertexFace_injective (K : Geometry.SimplicialComplex ℝ (Euc a)) :
    Function.Injective (vertexFace K) := by
  intro u v huv
  apply Subtype.ext
  have hsingle : ({u.val} : Finset (Euc a)) = {v.val} := congrArg Subtype.val huv
  exact Finset.singleton_injective hsingle

theorem counting_bound (K : Geometry.SimplicialComplex ℝ (Euc a))
    (L : Geometry.SimplicialComplex ℝ (Euc b))
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    (eK : ↥K.space ≃ₜ Sphere n) (eL : ↥L.space ≃ₜ Sphere m)
    (h : ∀ f : C(Sphere n, Sphere m),
      ∃ (p : ↥K.vertices → ↥L.vertices) (g : C(Sphere n, Sphere m)),
        TakesFaces p ∧ Realizes eK eL p g ∧ f.Homotopic g) :
    Finite (SphereMapClasses n m) ∧
      Nat.card (SphereMapClasses n m) ≤ Nat.card ↥L.vertices ^ Nat.card ↥K.vertices ∧
      Nat.clog (Nat.card ↥L.vertices) (Nat.card (SphereMapClasses n m)) ≤ Nat.card ↥K.vertices ∧
      Nat.clog (Nat.card ↥L.vertices) (Nat.card (SphereMapClasses n m)) ≤ Nat.card ↥K.faces := by
  classical
  letI : Fintype ↥K.faces := hK.fintype
  letI : Fintype ↥L.faces := hL.fintype
  letI : Finite ↥K.vertices := Finite.of_injective (vertexFace K) (vertexFace_injective K)
  letI : Finite ↥L.vertices := Finite.of_injective (vertexFace L) (vertexFace_injective L)
  have hrep (c : SphereMapClasses n m) :
      ∃ (p : ↥K.vertices → ↥L.vertices) (g : C(Sphere n, Sphere m)),
        Realizes eK eL p g ∧ classOf g = c := by
    refine Quotient.inductionOn c ?_
    intro f
    obtain ⟨p, g, _, hg, hfg⟩ := h f
    exact ⟨p, g, hg, Quotient.sound hfg.symm⟩
  choose p g hreal hclass using hrep
  have hp : Function.Injective p := by
    intro c d hcd
    have hg : g c = g d :=
      realization_unique eK eL (p c) (hreal c) (hcd.symm ▸ hreal d)
    exact (hclass c).symm.trans ((congrArg classOf hg).trans (hclass d))
  have hcard := Nat.card_le_card_of_injective p hp
  rw [Nat.card_fun] at hcard
  have hvertices := Nat.clog_le_of_le_pow hcard
  have hfaces := Nat.card_le_card_of_injective (vertexFace K) (vertexFace_injective K)
  exact ⟨Finite.of_injective p hp, hcard, hvertices, hvertices.trans hfaces⟩

end OMA.P_mo_308400

theorem OMA.solution : type_of% @OMA.S_mo_308400.main := by
  intro a b n m K L hK hL eK eL h
  exact OMA.P_mo_308400.counting_bound K L hK hL eK eL h
