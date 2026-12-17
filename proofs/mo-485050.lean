import OMAStatements.S_mo_485050
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Group
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

open OMA.S_mo_485050

namespace OMA.P_mo_485050

instance grp (G : GroupData) : Group G.Carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.inv_mul

theorem mul_eq (G : GroupData) (a b : G.Carrier) : G.mul a b = a * b := rfl
theorem inv_eq (G : GroupData) (a : G.Carrier) : G.inv a = a⁻¹ := rfl

theorem conj_symm {G : GroupData} {H₁ H₂ : G.Carrier → Prop} (h : Conjugate G H₁ H₂) :
    Conjugate G H₂ H₁ := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g⁻¹, fun x => ?_⟩
  simp only [mul_eq, inv_eq] at hg ⊢
  rw [hg]
  have e : g⁻¹ * (g⁻¹⁻¹ * (x * g⁻¹) * g) = x := by group
  rw [e]

theorem conj_trans {G : GroupData} {H₁ H₂ H₃ : G.Carrier → Prop} (h₁ : Conjugate G H₁ H₂)
    (h₂ : Conjugate G H₂ H₃) : Conjugate G H₁ H₃ := by
  obtain ⟨g, hg⟩ := h₁
  obtain ⟨k, hk⟩ := h₂
  refine ⟨g * k, fun x => ?_⟩
  simp only [mul_eq, inv_eq] at hg hk ⊢
  rw [hg, hk]
  have e : k⁻¹ * (g⁻¹ * (x * g) * k) = (g * k)⁻¹ * (x * (g * k)) := by group
  rw [e]

theorem stab_act {G : GroupData} (A : GroupAction G) (g : G.Carrier) (p : A.Space)
    (x : G.Carrier) : Stab A (A.act g p) x ↔ Stab A p (g⁻¹ * (x * g)) := by
  unfold Stab
  have h1 : ∀ a b q, A.act (a * b) q = A.act a (A.act b q) := A.act_mul
  have h0 : ∀ q, A.act 1 q = q := A.act_one
  constructor
  · intro h
    rw [h1, h1, h, ← h1, inv_mul_cancel, h0]
  · intro h
    rw [← h1]
    calc A.act (x * g) p = A.act (g * (g⁻¹ * (x * g))) p := by
          rw [show g * (g⁻¹ * (x * g)) = x * g by group]
      _ = A.act g (A.act (g⁻¹ * (x * g)) p) := h1 _ _ _
      _ = A.act g p := by rw [h]

theorem conj_stab {G : GroupData} (A : GroupAction G) (g : G.Carrier) (p : A.Space) :
    Conjugate G (Stab A (A.act g p)) (Stab A p) :=
  ⟨g, fun x => by simp only [mul_eq, inv_eq]; exact stab_act A g p x⟩

theorem rigid (G : GroupData) (H K : G.Carrier → Prop) (hH : IsFiniteSub G H)
    (hKH : ∀ x, K x → H x) : Conjugate G K H ↔ ∀ x, K x ↔ H x := by
  constructor
  · rintro ⟨g, hg⟩
    simp only [mul_eq, inv_eq] at hg
    obtain ⟨n, toFin, ofFin, h1, h2⟩ := hH
    have : Finite {x // H x} := Finite.of_equiv (Fin n) ⟨ofFin, toFin, h2, h1⟩
    have hmem : ∀ z, H z → K (g * (z * g⁻¹)) := by
      intro z hz
      rw [hg]
      have e : g⁻¹ * (g * (z * g⁻¹) * g) = z := by group
      rw [e]; exact hz
    let φ : {x // H x} → {x // H x} := fun z => ⟨g * (z.1 * g⁻¹), hKH _ (hmem z.1 z.2)⟩
    have hinj : Function.Injective φ := by
      intro a b hab
      apply Subtype.ext
      have := congrArg Subtype.val hab
      simpa [φ] using this
    have hsurj := Finite.surjective_of_injective hinj
    intro x
    refine ⟨hKH x, fun hx => ?_⟩
    obtain ⟨z, hz⟩ := hsurj ⟨x, hx⟩
    have : g * (z.1 * g⁻¹) = x := congrArg Subtype.val hz
    rw [← this]; exact hmem z.1 z.2
  · intro h
    refine ⟨1, fun x => ?_⟩
    simp only [mul_eq, inv_eq]
    simp [h x]

end OMA.P_mo_485050

open OMA.P_mo_485050 in
theorem OMA.solution : type_of% @OMA.S_mo_485050.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G A E g p
    unfold OrbitStratum
    exact ⟨fun h => conj_trans (conj_symm (conj_stab A g p)) h,
      fun h => conj_trans (conj_stab A g p) h⟩
  · intro G A E₁ E₂
    refine ⟨fun h p => ?_, fun h p hp => ?_⟩
    · unfold OrbitStratum
      exact ⟨fun h1 => conj_trans h1 h, fun h2 => conj_trans h2 (conj_symm h)⟩
    · exact h (conj_trans (conj_symm hp.1) hp.2)
  · intro G A D hfin p
    have hall : ∀ q, D.orbitDim q = D.dimG := fun q => by
      have := D.orbit_stabilizer_dim q
      rw [D.finite_stab_dim_zero q (hfin q)] at this
      omega
    refine ⟨hall p, D.closed_of_minimal_dim p (fun q hq => ?_)⟩
    rw [hall q, hall p] at hq
    exact lt_irrefl _ hq
  · intro G H K hH hKH
    exact rigid G H K hH hKH
  · intro G A E hfin p hp S
    have key : ∀ (g : G.Carrier) (s : S.Slice),
        OrbitStratum A E (A.act g (S.embed s)) ↔ FixedLocus S.rep (S.chart s) := by
      intro g s
      unfold OrbitStratum
      have e1 : Conjugate G (Stab A (A.act g (S.embed s))) E ↔
          Conjugate G (Stab A (S.embed s)) (Stab A p) :=
        ⟨fun h => conj_trans (conj_trans (conj_symm (conj_stab A g _)) h) (conj_symm hp),
         fun h => conj_trans (conj_trans (conj_stab A g _) h) hp⟩
      rw [e1, rigid G (Stab A p) (Stab A (S.embed s)) (hfin p) (S.stab_subset s)]
      unfold FixedLocus
      constructor
      · intro h x hx
        exact (S.chart_stab s x hx).1 ((h x).2 hx)
      · intro h x
        exact ⟨S.stab_subset s x, fun hx => (S.chart_stab s x hx).2 (h x hx)⟩
    refine ⟨⟨FixedLocus S.rep, ⟨fun h hh => S.rep.act_zero h hh, fun u v hu hv h hh => ?_,
      fun c v hv h hh => ?_⟩, key⟩, key⟩
    · rw [S.rep.act_add h hh, hu h hh, hv h hh]
    · rw [S.rep.act_smul h hh, hv h hh]
