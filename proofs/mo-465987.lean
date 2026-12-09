import OMAStatements.S_mo_465987

open OMA.S_mo_465987

namespace OMA.P_mo_465987
open Submodule

def Q (p : Fin 6 → ℂ) : ℂ := p 0 * p 5 - p 1 * p 4 + p 2 * p 3

lemma evalQ (p : Fin 6 → ℂ) : MvPolynomial.eval p pluckerQuadricPoly = Q p := by
  simp [pluckerQuadricPoly, Q]

lemma q_pl (v w : Fin 4 → ℂ) : Q (pluckerVec v w) = 0 := by
  simp [Q, pluckerVec]
  ring

lemma q_smul (p : Fin 6 → ℂ) (c : ℂ) : Q (c • p) = c^2 * Q p := by
  simp [Q, Pi.smul_apply, smul_eq_mul]
  ring

lemma q_mk (p : Fin 6 → ℂ) (hp : p ≠ 0) (hq : Q p = 0) :
    Projectivization.mk ℂ p hp ∈ PluckerQuadric := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ p hp
  change MvPolynomial.eval (Projectivization.mk ℂ p hp).rep pluckerQuadricPoly = 0
  rw [evalQ, ← ha]
  change Q ((a : ℂ) • p) = 0
  rw [q_smul, hq, mul_zero]

def alt (p : Fin 6 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  ![![0,p 0,p 1,p 2], ![-p 0,0,p 3,p 4], ![-p 1,-p 3,0,p 5], ![-p 2,-p 4,-p 5,0]]

lemma alt_pl (v w : Fin 4 → ℂ) (i j : Fin 4) :
    alt (pluckerVec v w) i j = v i * w j - v j * w i := by
  fin_cases i <;> fin_cases j <;> simp [alt, pluckerVec] <;> ring

lemma alt_smul (c : ℂ) (p : Fin 6 → ℂ) (i j : Fin 4) :
    alt (c • p) i j = c * alt p i j := by
  fin_cases i <;> fin_cases j <;> simp [alt, Pi.smul_apply, smul_eq_mul] <;> ring

lemma pl_ne (v w : Fin 4 → ℂ) : LinearIndependent ℂ ![v,w] ↔ pluckerVec v w ≠ 0 := by
  rw [linearIndependent_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨hw, h⟩ hp
    have hwi : ∃ i, w i ≠ 0 := by
      by_contra! hh
      exact hw (funext hh)
    obtain ⟨j,hj⟩ := hwi
    apply h (v j / w j)
    funext i
    have he := alt_pl v w i j
    rw [hp] at he
    have hz : alt (0 : Fin 6 → ℂ) i j = 0 := by
      fin_cases i <;> fin_cases j <;> simp [alt]
    rw [hz] at he
    simp only [Pi.smul_apply, smul_eq_mul]
    apply (div_mul_eq_mul_div₀ _ _ _).trans
    apply (div_eq_iff hj).2
    linear_combination he
  · intro hp
    constructor
    · rintro rfl
      apply hp
      ext i
      fin_cases i <;> simp [pluckerVec]
    · intro c hc
      apply hp
      rw [← hc]
      ext i
      fin_cases i <;> simp [pluckerVec, Pi.smul_apply, smul_eq_mul] <;> ring

lemma dim_pair (v w : Fin 4 → ℂ) (h : LinearIndependent ℂ ![v,w]) :
    Module.finrank ℂ (span ℂ {v,w}) = 2 := by
  rw [← Matrix.range_cons_cons_empty v w ![]]
  exact finrank_span_eq_card h

lemma basis_pair (W : Grassmannian24) :
    ∃ v w : Fin 4 → ℂ, span ℂ {v,w} = W.1 ∧ LinearIndependent ℂ ![v,w] := by
  let b := Module.finBasisOfFinrankEq ℂ W.1 W.2
  let f := W.1.subtype ∘ b
  have hi := b.linearIndependent.map' W.1.subtype (Submodule.ker_subtype _)
  have he : ![f 0,f 1] = f := by
    funext i
    fin_cases i <;> rfl
  refine ⟨f 0,f 1, ?_, ?_⟩
  · rw [← Matrix.range_cons_cons_empty (f 0) (f 1) ![]]
    change span ℂ (Set.range ![f 0,f 1]) = W.1
    rw [he]
    change span ℂ (Set.range (W.1.subtype ∘ b)) = W.1
    rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  · rw [he]
    exact hi

lemma same_span (v w v' w' : Fin 4 → ℂ)
    (h : span ℂ {v',w'} = span ℂ {v,w}) :
    ∃ c : ℂ, c • pluckerVec v w = pluckerVec v' w' := by
  have hv : v' ∈ span ℂ {v,w} := by rw [← h]; exact subset_span (by simp)
  have hw : w' ∈ span ℂ {v,w} := by rw [← h]; exact subset_span (by simp)
  obtain ⟨a,b,ha⟩ := Submodule.mem_span_pair.mp hv
  obtain ⟨c,d,hb⟩ := Submodule.mem_span_pair.mp hw
  refine ⟨a*d-b*c, ?_⟩
  rw [← ha, ← hb]
  ext i
  fin_cases i <;> simp [pluckerVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul] <;> ring

lemma pivot (p : Fin 6 → ℂ) (hp : p ≠ 0) :
    ∃ i j : Fin 4, i < j ∧ alt p i j ≠ 0 := by
  by_contra! h
  apply hp
  funext k
  fin_cases k
  · exact h 0 1 (by decide)
  · exact h 0 2 (by decide)
  · exact h 0 3 (by decide)
  · exact h 1 2 (by decide)
  · exact h 1 3 (by decide)
  · exact h 2 3 (by decide)

set_option maxHeartbeats 1000000 in
lemma decomp (p : Fin 6 → ℂ) (hq : Q p = 0) (i j : Fin 4) (hij : i < j) :
    pluckerVec (fun k => alt p k i) (fun k => alt p k j) = alt p i j • p := by
  unfold Q at hq
  ext k
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> fin_cases k <;>
    simp [alt, pluckerVec, Pi.smul_apply, smul_eq_mul] <;>
    first | (ring; done) | (linear_combination hq; done) | linear_combination -hq

lemma col_mem (v w : Fin 4 → ℂ) (i : Fin 4) :
    (fun k => alt (pluckerVec v w) k i) ∈ span ℂ {v,w} := by
  apply Submodule.mem_span_pair.mpr
  refine ⟨w i,-v i,?_⟩
  funext k
  simp [alt_pl, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

lemma span_inj (v w v' w' : Fin 4 → ℂ) (h : LinearIndependent ℂ ![v,w])
    (h' : LinearIndependent ℂ ![v',w']) (c : ℂ)
    (hc : c • pluckerVec v' w' = pluckerVec v w) :
    span ℂ {v,w} = span ℂ {v',w'} := by
  let p := pluckerVec v w
  have hp : p ≠ 0 := (pl_ne v w).mp h
  obtain ⟨i,j,hij,hne⟩ := pivot p hp
  let a : Fin 4 → ℂ := fun k => alt p k i
  let b : Fin 4 → ℂ := fun k => alt p k j
  have hab : LinearIndependent ℂ ![a,b] := by
    apply (pl_ne a b).mpr
    change pluckerVec (fun k => alt p k i) (fun k => alt p k j) ≠ 0
    rw [decomp p (q_pl v w) i j hij]
    exact smul_ne_zero hne hp
  have hcspan (t : Fin 4) : (fun k => alt p k t) ∈ span ℂ {v',w'} := by
    have he : (fun k => alt p k t) = c • (fun k => alt (pluckerVec v' w') k t) := by
      funext k
      change alt (pluckerVec v w) k t = _
      rw [← hc, alt_smul]
      rfl
    rw [he]
    exact smul_mem _ _ (col_mem v' w' t)
  have e1 : span ℂ {a,b} = span ℂ {v,w} :=
    Submodule.eq_of_le_of_finrank_le (span_le.mpr (by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact col_mem v w i
      · exact col_mem v w j)) (by rw [dim_pair _ _ hab, dim_pair _ _ h])
  have e2 : span ℂ {a,b} = span ℂ {v',w'} :=
    Submodule.eq_of_le_of_finrank_le (span_le.mpr (by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hcspan i
      · exact hcspan j)) (by rw [dim_pair _ _ hab, dim_pair _ _ h'])
  exact e1.symm.trans e2

lemma closure_quad (S : Set P5) (h : ∀ p hp, Projectivization.mk ℂ p hp ∈ S → Q p = 0) :
    zariskiClosure S ⊆ PluckerQuadric := by
  intro q hq
  have hom (i : Fin 6) : (MvPolynomial.X i : MvPolynomial (Fin 6) ℂ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℂ i
  have hh : pluckerQuadricPoly.IsHomogeneous 2 :=
    (((hom 0).mul (hom 5)).sub ((hom 1).mul (hom 4))).add ((hom 2).mul (hom 3))
  exact hq 2 _ hh (fun u hu hs => (evalQ u).trans (h u hu hs)) q.rep q.rep_nonzero q.mk_rep

lemma deriv_pl (A : Type) [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    (v : Fin 4 → A) (x : A →ₐ[ℂ] ℂ) (a b : ℂ) :
    a • (fun j => x (pluckerVec v (fun i => D (v i)) j)) +
    b • (fun j => x (D (pluckerVec v (fun i => D (v i)) j))) =
    pluckerVec (evalVec x v) (a • evalVec x (fun i => D (v i)) +
      b • evalVec x (fun i => D (D (v i)))) := by
  ext j
  fin_cases j <;>
    simp [pluckerVec, evalVec, Derivation.leibniz, Pi.smul_apply, Pi.add_apply, smul_eq_mul] <;> ring

end OMA.P_mo_465987

open OMA.P_mo_465987 Submodule

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_465987.main := by
  classical
  choose v w hw hi using basis_pair
  let p (W : Grassmannian24) := pluckerVec (v W) (w W)
  have hn (W : Grassmannian24) : p W ≠ 0 := (pl_ne _ _).mp (hi W)
  let Φ (W : Grassmannian24) : PluckerQuadric :=
    ⟨Projectivization.mk ℂ (p W) (hn W), q_mk _ _ (q_pl _ _)⟩
  have compat (W : Grassmannian24) (a b : Fin 4 → ℂ)
      (hs : span ℂ {a,b} = W.1) (hl : LinearIndependent ℂ ![a,b]) :
      ∃ hne : pluckerVec a b ≠ 0, (Φ W).1 = Projectivization.mk ℂ _ hne := by
    refine ⟨(pl_ne _ _).mp hl, ?_⟩
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    exact same_span a b (v W) (w W) ((hw W).trans hs.symm)
  refine ⟨⟨Φ, ⟨?_, ?_⟩, compat⟩, ?_, ?_⟩
  · intro W W' he
    have he' := congrArg Subtype.val he
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp he'
    apply Subtype.ext
    rw [← hw W, ← hw W']
    exact span_inj _ _ _ _ (hi W) (hi W') c hc
  · intro q
    let r := q.1.rep
    have hq : Q r = 0 := by
      rw [← evalQ]
      exact q.2
    obtain ⟨i,j,hij,hne⟩ := pivot r q.1.rep_nonzero
    let a : Fin 4 → ℂ := fun k => alt r k i
    let b : Fin 4 → ℂ := fun k => alt r k j
    have hd : pluckerVec a b = alt r i j • r := decomp r hq i j hij
    have hl : LinearIndependent ℂ ![a,b] := (pl_ne _ _).mpr (by
      rw [hd]; exact smul_ne_zero hne q.1.rep_nonzero)
    let W : Grassmannian24 := ⟨span ℂ {a,b}, dim_pair _ _ hl⟩
    obtain ⟨hp,hp'⟩ := compat W a b rfl hl
    refine ⟨W, Subtype.ext (hp'.trans ?_)⟩
    rw [← q.1.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨_,hd.symm⟩
  · intro A _ _ D v
    apply closure_quad
    intro p hp h
    simp only [Set.mem_iUnion] at h
    obtain ⟨x,hx,a,b,hn,he⟩ := h
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp he.symm
    rw [← hc, q_smul, deriv_pl, q_pl, mul_zero]
  · intro v₀ v₁ v₂ _
    apply closure_quad
    intro p hp h
    obtain ⟨a,b,hn,he⟩ := h
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp he.symm
    have hd : a • pluckerVec v₀ v₁ + b • ((2 : ℂ) • pluckerVec v₀ v₂) =
        pluckerVec v₀ (a • v₁ + (b*2) • v₂) := by
      ext k
      fin_cases k <;> simp [pluckerVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul] <;> ring
    rw [← hc, q_smul, hd, q_pl, mul_zero]
