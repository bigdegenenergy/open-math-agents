import OMAStatements.S_mo_401685
import Mathlib

open OMA.S_mo_401685

namespace OMA.P_mo_401685

open scoped Matrix

universe u v

/-! ## Generic helpers -/

lemma zpow_sum_of_ne {k : Type*} [Field k] {a : k} (ha : a ≠ 0) {ι : Type*} (s : Finset ι)
    (f : ι → ℤ) : a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, zpow_add₀ ha, ih]

lemma nonneg_of_poly {k : Type*} [Field k] [Infinite k] (Q : Polynomial k) (c : k) (hc : c ≠ 0)
    (s : ℤ) (h : ∀ t : k, t ≠ 0 → Q.eval t = t ^ s * c) : 0 ≤ s := by
  by_contra hs
  push_neg at hs
  obtain ⟨n, hn⟩ : ∃ n : ℕ, s = -(n : ℤ) := ⟨s.natAbs, by omega⟩
  have hn0 : 0 < n := by omega
  have hroot : ∀ t : k, t ≠ 0 → (Q * Polynomial.X ^ n - Polynomial.C c).IsRoot t := by
    intro t ht
    have htn : t ^ n ≠ 0 := pow_ne_zero n ht
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, h t ht, hn, zpow_neg, zpow_natCast]
    calc (t ^ n)⁻¹ * c * t ^ n - c = c * ((t ^ n)⁻¹ * t ^ n) - c := by ring
      _ = 0 := by rw [inv_mul_cancel₀ htn]; ring
  have hR0 : Q * Polynomial.X ^ n - Polynomial.C c = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    exact (Set.infinite_univ.diff (Set.finite_singleton (0 : k))).mono
      (fun t ht => hroot t (by simpa using ht.2))
  have := congrArg (Polynomial.eval 0) hR0
  simp [zero_pow hn0.ne'] at this
  exact hc this

lemma eq_zero_of_forall_zpow {k : Type*} [Field k] [Infinite k] (c : k) (hc : c ≠ 0) (s : ℤ)
    (h : ∀ t : k, t ≠ 0 → c = t ^ s * c) : s = 0 := by
  have h1 := nonneg_of_poly (Polynomial.C c) c hc s
    (fun t ht => by rw [Polynomial.eval_C]; exact h t ht)
  have h2 := nonneg_of_poly (Polynomial.C c) c hc (-s) (fun t ht => by
    rw [Polynomial.eval_C, ← inv_zpow']; exact h t⁻¹ (inv_ne_zero ht))
  omega

lemma exists_poly_affine {k : Type*} [Field k] {ι : Type*} (f : MvPolynomial ι k) (a b : ι → k) :
    ∃ Q : Polynomial k, ∀ t, Q.eval t = MvPolynomial.eval (fun i => a i * t + b i) f := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c, fun t => by simp⟩
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P + Q, fun t => by simp [hP, hQ]⟩
  | mul_X p i hp =>
    obtain ⟨P, hP⟩ := hp
    exact ⟨P * (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)), fun t => by simp [hP]⟩

section evalRep
variable {V E : Type u} {src dst : E → V} {α : V → ℕ} {k : Type v}

lemma evalRep_mul [CommSemiring k] (M : RepSpace src dst α k) (p q : MvPolynomial (RepVar src dst α) k) :
    evalRep M (p * q) = evalRep M p * evalRep M q := by simp [evalRep]

lemma evalRep_add [CommSemiring k] (M : RepSpace src dst α k) (p q : MvPolynomial (RepVar src dst α) k) :
    evalRep M (p + q) = evalRep M p + evalRep M q := by simp [evalRep]

lemma evalRep_pow [CommSemiring k] (M : RepSpace src dst α k) (p : MvPolynomial (RepVar src dst α) k)
    (m : ℕ) : evalRep M (p ^ m) = evalRep M p ^ m := by simp [evalRep]

lemma evalRep_C [CommSemiring k] (M : RepSpace src dst α k) (c : k) :
    evalRep M (MvPolynomial.C c : MvPolynomial (RepVar src dst α) k) = c := by simp [evalRep]

lemma evalRep_zero [CommSemiring k] (M : RepSpace src dst α k) :
    evalRep M (0 : MvPolynomial (RepVar src dst α) k) = 0 := by simp [evalRep]

lemma eq_of_evalRep [Field k] [Infinite k] {p q : MvPolynomial (RepVar src dst α) k}
    (h : ∀ M : RepSpace src dst α k, evalRep M p = evalRep M q) : p = q := by
  apply MvPolynomial.funext
  intro x
  exact h (fun e i j => x ⟨e, i, j⟩)

end evalRep

/-! ## Diagonal elements of `GL` -/

noncomputable def dg {m : ℕ} {k : Type v} [Field k] (S : Finset (Fin m)) (t : k) (ht : t ≠ 0) :
    Matrix.GeneralLinearGroup (Fin m) k :=
  ⟨Matrix.diagonal (fun i => if i ∈ S then t else 1),
    Matrix.diagonal (fun i => if i ∈ S then t⁻¹ else 1),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
       split_ifs <;> simp [ht],
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
       split_ifs <;> simp [ht]⟩

lemma dg_val {m : ℕ} {k : Type v} [Field k] (S : Finset (Fin m)) (t : k) (ht : t ≠ 0) :
    (dg S t ht).val = Matrix.diagonal (fun i => if i ∈ S then t else 1) := rfl

lemma dg_inv_val {m : ℕ} {k : Type v} [Field k] (S : Finset (Fin m)) (t : k) (ht : t ≠ 0) :
    ((dg S t ht)⁻¹).val = Matrix.diagonal (fun i => if i ∈ S then t⁻¹ else 1) := rfl

lemma dg_det {m : ℕ} {k : Type v} [Field k] (S : Finset (Fin m)) (t : k) (ht : t ≠ 0) :
    (dg S t ht).val.det = t ^ S.card := by
  rw [dg_val, Matrix.det_diagonal, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

lemma det_GL_ne_zero {m : Type*} [Fintype m] [DecidableEq m] {k : Type v} [Field k]
    (u : Matrix.GeneralLinearGroup m k) : (u : Matrix m m k).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp u.isUnit).ne_zero

lemma det_inv_val {m : Type*} [Fintype m] [DecidableEq m] {k : Type v} [Field k]
    (u : Matrix.GeneralLinearGroup m k) :
    ((u⁻¹ : Matrix.GeneralLinearGroup m k) : Matrix m m k).det = ((u : Matrix m m k).det)⁻¹ := by
  have h := congrArg Matrix.det (Units.inv_mul u)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact eq_inv_of_mul_eq_one_left h

lemma glAction_scalar {V E : Type u} {src dst : E → V} {α : V → ℕ} {k : Type v} [Field k]
    (t : k) (ht : t ≠ 0) (M : RepSpace src dst α k) :
    glAction (fun v => dg (m := α v) Finset.univ t ht) M = M := by
  funext e
  ext i j
  show ((dg (m := α (dst e)) Finset.univ t ht).val * M e *
    ((dg (m := α (src e)) Finset.univ t ht)⁻¹).val) i j = M e i j
  rw [dg_val, dg_inv_val, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Finset.mem_univ, if_true]
  field_simp

/-! ## Adapted bases -/

lemma exists_adapted {k : Type v} [Field k] {m : ℕ} (p : Submodule k (Fin m → k)) :
    ∃ (b : Module.Basis (Fin m) k (Fin m → k)) (S : Finset (Fin m)),
      S.card = Module.finrank k p ∧ (∀ j ∈ S, b j ∈ p) ∧
      (∀ w ∈ p, ∀ i ∉ S, b.repr w i = 0) := by
  classical
  obtain ⟨q, hq⟩ := p.exists_isCompl
  let b0 : Module.Basis (Fin (Module.finrank k p) ⊕ Fin (Module.finrank k q)) k (Fin m → k) :=
    ((Module.finBasis k p).prod (Module.finBasis k q)).map (Submodule.prodEquivOfIsCompl p q hq)
  have hc : Fintype.card (Fin (Module.finrank k p) ⊕ Fin (Module.finrank k q)) = m := by
    rw [← Module.finrank_eq_card_basis b0, Module.finrank_fin_fun]
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨b0.reindex e, Finset.univ.map (Function.Embedding.inl.trans e.toEmbedding), ?_, ?_, ?_⟩
  · simp
  · intro j hj
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at hj
    obtain ⟨a, rfl⟩ := hj
    simp [b0, Module.Basis.prod_apply]
  · intro w hw i hi
    rw [Module.Basis.repr_reindex_apply]
    rcases h : e.symm i with a | c
    · exfalso
      apply hi
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨a, by simp [← h]⟩
    · have hs : (Submodule.prodEquivOfIsCompl p q hq).symm w = ((⟨w, hw⟩ : p), (0 : q)) :=
        Submodule.prodEquivOfIsCompl_symm_apply_left p q hq ⟨w, hw⟩
      simp [b0, Module.Basis.map_repr, hs]

lemma basis_mulVec {k : Type v} [Field k] {m : ℕ} (b : Module.Basis (Fin m) k (Fin m → k))
    (y : Fin m → k) : b.toMatrix (Pi.basisFun k (Fin m)) *ᵥ y = b.repr y := by
  have := LinearMap.toMatrix_mulVec_repr (Pi.basisFun k (Fin m)) b LinearMap.id y
  rw [LinearMap.toMatrix_id_eq_basis_toMatrix] at this
  have hy : ⇑((Pi.basisFun k (Fin m)).repr y) = y := funext fun x => by simp
  rw [hy] at this
  simpa using this

/-! ## Part 1 -/

theorem part1 {V E : Type u} [Fintype V]
    (src dst : E → V) (α : V → ℕ) {k : Type v} [Field k] [Infinite k]
    (σ : V → ℤ) (f : MvPolynomial (RepVar src dst α) k)
    (hf : IsSemiInvariant src dst α σ f) (M : RepSpace src dst α k) (hM : evalRep M f ≠ 0) :
    (∑ v : V, σ v * (α v : ℤ) = 0) ∧
    (∀ W : ∀ v : V, Submodule k (Fin (α v) → k),
      IsSubrep M W → 0 ≤ ∑ v : V, σ v * (Module.finrank k (W v) : ℤ)) := by
  classical
  constructor
  · apply eq_zero_of_forall_zpow (evalRep M f) hM
    intro t ht
    have h := hf (fun v => dg (m := α v) Finset.univ t ht) M
    beta_reduce at h
    rw [glAction_scalar] at h
    refine h.trans ?_
    congr 1
    rw [zpow_sum_of_ne ht]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [dg_det, Finset.card_univ, Fintype.card_fin, ← zpow_natCast, ← zpow_mul, mul_comm]
  · intro W hW
    have hb := fun v => exists_adapted (W v)
    choose b S hcard hin hout using hb
    let Pm : ∀ v, Matrix (Fin (α v)) (Fin (α v)) k :=
      fun v => (Pi.basisFun k (Fin (α v))).toMatrix (b v)
    let Pinv : ∀ v, Matrix (Fin (α v)) (Fin (α v)) k :=
      fun v => (b v).toMatrix (Pi.basisFun k (Fin (α v)))
    let g0 : GLProd α k := fun v => ⟨Pinv v, Pm v, (b v).toMatrix_mul_toMatrix_flip _,
      (Pi.basisFun k _).toMatrix_mul_toMatrix_flip _⟩
    set M' := glAction g0 M with hM'
    have hentry : ∀ e i j, M' e i j = (b (dst e)).repr ((M e) *ᵥ (b (src e) j)) i := by
      intro e i j
      have hcol : (fun x => Pm (src e) x j) = b (src e) j := by
        funext x
        simp [Pm, Module.Basis.toMatrix_apply]
      calc M' e i j = ((Pinv (dst e) * M e) *ᵥ (fun x => Pm (src e) x j)) i := rfl
        _ = (b (dst e)).repr ((M e) *ᵥ (b (src e) j)) i := by
          rw [hcol, ← Matrix.mulVec_mulVec, basis_mulVec]
    have hzero : ∀ e i j, j ∈ S (src e) → i ∉ S (dst e) → M' e i j = 0 := by
      intro e i j hj hi
      rw [hentry]
      exact hout _ _ (hW e _ (hin _ j hj)) i hi
    have hM'0 : evalRep M' f ≠ 0 := by
      rw [hM', hf g0 M]
      refine mul_ne_zero ?_ hM
      exact Finset.prod_ne_zero_iff.mpr fun v _ => zpow_ne_zero _ (det_GL_ne_zero _)
    let A : RepVar src dst α → k := fun x =>
      if x.2.1 ∈ S (dst x.1) ∧ x.2.2 ∉ S (src x.1) then M' x.1 x.2.1 x.2.2 else 0
    let B : RepVar src dst α → k := fun x =>
      if x.2.1 ∈ S (dst x.1) ∧ x.2.2 ∉ S (src x.1) then 0 else M' x.1 x.2.1 x.2.2
    obtain ⟨Q, hQ⟩ := exists_poly_affine f A B
    have key := nonneg_of_poly Q (evalRep M' f) hM'0 (∑ v, σ v * ((S v).card : ℤ)) (fun t ht => by
      rw [hQ]
      have h := hf (fun v => dg (S v) t ht) M'
      beta_reduce at h
      have hfun : (fun x : RepVar src dst α =>
          glAction (fun v => dg (S v) t ht) M' x.1 x.2.1 x.2.2) = (fun x => A x * t + B x) := by
        funext x
        rcases x with ⟨e, i, j⟩
        simp only [glAction, dg_val, dg_inv_val, Matrix.mul_diagonal, Matrix.diagonal_mul, A, B]
        by_cases hi : i ∈ S (dst e) <;> by_cases hj : j ∈ S (src e)
        · simp [hi, hj]
          field_simp
        · simp [hi, hj]
          ring
        · simp [hi, hj, hzero e i j hj hi]
        · simp [hi, hj]
      have hact : evalRep (glAction (fun v => dg (S v) t ht) M') f =
          MvPolynomial.eval (fun x => A x * t + B x) f :=
        congrArg (fun F => MvPolynomial.eval F f) hfun
      rw [← hact, h]
      congr 1
      rw [zpow_sum_of_ne ht]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [dg_det, ← zpow_natCast, ← zpow_mul, mul_comm])
    simpa [hcard] using key

/-! ## Part 2 -/

section P2
variable {V E : Type u} (src dst : E → V) (α β : V → ℕ)

abbrev DI := Σ v : V, Fin (α v) × Fin (β v)
abbrev CI := Σ e : E, Fin (α (dst e)) × Fin (β (src e))

def Tlin (R : Type*) [CommRing R] (Mr : ∀ e, Matrix (Fin (α (dst e))) (Fin (α (src e))) R)
    (Nr : ∀ e, Matrix (Fin (β (dst e))) (Fin (β (src e))) R) :
    (DI α β → R) →ₗ[R] (CI src dst α β → R) where
  toFun x r := ∑ a, Mr r.1 r.2.1 a * x ⟨src r.1, a, r.2.2⟩ -
    ∑ b, x ⟨dst r.1, r.2.1, b⟩ * Nr r.1 b r.2.2
  map_add' x y := by
    funext r
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring

def Xm {R : Type*} (x : DI α β → R) (v : V) : Matrix (Fin (α v)) (Fin (β v)) R :=
  Matrix.of fun a b => x ⟨v, a, b⟩

lemma Tlin_apply (R : Type*) [CommRing R] (Mr : ∀ e, Matrix (Fin (α (dst e))) (Fin (α (src e))) R)
    (Nr : ∀ e, Matrix (Fin (β (dst e))) (Fin (β (src e))) R) (x : DI α β → R) (e : E) (i j) :
    Tlin src dst α β R Mr Nr x ⟨e, i, j⟩ =
      (Mr e * Xm α β x (src e) - Xm α β x (dst e) * Nr e) i j := by
  simp [Tlin, Xm, Matrix.mul_apply]

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

noncomputable def Amat (R : Type*) [CommRing R]
    (Mr : ∀ e, Matrix (Fin (α (dst e))) (Fin (α (src e))) R)
    (Nr : ∀ e, Matrix (Fin (β (dst e))) (Fin (β (src e))) R) :
    Matrix (CI src dst α β) (DI α β) R :=
  LinearMap.toMatrix' (Tlin src dst α β R Mr Nr)

lemma Amat_mulVec (R : Type*) [CommRing R]
    (Mr : ∀ e, Matrix (Fin (α (dst e))) (Fin (α (src e))) R)
    (Nr : ∀ e, Matrix (Fin (β (dst e))) (Fin (β (src e))) R) (x : DI α β → R) :
    Amat src dst α β R Mr Nr *ᵥ x = Tlin src dst α β R Mr Nr x := by
  simp [Amat]

lemma Amat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (Mr : ∀ e, Matrix (Fin (α (dst e))) (Fin (α (src e))) R)
    (Nr : ∀ e, Matrix (Fin (β (dst e))) (Fin (β (src e))) R) :
    (Amat src dst α β R Mr Nr).map f =
      Amat src dst α β S (fun e => (Mr e).map f) (fun e => (Nr e).map f) := by
  ext r c
  rcases r with ⟨e, i, j⟩
  simp only [Amat, Matrix.map_apply, LinearMap.toMatrix'_apply, Tlin_apply, Matrix.sub_apply,
    Matrix.mul_apply, Xm, Matrix.of_apply, map_sub, map_sum, map_mul, Pi.single_apply,
    apply_ite f, map_one, map_zero]

noncomputable def eD (hsq : ∑ v : V, α v * β v = ∑ e : E, α (dst e) * β (src e)) :
    DI α β ≃ CI src dst α β :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_sigma, Fintype.card_sigma]
    simpa using hsq)

noncomputable def Xgen (k : Type v) [Field k] :
    ∀ e, Matrix (Fin (α (dst e))) (Fin (α (src e))) (MvPolynomial (RepVar src dst α) k) :=
  fun e => Matrix.of fun i a => MvPolynomial.X ⟨e, i, a⟩

noncomputable def cN {k : Type v} [Field k]
    (hsq : ∑ v : V, α v * β v = ∑ e : E, α (dst e) * β (src e))
    (N : RepSpace src dst β k) : MvPolynomial (RepVar src dst α) k :=
  Matrix.det ((Amat src dst α β _ (Xgen src dst α k)
    (fun e => (N e).map MvPolynomial.C)).submatrix id (eD src dst α β hsq).symm)

lemma eval_cN {k : Type v} [Field k]
    (hsq : ∑ v : V, α v * β v = ∑ e : E, α (dst e) * β (src e))
    (N : RepSpace src dst β k) (M : RepSpace src dst α k) :
    evalRep M (cN src dst α β hsq N) =
      Matrix.det ((Amat src dst α β k M N).submatrix id (eD src dst α β hsq).symm) := by
  unfold evalRep cN
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, Amat_map]
  have h1 : (fun e => (Xgen src dst α k e).map
      (MvPolynomial.eval (fun x : RepVar src dst α => M x.1 x.2.1 x.2.2))) = M := by
    funext e
    ext i a
    simp [Xgen]
  have h2 : (fun e => ((N e).map MvPolynomial.C).map
      (MvPolynomial.eval (fun x : RepVar src dst α => M x.1 x.2.1 x.2.2))) = N := by
    funext e
    ext i a
    simp
  rw [h1, h2]

lemma quiver_iff {k : Type v} [Field k] (N : RepSpace src dst β k) (M : RepSpace src dst α k)
    (w : DI α β → k) :
    IsQuiverHom N M (Xm α β w) ↔ Tlin src dst α β k M N w = 0 := by
  constructor
  · intro h
    funext r
    rcases r with ⟨e, i, j⟩
    rw [Tlin_apply, h e, sub_self]
    rfl
  · intro h e
    ext i j
    have := congrFun h ⟨e, i, j⟩
    rw [Tlin_apply] at this
    simpa [sub_eq_zero] using this

lemma hom_iff {k : Type v} [Field k] (N : RepSpace src dst β k) (M : RepSpace src dst α k) :
    (∃ w : DI α β → k, w ≠ 0 ∧ Tlin src dst α β k M N w = 0) ↔
      ¬ ∀ φ : ∀ v : V, Matrix (Fin (α v)) (Fin (β v)) k, IsQuiverHom N M φ → φ = 0 := by
  constructor
  · rintro ⟨w, hw, hT⟩ hall
    apply hw
    have h0 := hall (Xm α β w) ((quiver_iff src dst α β N M w).mpr hT)
    funext d
    rcases d with ⟨v, a, b⟩
    have := congrFun (congrFun (congrFun h0 v) a) b
    simpa [Xm] using this
  · intro h
    push_neg at h
    obtain ⟨φ, hφ, hne⟩ := h
    refine ⟨fun d => φ d.1 d.2.1 d.2.2, ?_, (quiver_iff src dst α β N M _).mp hφ⟩
    intro h0
    apply hne
    funext v
    ext a b
    exact congrFun h0 ⟨v, a, b⟩

lemma det_iff {k : Type v} [Field k]
    (hsq : ∑ v : V, α v * β v = ∑ e : E, α (dst e) * β (src e))
    (N : RepSpace src dst β k) (M : RepSpace src dst α k) :
    Matrix.det ((Amat src dst α β k M N).submatrix id (eD src dst α β hsq).symm) ≠ 0 ↔
      ∀ φ : ∀ v : V, Matrix (Fin (α v)) (Fin (β v)) k, IsQuiverHom N M φ → φ = 0 := by
  rw [← not_iff_not, not_not, ← hom_iff, ← Matrix.exists_mulVec_eq_zero_iff]
  set e := eD src dst α β hsq
  constructor
  · rintro ⟨x, hx, hBx⟩
    refine ⟨x ∘ e, ?_, ?_⟩
    · intro h0
      apply hx
      funext c
      have := congrFun h0 (e.symm c)
      simpa using this
    · rw [Matrix.submatrix_mulVec_equiv, Amat_mulVec] at hBx
      simpa using hBx
  · rintro ⟨w, hw, hT⟩
    refine ⟨w ∘ e.symm, ?_, ?_⟩
    · intro h0
      apply hw
      funext d
      have := congrFun h0 (e d)
      simpa using this
    · rw [Matrix.submatrix_mulVec_equiv, Amat_mulVec]
      have : (w ∘ ⇑e.symm) ∘ ⇑e.symm.symm = w := by
        funext d
        simp
      rw [this, hT]
      rfl

end P2

section Kmat

lemma det_bd' {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (K : ∀ i, Matrix (X i) (X i) R) :
    (Matrix.blockDiagonal' K).det = ∏ i, (K i).det := by
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  rw [(Matrix.blockTriangular_blockDiagonal' K).det]
  have h1 : ∀ a, (Matrix.toSquareBlock (Matrix.blockDiagonal' K) Sigma.fst a).det = (K a).det := by
    intro a
    rw [← Matrix.det_submatrix_equiv_self (Equiv.sigmaSubtype a).symm]
    congr 1
    ext y y'
    simp [Matrix.toSquareBlock_def, Equiv.sigmaSubtype, Matrix.blockDiagonal'_apply_eq]
  simp only [h1]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro a _ ha
  haveI : IsEmpty (X a) := ⟨fun y => ha (Finset.mem_image.mpr ⟨⟨a, y⟩, Finset.mem_univ _, rfl⟩)⟩
  exact Matrix.det_isEmpty

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def Kmat (m n : ι → ℕ) (G : ∀ i, Matrix (Fin (m i)) (Fin (m i)) R) :
    Matrix (Σ i, Fin (m i) × Fin (n i)) (Σ i, Fin (m i) × Fin (n i)) R :=
  Matrix.blockDiagonal' fun i => Matrix.kronecker (G i) (1 : Matrix (Fin (n i)) (Fin (n i)) R)

lemma Kmat_mulVec (m n : ι → ℕ) (G : ∀ i, Matrix (Fin (m i)) (Fin (m i)) R)
    (x : (Σ i, Fin (m i) × Fin (n i)) → R) (i : ι) (a : Fin (m i)) (b : Fin (n i)) :
    (Kmat m n G *ᵥ x) ⟨i, a, b⟩ = ∑ a', G i a a' * x ⟨i, a', b⟩ := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp [Kmat, Matrix.blockDiagonal'_apply_eq, Fintype.sum_prod_type, Matrix.one_apply]
  · intro i' _ hi'
    apply Finset.sum_eq_zero
    intro y _
    rw [Kmat, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hi'), zero_mul]
  · simp

lemma det_Kmat (m n : ι → ℕ) (G : ∀ i, Matrix (Fin (m i)) (Fin (m i)) R) :
    (Kmat m n G).det = ∏ i, (G i).det ^ n i := by
  rw [Kmat, det_bd']
  refine Finset.prod_congr rfl fun i _ => ?_
  have := Matrix.det_kronecker (G i) (1 : Matrix (Fin (n i)) (Fin (n i)) R)
  simp only [Matrix.det_one, one_pow, mul_one, Fintype.card_fin] at this
  exact this

end Kmat

section P2b
variable {V E : Type u} (src dst : E → V) (α β : V → ℕ)
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

lemma Xm_Kmat {k : Type v} [Field k] (G : ∀ v, Matrix (Fin (α v)) (Fin (α v)) k)
    (x : DI α β → k) (v : V) :
    Xm α β (Kmat α β G *ᵥ x) v = G v * Xm α β x v := by
  ext a b
  simp [Xm, Kmat_mulVec, Matrix.mul_apply]

lemma Amat_equivariant {k : Type v} [Field k] (g : GLProd α k) (M : RepSpace src dst α k)
    (N : RepSpace src dst β k) :
    Amat src dst α β k (glAction g M) N * Kmat α β (fun v => (g v).val) =
      Kmat (fun e => α (dst e)) (fun e => β (src e)) (fun e => (g (dst e)).val) *
        Amat src dst α β k M N := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Amat_mulVec]
  funext r
  rcases r with ⟨e, i, j⟩
  rw [Kmat_mulVec, Tlin_apply]
  simp only [Tlin_apply]
  rw [Xm_Kmat, Xm_Kmat, ← Matrix.mul_apply]
  refine congrArg (fun Z : Matrix _ _ k => Z i j) ?_
  simp only [glAction, Matrix.mul_sub, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((g (src e))⁻¹).val, Units.inv_mul, Matrix.one_mul]

lemma cN_semi {k : Type v} [Field k]
    (hsq : ∑ v : V, α v * β v = ∑ e : E, α (dst e) * β (src e))
    (N : RepSpace src dst β k) (g : GLProd α k) (M : RepSpace src dst α k) :
    Matrix.det ((Amat src dst α β k (glAction g M) N).submatrix id (eD src dst α β hsq).symm) =
      (∏ v : V, (Matrix.det (g v).val) ^
        ((∑ e : E, if dst e = v then (β (src e) : ℤ) else 0) - (β v : ℤ))) *
      Matrix.det ((Amat src dst α β k M N).submatrix id (eD src dst α β hsq).symm) := by
  set e := eD src dst α β hsq
  set P := Kmat α β (fun v => (g v).val)
  set Q := Kmat (fun e => α (dst e)) (fun e => β (src e)) (fun e => (g (dst e)).val)
  have hmat : (Amat src dst α β k (glAction g M) N).submatrix id e.symm * P.submatrix e.symm e.symm =
      Q * (Amat src dst α β k M N).submatrix id e.symm := by
    rw [Matrix.submatrix_mul_equiv, Amat_equivariant]
    ext r c
    simp [Matrix.mul_apply, Matrix.submatrix_apply, Q]
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self] at hdet
  have hP : P.det = ∏ v, (g v).val.det ^ β v := det_Kmat _ _ _
  have hQ : Q.det = ∏ e, (g (dst e)).val.det ^ β (src e) := det_Kmat _ _ _
  have hd : ∀ v, (g v).val.det ≠ 0 := fun v => det_GL_ne_zero _
  have hP0 : P.det ≠ 0 := by
    rw [hP]
    exact Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (hd v)
  have hχ : (∏ v : V, (Matrix.det (g v).val) ^
        ((∑ e : E, if dst e = v then (β (src e) : ℤ) else 0) - (β v : ℤ))) * P.det = Q.det := by
    rw [hP, hQ, ← Finset.prod_mul_distrib]
    have : ∀ v, (Matrix.det (g v).val) ^
        ((∑ e : E, if dst e = v then (β (src e) : ℤ) else 0) - (β v : ℤ)) *
          (g v).val.det ^ β v =
        ∏ e, (if dst e = v then (g (dst e)).val.det ^ β (src e) else 1) := by
      intro v
      rw [← zpow_natCast, ← zpow_add₀ (hd v), sub_add_cancel, zpow_sum_of_ne (hd v)]
      refine Finset.prod_congr rfl fun e _ => ?_
      split_ifs with h
      · subst h
        rw [zpow_natCast]
      · simp
    simp_rw [this]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp
  apply mul_right_cancel₀ hP0
  rw [hdet, ← hχ]
  ring

theorem part2 (hsq : ∑ v : V, α v * β v = ∑ e : E, α (dst e) * β (src e)) {k : Type v} [Field k]
    (N : RepSpace src dst β k) :
    ∃ cN : MvPolynomial (RepVar src dst α) k,
      IsSemiInvariant src dst α
        (fun v => (∑ e : E, if dst e = v then (β (src e) : ℤ) else 0) - (β v : ℤ)) cN ∧
      ∀ M : RepSpace src dst α k,
        evalRep M cN ≠ 0 ↔
          (∀ φ : ∀ v : V, Matrix (Fin (α v)) (Fin (β v)) k,
            IsQuiverHom N M φ → φ = 0) := by
  refine ⟨cN src dst α β hsq N, ?_, ?_⟩
  · intro g M
    rw [eval_cN, eval_cN]
    exact cN_semi src dst α β hsq N g M
  · intro M
    rw [eval_cN]
    exact det_iff src dst α β hsq N M

end P2b

/-! ## Part 3 -/

theorem part3 {V E : Type u} [Fintype V] (src dst : E → V) (α : V → ℕ) {k : Type v} [Field k]
    (M₀ : RepSpace src dst α k)
    (hd : ∀ p : MvPolynomial (RepVar src dst α) k,
      (∀ g : GLProd α k, evalRep (glAction g M₀) p = 0) → p = 0)
    (σ : V → ℤ) (f₁ f₂ : MvPolynomial (RepVar src dst α) k)
    (h₁ : IsSemiInvariant src dst α σ f₁) (h₂ : IsSemiInvariant src dst α σ f₂) :
    ∃ c₁ c₂ : k, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
      MvPolynomial.C c₁ * f₁ + MvPolynomial.C c₂ * f₂ = 0 := by
  by_cases h : evalRep M₀ f₁ = 0 ∧ evalRep M₀ f₂ = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    have : f₁ = 0 := hd f₁ (fun g => by rw [h₁ g M₀, h.1, mul_zero])
    simp [this]
  · refine ⟨evalRep M₀ f₂, -evalRep M₀ f₁, ?_, ?_⟩
    · by_contra hc
      push_neg at hc
      exact h ⟨neg_eq_zero.mp hc.2, hc.1⟩
    · apply hd
      intro g
      rw [evalRep_add, evalRep_mul, evalRep_mul, evalRep_C, evalRep_C, h₁ g M₀, h₂ g M₀]
      ring

/-! ## Part 4 -/

abbrev s2 : Unit → Fin 2 := fun _ => 0
abbrev d2 : Unit → Fin 2 := fun _ => 1
abbrev a2 (n : ℕ) : Fin 2 → ℕ := fun _ => n

lemma evalRep_det (n : ℕ) {k : Type v} [Field k] (M : RepSpace s2 d2 (a2 n) k) :
    evalRep M (detPolyA2 n k) = (M ()).det := by
  unfold evalRep detPolyA2
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply]

lemma det_semi (n : ℕ) {k : Type v} [Field k] :
    IsSemiInvariant s2 d2 (a2 n) (fun v : Fin 2 => if v = 1 then (1 : ℤ) else -1)
      (detPolyA2 n k) := by
  intro g M
  rw [evalRep_det, evalRep_det]
  simp only [glAction, s2, d2, Matrix.det_mul, det_inv_val, Fin.prod_univ_two]
  norm_num [zpow_neg_one] <;> ring

lemma unit_iff (n : ℕ) {k : Type v} [Field k] (M : RepSpace s2 d2 (a2 n) k) :
    evalRep M (detPolyA2 n k) ≠ 0 ↔ IsUnit (M ()) := by
  rw [evalRep_det, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

lemma A2_third (n : ℕ) (hn : 0 < n) {k : Type v} [Field k] [Infinite k] (σ : Fin 2 → ℤ)
    (f : MvPolynomial (RepVar s2 d2 (a2 n)) k) (hf : IsSemiInvariant s2 d2 (a2 n) σ f) :
    (σ 0 + σ 1 ≠ 0 ∨ σ 1 < 0 → f = 0) ∧
    (∀ m : ℕ, σ 1 = (m : ℤ) →
      ∃ c : k, f = (MvPolynomial.C c : MvPolynomial (RepVar s2 d2 (a2 n)) k) *
        (detPolyA2 n k) ^ m) := by
  have hA : σ 0 + σ 1 ≠ 0 → f = 0 := by
    intro hs
    apply eq_of_evalRep
    intro M
    rw [evalRep_zero]
    by_contra hM
    apply hs
    have h := eq_zero_of_forall_zpow (evalRep M f) hM ((n : ℤ) * (σ 0 + σ 1)) (fun t ht => by
      have h := hf (fun v => dg (m := a2 n v) Finset.univ t ht) M
      beta_reduce at h
      rw [glAction_scalar] at h
      refine h.trans ?_
      congr 1
      rw [Fin.prod_univ_two]
      simp only [dg_det, Finset.card_univ, Fintype.card_fin, a2]
      rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ ht, mul_add])
    rcases mul_eq_zero.mp h with h | h
    · omega
    · exact h
  have hB : σ 1 < 0 → f = 0 := by
    intro hs
    apply eq_of_evalRep
    intro M
    rw [evalRep_zero]
    by_contra hM
    obtain ⟨Q, hQ⟩ := exists_poly_affine f (fun x => M x.1 x.2.1 x.2.2) (fun _ => 0)
    have h := nonneg_of_poly Q (evalRep M f) hM ((n : ℤ) * σ 1) (fun t ht => by
      rw [hQ]
      let g : GLProd (a2 n) k := fun v => if v = 1 then dg Finset.univ t ht else 1
      have h := hf g M
      have hfun : (fun x : RepVar s2 d2 (a2 n) => glAction g M x.1 x.2.1 x.2.2) =
          (fun x => M x.1 x.2.1 x.2.2 * t + 0) := by
        funext x
        rcases x with ⟨e, i, j⟩
        cases e
        simp [glAction, g, s2, d2, dg_val, Matrix.diagonal_mul]
        ring
      have hact : evalRep (glAction g M) f = MvPolynomial.eval (fun x => M x.1 x.2.1 x.2.2 * t + 0) f :=
        congrArg (fun F => MvPolynomial.eval F f) hfun
      rw [← hact, h]
      congr 1
      rw [Fin.prod_univ_two]
      simp only [g, if_neg (show (0 : Fin 2) ≠ 1 by decide), if_pos rfl, Units.val_one,
        Matrix.det_one, one_zpow, one_mul, dg_det, Finset.card_univ, Fintype.card_fin, a2]
      rw [← zpow_natCast, ← zpow_mul])
    have : (n : ℤ) * σ 1 < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hn) hs
    omega
  have hC : σ 0 + σ 1 = 0 → ∀ m : ℕ, σ 1 = (m : ℤ) →
      ∃ c : k, f = (MvPolynomial.C c : MvPolynomial (RepVar s2 d2 (a2 n)) k) *
        (detPolyA2 n k) ^ m := by
    intro hs m hm
    let I : RepSpace s2 d2 (a2 n) k := fun _ => 1
    refine ⟨evalRep I f, ?_⟩
    have hdetI : evalRep I (detPolyA2 n k) = 1 := by
      rw [evalRep_det]
      exact Matrix.det_one
    have hD0 : detPolyA2 n k ≠ 0 := by
      intro h
      rw [h, evalRep_zero] at hdetI
      exact zero_ne_one hdetI
    have key : ∀ M : RepSpace s2 d2 (a2 n) k, evalRep M f * evalRep M (detPolyA2 n k) =
        evalRep I f * evalRep M (detPolyA2 n k) ^ m * evalRep M (detPolyA2 n k) := by
      intro M
      rw [evalRep_det]
      by_cases hM : (M ()).det = 0
      · simp [hM]
      · have hu : IsUnit (M () : Matrix (Fin n) (Fin n) k) :=
          (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hM)
        let g : GLProd (a2 n) k := fun v => if v = 1 then hu.unit else 1
        have hact : glAction g I = M := by
          funext e
          cases e
          simp [glAction, g, I, s2, d2]
        have h := hf g I
        rw [hact] at h
        rw [h]
        have hχ : (∏ v : Fin 2, (Matrix.det (g v).val) ^ σ v) = (M ()).det ^ m := by
          rw [Fin.prod_univ_two]
          simp only [g, if_neg (show (0 : Fin 2) ≠ 1 by decide), if_pos rfl, Units.val_one,
            Matrix.det_one, one_zpow, one_mul, IsUnit.unit_spec, hm, zpow_natCast]
        rw [hχ]
        ring
    have hpoly : f * detPolyA2 n k =
        (MvPolynomial.C (evalRep I f) * detPolyA2 n k ^ m) * detPolyA2 n k := by
      apply eq_of_evalRep
      intro M
      rw [evalRep_mul, evalRep_mul, evalRep_mul, evalRep_C, evalRep_pow]
      exact key M
    exact mul_right_cancel₀ hD0 hpoly
  refine ⟨fun h => h.elim hA hB, fun m hm => ?_⟩
  by_cases hs : σ 0 + σ 1 = 0
  · exact hC hs m hm
  · exact ⟨0, by rw [hA hs]; simp⟩

end OMA.P_mo_401685

open OMA.P_mo_401685
theorem OMA.solution : type_of% @OMA.S_mo_401685.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V E _ src dst α k _ _ σ f hf M hM
    exact part1 src dst α σ f hf M hM
  · intro V E _ _ _ src dst α β k _ hsq N
    classical
    exact part2 src dst α β hsq N
  · intro V E _ src dst α k _ M₀ hd σ f₁ f₂ h₁ h₂
    exact part3 src dst α M₀ hd σ f₁ f₂ h₁ h₂
  · intro n hn k _ _ srcA2 dstA2 αA2 σDet
    exact ⟨det_semi n, unit_iff n, A2_third n hn⟩
