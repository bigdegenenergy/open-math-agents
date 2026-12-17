import OMAStatements.S_mo_466907
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

open OMA.S_mo_466907

namespace OMA.P_mo_466907

theorem succAbove_comm {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j) (k : Fin (n + 1)) :
    i.castSucc.succAbove (j.succAbove k) = j.succ.succAbove (i.succAbove k) := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  rcases k with ⟨k, hk⟩
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.le_def] at *
  split_ifs <;> simp at * <;> lia

theorem face_face {P : Type 0} [Preorder P] {n : ℕ} (i j : Fin (n + 2)) (σ : Simplex P (n + 2))
    (h : i ≤ j) : face j (face i.castSucc σ) = face i (face j.succ σ) := by
  apply Subtype.ext
  funext k
  simp only [face, Function.comp_apply]
  rw [succAbove_comm h]

theorem dd {P : Type 0} [Preorder P] {M : Type 0} [AddCommGroup M] (n : ℕ)
    (f : Simplex P n → M) (σ : Simplex P (n + 2)) :
    coboundary (n + 1) (coboundary n f) σ = 0 := by
  simp only [coboundary, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_product']
  let Q := Fin (n + 3) × Fin (n + 2)
  let S : Finset Q := {x : Q | (x.1 : ℕ) ≤ (x.2 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ x : Q, x ∈ S → Q := fun x hx =>
    (x.2.succ, Fin.castLT x.1 (lt_of_le_of_lt (Finset.mem_filter.mp hx).right (Fin.is_lt x.2)))
  apply Finset.sum_bij φ
  · intro x hx
    simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hx ⊢
    lia
  · rintro ⟨j, i⟩ hx ⟨j', i'⟩ hx' h
    rw [Prod.mk_inj]
    refine ⟨?_, ?_⟩
    · have := congr_arg Prod.snd h
      simp only [φ] at this
      exact Fin.ext (by simpa using congr_arg Fin.val this)
    · have := congr_arg Prod.fst h
      simp only [φ] at this
      exact Fin.succ_injective _ this
  · rintro ⟨j', i'⟩ hx'
    simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hx'
    refine ⟨(Fin.castSucc i', j'.pred ?_), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hx'
    · simp only [S, Finset.mem_filter_univ, Fin.coe_castSucc, Fin.coe_pred]
      lia
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨j, i⟩ hx
    have hji : (j : ℕ) ≤ (i : ℕ) := by simpa [S] using hx
    have e : face i (face j σ) =
        face (Fin.castLT j (lt_of_le_of_lt hji i.is_lt)) (face i.succ σ) := by
      rw [← face_face]
      · rfl
      · exact Fin.le_def.mpr (by simpa using hji)
    simp only [φ]
    rw [e, ← neg_smul]
    congr 1
    simp only [Fin.val_succ, Fin.val_castLT, pow_succ]
    ring

def cone {P : Type 0} [Preorder P] (t : P) (ht : ∀ p : P, p ≤ t) {m : ℕ} (σ : Simplex P m) :
    Simplex P (m + 1) :=
  ⟨fun k => if h : k.val < m + 1 then σ.1 ⟨k.val, h⟩ else t, fun a b hab => by
    simp only
    split_ifs with h1 h2 h2
    · exact σ.2 (Fin.mk_le_mk.mpr (Fin.le_def.mp hab))
    · exact ht _
    · exfalso
      have := Fin.le_def.mp hab
      lia
    · exact le_refl t⟩

theorem cone_face_last {P : Type 0} [Preorder P] (t : P) (ht : ∀ p : P, p ≤ t) {m : ℕ}
    (σ : Simplex P m) : face (Fin.last (m + 1)) (cone t ht σ) = σ := by
  apply Subtype.ext
  funext k
  simp [face, cone, Fin.succAbove_last]

theorem cone_face_castSucc {P : Type 0} [Preorder P] (t : P) (ht : ∀ p : P, p ≤ t) {m : ℕ}
    (σ : Simplex P (m + 1)) (i : Fin (m + 2)) :
    face i.castSucc (cone t ht σ) = cone t ht (face i σ) := by
  apply Subtype.ext
  funext k
  rcases i with ⟨i, hi⟩
  rcases k with ⟨k, hk⟩
  simp only [face, cone, Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.castSucc_mk,
    Fin.succ_mk]
  split_ifs <;> (try split) <;> (try simp only [Fin.val_mk] at *) <;> first
    | rfl
    | (exfalso; lia)
    | (congr 1; apply Fin.ext; simp only [Fin.val_mk]; lia)

theorem cone_cob {P : Type 0} [Preorder P] {M : Type 0} [AddCommGroup M] (t : P)
    (ht : ∀ p : P, p ≤ t) (n : ℕ) (f : Simplex P (n + 1) → M)
    (hf : ∀ σ : Simplex P (n + 2), coboundary (n + 1) f σ = 0) (σ : Simplex P (n + 1)) :
    coboundary n (fun τ => (-1 : ℤ) ^ (n + 1) • f (cone t ht τ)) σ = f σ := by
  have h := hf (cone t ht σ)
  unfold coboundary at h ⊢
  rw [Fin.sum_univ_castSucc] at h
  have e1 : ∀ i : Fin (n + 1 + 1), face i.castSucc (cone t ht σ) = cone t ht (face i σ) :=
    fun i => cone_face_castSucc t ht σ i
  have e2 : face (Fin.last (n + 1 + 1)) (cone t ht σ) = σ := cone_face_last t ht σ
  rw [e2] at h
  simp only [e1, Fin.coe_castSucc, Fin.val_last] at h
  simp only [smul_smul]
  simp_rw [mul_comm _ ((-1 : ℤ) ^ (n + 1)), ← smul_smul, ← Finset.smul_sum]
  rw [eq_neg_of_add_eq_zero_left h, smul_neg, smul_smul, ← pow_add, ← neg_smul]
  have : -((-1 : ℤ) ^ (n + 1 + (n + 2))) = 1 := by
    rw [show n + 1 + (n + 2) = 2 * n + 3 by ring, pow_add, pow_mul]
    simp
  rw [this, one_smul]

theorem cone_act {G : Type 0} [Group G] {ℱ : Set (Subgroup G)}
    (T : { S : Set G // S ∈ CosetPoset G ℱ }) (hT : T.1 = Set.univ) (ht : ∀ p, p ≤ T) (a : G)
    {m : ℕ} (τ : Simplex { S : Set G // S ∈ CosetPoset G ℱ } m) :
    cone T ht (actSimplex a τ) = actSimplex a (cone T ht τ) := by
  apply Subtype.ext
  funext k
  apply Subtype.ext
  show ((cone T ht (actSimplex a τ)).1 k).1 = leftTranslate a ((cone T ht τ).1 k).1
  simp only [cone]
  split_ifs
  · rfl
  · rw [hT]
    ext x
    simp only [leftTranslate, Set.mem_univ, Set.mem_image, true_and, true_iff]
    exact ⟨a⁻¹ * x, by simp⟩

end OMA.P_mo_466907

open OMA.P_mo_466907

theorem OMA.solution : type_of% @OMA.S_mo_466907.main := by
  refine ⟨fun P _ M _ n => ⟨fun i j σ hij => face_face i j σ hij, fun f σ => dd n f σ⟩,
    ?_, ?_, ?_⟩
  · intro G _ ℱ M _ n f hf a σ
    unfold coboundary
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have : face i (actSimplex a σ) = actSimplex a (face i σ) := rfl
    rw [this, hf]
  · intro P _ M _ t ht
    refine ⟨fun n f hf => ⟨_, cone_cob t ht n f hf⟩, fun f hf σ => ?_⟩
    have h := hf (cone t ht σ)
    have e1 : face (1 : Fin 2) (cone t ht σ) = σ := cone_face_last t ht σ
    have e0 : face (0 : Fin 2) (cone t ht σ) = ⟨fun _ => t, fun _ _ _ => le_refl t⟩ := by
      apply Subtype.ext
      funext k
      simp [face, cone]
    simp [coboundary, Fin.sum_univ_succ, e0, e1] at h
    first
      | exact h.symm
      | exact h
      | exact (sub_eq_zero.mp h).symm
      | exact (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h)).symm
  · intro G _ ℱ M _ ⟨H, hH, hHu⟩ n f hfi hf
    let T : { S : Set G // S ∈ CosetPoset G ℱ } :=
      ⟨Set.univ, 1, H, hH, by rw [hHu]; ext x; simp⟩
    have hTt : ∀ p, p ≤ T := fun p x _ => Set.mem_univ x
    refine ⟨fun τ => (-1 : ℤ) ^ (n + 1) • f (cone T hTt τ), ?_, cone_cob T hTt n f hf⟩
    intro a τ
    simp only
    rw [cone_act T rfl hTt a τ, hfi]
