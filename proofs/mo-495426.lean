import OMAStatements.S_mo_495426
import Mathlib

namespace OMA.P_mo_495426

open OMA.S_mo_495426

variable {n : ℕ}

/-- The linearised squared distance map. -/
def lin (S : Finset (Fin n × Fin n)) (p v : Fin n → ℝ × ℝ) (s : S) : ℝ :=
  2 * (((p s.1.1).1 - (p s.1.2).1) * ((v s.1.1).1 - (v s.1.2).1) +
    ((p s.1.1).2 - (p s.1.2).2) * ((v s.1.1).2 - (v s.1.2).2))

lemma diff (S : Finset (Fin n × Fin n)) (p : Fin n → ℝ × ℝ) :
    DifferentiableAt ℝ (sqDist S) p := by
  rw [differentiableAt_pi]
  intro s
  unfold sqDist
  fun_prop

lemma key (S : Finset (Fin n × Fin n)) (p v : Fin n → ℝ × ℝ) (s : S) :
    fderiv ℝ (sqDist S) p v s = lin S p v s := by
  have hl : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h1 : HasDerivAt (fun t : ℝ => sqDist S (p + t • v)) (fderiv ℝ (sqDist S) p v) 0 :=
    (diff S p).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have h2 := hasDerivAt_pi.1 h1 s
  set A1 := (p s.1.1).1 - (p s.1.2).1
  set A2 := (p s.1.1).2 - (p s.1.2).2
  set B1 := (v s.1.1).1 - (v s.1.2).1
  set B2 := (v s.1.1).2 - (v s.1.2).2
  have e : (fun t : ℝ => sqDist S (p + t • v) s) =
      fun t => (A1 + t * B1) ^ 2 + (A2 + t * B2) ^ 2 := by
    funext t
    simp only [sqDist, Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, A1, A2, B1, B2]
    ring
  have hB1 : HasDerivAt (fun t : ℝ => A1 + t * B1) B1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const B1).const_add A1
  have hB2 : HasDerivAt (fun t : ℝ => A2 + t * B2) B2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const B2).const_add A2
  have h3 := (hB1.pow 2).add (hB2.pow 2)
  rw [e] at h2
  rw [h2.unique h3]
  simp only [lin]
  push_cast
  ring

lemma upper (S : Finset (Fin n × Fin n)) (p : Fin n → ℝ × ℝ) (hS : 2 * n - 3 < S.card) :
    ¬ Function.Surjective (fderiv ℝ (sqDist S) p) := by
  intro hsurj
  by_cases hp : ∃ i j, p i ≠ p j
  · obtain ⟨i, j, hij⟩ := hp
    set L := fderiv ℝ (sqDist S) p with hL
    let f : Fin 3 → (Fin n → ℝ × ℝ) :=
      ![fun _ => (1, 0), fun _ => (0, 1), fun k => (-(p k).2, (p k).1)]
    have hli : LinearIndependent ℝ f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hi := congrFun hg i
      have hj := congrFun hg j
      simp only [Fin.sum_univ_three, f, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Finset.sum_apply,
        Pi.smul_apply, Pi.zero_apply, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
        Prod.mk_eq_zero] at hi hj
      obtain ⟨hi1, hi2⟩ := hi
      obtain ⟨hj1, hj2⟩ := hj
      have hg2 : g 2 = 0 := by
        by_contra h2
        apply hij
        refine Prod.ext ?_ ?_
        · have h : g 2 * ((p i).1 - (p j).1) = 0 := by linarith
          rcases mul_eq_zero.mp h with h | h
          · exact absurd h h2
          · linarith
        · have h : g 2 * ((p i).2 - (p j).2) = 0 := by linarith
          rcases mul_eq_zero.mp h with h | h
          · exact absurd h h2
          · linarith
      intro k
      fin_cases k
      · show g 0 = 0
        rw [hg2] at hi1
        linarith
      · show g 1 = 0
        rw [hg2] at hi2
        linarith
      · exact hg2
    have hker : Submodule.span ℝ (Set.range f) ≤
        LinearMap.ker (L : (Fin n → ℝ × ℝ) →ₗ[ℝ] (S → ℝ)) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      funext s
      rw [hL, key]
      fin_cases k <;> simp [f, lin]
      ring
    have h3 : 3 ≤ Module.finrank ℝ (LinearMap.ker (L : (Fin n → ℝ × ℝ) →ₗ[ℝ] (S → ℝ))) := by
      have := Submodule.finrank_mono hker
      rw [finrank_span_eq_card hli] at this
      simpa using this
    have hrn := LinearMap.finrank_range_add_finrank_ker (L : (Fin n → ℝ × ℝ) →ₗ[ℝ] (S → ℝ))
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn
    have hW : Module.finrank ℝ (S → ℝ) = S.card := by simp
    have hV : Module.finrank ℝ (Fin n → ℝ × ℝ) = n * 2 := by
      rw [Module.finrank_pi_fintype]
      simp [Module.finrank_prod]
    omega
  · simp only [not_exists, not_not] at hp
    obtain ⟨s0, hs0⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv⟩ := hsurj (fun _ => 1)
    have := congrFun hv ⟨s0, hs0⟩
    rw [key] at this
    simp [lin, hp s0.1 s0.2] at this

lemma lower (n : ℕ) (hn : 2 ≤ n) : ∃ (S : Finset (Fin n × Fin n)) (p : Fin n → ℝ × ℝ),
    (∀ s ∈ S, s.1 < s.2) ∧ S.card = 2 * n - 3 ∧
      Function.Surjective (fderiv ℝ (sqDist S) p) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  classical
  let S : Finset (Fin (m + 2) × Fin (m + 2)) :=
    (Finset.Ioi (0 : Fin (m + 2))).image (fun k => ((0 : Fin (m + 2)), k)) ∪
      (Finset.Ioi (1 : Fin (m + 2))).image (fun k => ((1 : Fin (m + 2)), k))
  let p : Fin (m + 2) → ℝ × ℝ := fun k => ((k.val : ℝ), (k.val : ℝ) ^ 2)
  refine ⟨S, p, ?_, ?_, ?_⟩
  · intro s hs
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_Ioi] at hs
    rcases hs with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> exact hk
  · have hd : Disjoint ((Finset.Ioi (0 : Fin (m + 2))).image (fun k => ((0 : Fin (m + 2)), k)))
        ((Finset.Ioi (1 : Fin (m + 2))).image (fun k => ((1 : Fin (m + 2)), k))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image] at hx1 hx2
      obtain ⟨k, -, rfl⟩ := hx1
      obtain ⟨k', -, h⟩ := hx2
      have := congrArg (fun x => x.1.val) h
      simp at this
    rw [Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).2),
      Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).2),
      Fin.card_Ioi, Fin.card_Ioi]
    simp only [Fin.val_zero, Fin.val_one]
    omega
  · intro w
    let W : Fin (m + 2) × Fin (m + 2) → ℝ := fun x => if h : x ∈ S then w ⟨x, h⟩ else 0
    let c : ℝ := W (0, 1) / 2
    let v : Fin (m + 2) → ℝ × ℝ := fun k =>
      if k.val = 0 then (0, 0) else if k.val = 1 then (c, 0) else
        ((W (0, k) / 2) / (k.val : ℝ) - (k.val : ℝ) *
            ((W (1, k) / 2 - (1 - (k.val : ℝ)) * c) / ((k.val : ℝ) - 1) -
              (W (0, k) / 2) / (k.val : ℝ)),
          (W (1, k) / 2 - (1 - (k.val : ℝ)) * c) / ((k.val : ℝ) - 1) -
              (W (0, k) / 2) / (k.val : ℝ))
    refine ⟨v, funext fun s => ?_⟩
    rw [key]
    obtain ⟨⟨i, j⟩, hs⟩ := s
    have hW : W (i, j) = w ⟨(i, j), hs⟩ := dif_pos hs
    rw [← hW]
    have hs' := hs
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_Ioi, Prod.mk.injEq] at hs'
    rcases hs' with ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩
    · have hk0 : k.val ≠ 0 := by
        have := Fin.lt_def.mp hk
        simp only [Fin.val_zero] at this
        omega
      by_cases hk1 : k.val = 1
      · have hk' : k = 1 := Fin.ext (by simp [hk1])
        subst hk'
        simp [lin, v, p, c]
        ring
      · have hx0 : (k.val : ℝ) ≠ 0 := by exact_mod_cast hk0
        have hx1 : (k.val : ℝ) - 1 ≠ 0 := by
          intro h
          apply hk1
          exact_mod_cast (sub_eq_zero.mp h)
        simp only [lin, v, p, hk0, hk1, Fin.val_zero, if_true, if_false, Nat.cast_zero]
        field_simp
        ring
    · have hk2 : 2 ≤ k.val := by
        have := Fin.lt_def.mp hk
        simp only [Fin.val_one] at this
        omega
      have hk0 : k.val ≠ 0 := by omega
      have hk1 : k.val ≠ 1 := by omega
      have hx0 : (k.val : ℝ) ≠ 0 := by exact_mod_cast hk0
      have hx1 : (k.val : ℝ) - 1 ≠ 0 := by
        intro h
        apply hk1
        exact_mod_cast (sub_eq_zero.mp h)
      simp only [lin, v, p, hk0, hk1, Fin.val_one, if_true, if_false, Nat.cast_one,
        one_ne_zero, one_pow]
      field_simp
      ring

end OMA.P_mo_495426

open OMA.S_mo_495426 OMA.P_mo_495426 in
theorem OMA.solution : type_of% @OMA.S_mo_495426.main := by
  intro n hn
  exact ⟨lower n hn, fun S p _ hS => upper S p hS⟩
