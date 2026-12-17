import OMAStatements.S_mo_360691

open OMA.S_mo_360691

namespace OMA.P_mo_360691

open Classical in
noncomputable def cl {X : Type*} [TopologicalSpace X] (S : Set X) : GrothendieckScissorGroup X :=
  if h : IsLocallyClosed S then scissorClass ⟨S, h⟩ else 0

lemma cls_eq {X : Type*} [TopologicalSpace X] (S : Set X) (h : IsLocallyClosed S) :
    scissorClass (⟨S, h⟩ : LocallyClosed X) = cl S := by
  unfold cl
  rw [dif_pos h]

lemma rel {X : Type*} [TopologicalSpace X] (A : LocallyClosed X) (C : Set X) (hC : IsClosed C) :
    scissorClass A = scissorClass ⟨A.1 \ C, A.2.inter hC.isOpen_compl.isLocallyClosed⟩
      + scissorClass ⟨A.1 ∩ C, A.2.inter hC.isLocallyClosed⟩ := by
  have h0 : (QuotientAddGroup.mk (FreeAbelianGroup.of A
          - FreeAbelianGroup.of ⟨A.1 \ C, A.2.inter hC.isOpen_compl.isLocallyClosed⟩
          - FreeAbelianGroup.of ⟨A.1 ∩ C, A.2.inter hC.isLocallyClosed⟩) :
        GrothendieckScissorGroup X) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨A, C, hC, rfl⟩)
  simp only [QuotientAddGroup.mk_sub] at h0
  rw [sub_sub, sub_eq_zero] at h0
  exact h0

lemma relc {X : Type*} [TopologicalSpace X] (A C : Set X) (hA : IsLocallyClosed A)
    (hC : IsClosed C) : cl A = cl (A \ C) + cl (A ∩ C) := by
  rw [← cls_eq A hA, ← cls_eq (A \ C) (hA.inter hC.isOpen_compl.isLocallyClosed),
    ← cls_eq (A ∩ C) (hA.inter hC.isLocallyClosed)]
  exact rel ⟨A, hA⟩ C hC

lemma cl_empty {X : Type*} [TopologicalSpace X] : cl (∅ : Set X) = 0 := by
  have h := relc (∅ : Set X) ∅ isClosed_empty.isLocallyClosed isClosed_empty
  simp only [Set.empty_diff, Set.empty_inter] at h
  have h' : cl (∅ : Set X) + cl ∅ = cl ∅ + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h'

lemma univ_prop {X : Type*} [TopologicalSpace X] {M : Type*} [AddCommGroup M]
    (μ : LocallyClosed X → M) :
    IsScissorAdditive μ ↔
      ∃! φ : GrothendieckScissorGroup X →+ M, ∀ A : LocallyClosed X, φ (scissorClass A) = μ A := by
  constructor
  · intro h
    have hle : scissorRel X ≤ (FreeAbelianGroup.lift μ).ker := by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro g ⟨A, C, hC, rfl⟩
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of]
      rw [sub_sub, sub_eq_zero]
      exact h A C hC
    refine ⟨QuotientAddGroup.lift (scissorRel X) (FreeAbelianGroup.lift μ) hle, ?_, ?_⟩
    · intro A
      simp only [scissorClass, QuotientAddGroup.lift_mk, FreeAbelianGroup.lift_apply_of]
    · intro ψ hψ
      refine AddMonoidHom.ext (fun x => ?_)
      induction x using QuotientAddGroup.induction_on with
      | H z =>
        induction z using FreeAbelianGroup.induction_on with
        | zero => simp
        | of a =>
          rw [QuotientAddGroup.lift_mk, FreeAbelianGroup.lift_apply_of]
          exact hψ a
        | neg a ih =>
          rw [QuotientAddGroup.mk_neg, map_neg, map_neg, ih]
        | add a b iha ihb =>
          rw [QuotientAddGroup.mk_add, map_add, map_add, iha, ihb]
  · rintro ⟨φ, hφ, -⟩ A C hC
    rw [← hφ, ← hφ, ← hφ, rel A C hC, map_add]

lemma strat {X : Type*} [TopologicalSpace X] : ∀ (n : ℕ) (Z : Fin (n + 1) → Set X),
    (∀ i, IsClosed (Z i)) → Z ⟨0, Nat.zero_lt_succ n⟩ = ∅ →
    (∀ i : Fin n, Z i.castSucc ⊆ Z i.succ) →
    cl (Z (Fin.last n)) = ∑ i : Fin n, cl (Z i.succ \ Z i.castSucc) := by
  intro n
  induction n with
  | zero =>
    intro Z _ h0 _
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact (congrArg cl h0).trans cl_empty
  | succ n ih =>
    intro Z hZ h0 hm
    have hsplit := Fin.sum_univ_castSucc (fun i : Fin (n + 1) => cl (Z i.succ \ Z i.castSucc))
    have ih' := ih (fun i => Z i.castSucc) (fun i => hZ _) h0 (fun i => hm i.castSucc)
    have hr := relc (Z (Fin.last (n + 1))) (Z (Fin.last n).castSucc) (hZ _).isLocallyClosed (hZ _)
    have hsub : Z (Fin.last n).castSucc ⊆ Z (Fin.last (n + 1)) := hm (Fin.last n)
    rw [Set.inter_eq_right.mpr hsub, ih'] at hr
    rw [hr, hsplit]
    exact add_comm _ _

def Dseq (n : ℕ) (r : ∀ k : ℕ, k + 1 < n → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => if h : k + 1 < n then r k h else 0

lemma tele (D : ℕ → ℤ) : ∀ m : ℕ,
    ∑ i ∈ Finset.range m, (-1 : ℤ) ^ i * (D i + D (i + 1)) = D 0 - (-1) ^ m * D m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

end OMA.P_mo_360691

open OMA.P_mo_360691 in
theorem OMA.solution : type_of% @OMA.S_mo_360691.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X _ M _ μ
    exact univ_prop μ
  · intro X _
    refine ⟨?_, ?_, ?_⟩
    · rw [cls_eq]; exact cl_empty
    · intro C₁ C₂ hC₁ hC₂
      simp only [cls_eq]
      have h1 := relc (C₁ ∪ C₂) C₁ (hC₁.union hC₂).isLocallyClosed hC₁
      have h2 := relc C₂ C₁ hC₂.isLocallyClosed hC₁
      rw [Set.union_diff_left, Set.union_inter_cancel_left] at h1
      rw [h1, h2, Set.inter_comm C₂ C₁]
      abel
    · intro n Z hZ h0 hm
      convert strat n Z hZ h0 hm using 1
      · exact cls_eq _ _
      · exact Finset.sum_congr rfl fun i _ => cls_eq _ _
  · intro X _ _
    apply (univ_prop (fun A : LocallyClosed X => (Nat.card A.1 : ℤ))).mp
    intro A C hC
    simp only [Nat.card_coe_set_eq]
    have := Set.ncard_inter_add_ncard_sdiff_eq_ncard A.1 C (Set.toFinite _)
    omega
  · intro X Y _ _ _ _ A B
    refine ⟨(A.2.preimage continuous_fst).inter (B.2.preimage continuous_snd), ?_⟩
    rw [Nat.card_congr (Equiv.Set.prod _ _), Nat.card_prod]
    push_cast
    rfl
  · intro K _ n U X Z _ _ _ _ _ _ _ _ _ α β δ h0 hn hαβ hβδ hδα
    let r : ∀ k : ℕ, k + 1 < n → ℤ := fun k h =>
      (Module.finrank K (LinearMap.range (δ ⟨k, by omega⟩ h)) : ℤ)
    let D := Dseq n r
    have hU : ∀ i : Fin n, (Module.finrank K (U i) : ℤ) =
        D i + (Module.finrank K (LinearMap.range (α i)) : ℤ) := by
      rintro ⟨i, hi⟩
      have hrn := (α ⟨i, hi⟩).finrank_range_add_finrank_ker
      cases i with
      | zero =>
        rw [LinearMap.ker_eq_bot.mpr (h0 hi), finrank_bot] at hrn
        simp only [D, Dseq]
        omega
      | succ k =>
        have hk : k + 1 < n := hi
        have e : LinearMap.ker (α ⟨k + 1, hi⟩) = LinearMap.range (δ ⟨k, by omega⟩ hk) :=
          LinearMap.exact_iff.mp (hδα ⟨k, by omega⟩ hk)
        rw [e] at hrn
        simp only [D, Dseq, dif_pos hk, r]
        omega
    have hX : ∀ i : Fin n, (Module.finrank K (X i) : ℤ) =
        (Module.finrank K (LinearMap.range (α i)) : ℤ) +
          (Module.finrank K (LinearMap.range (β i)) : ℤ) := by
      intro i
      have hrn := (β i).finrank_range_add_finrank_ker
      rw [LinearMap.exact_iff.mp (hαβ i)] at hrn
      omega
    have hZ : ∀ i : Fin n, (Module.finrank K (Z i) : ℤ) =
        (Module.finrank K (LinearMap.range (β i)) : ℤ) + D (i + 1) := by
      rintro ⟨i, hi⟩
      by_cases hk : i + 1 < n
      · have hrn := (δ ⟨i, hi⟩ hk).finrank_range_add_finrank_ker
        rw [LinearMap.exact_iff.mp (hβδ ⟨i, hi⟩ hk)] at hrn
        simp only [D, Dseq, dif_pos hk, r]
        show _ = _ + (Module.finrank K (LinearMap.range (δ ⟨i, hi⟩ hk)) : ℤ)
        omega
      · have : i = n - 1 := by omega
        subst this
        have hs := hn (by omega)
        rw [LinearMap.range_eq_top.mpr hs, finrank_top]
        simp only [D, Dseq, dif_neg hk]
        omega
    have hDn : D n = 0 := by
      cases n with
      | zero => rfl
      | succ m => simp only [D, Dseq, dif_neg (lt_irrefl (m + 1))]
    have key : ∀ i : Fin n, (-1 : ℤ) ^ (i : ℕ) * (Module.finrank K (X i) : ℤ) =
        ((-1 : ℤ) ^ (i : ℕ) * (Module.finrank K (U i) : ℤ) +
          (-1 : ℤ) ^ (i : ℕ) * (Module.finrank K (Z i) : ℤ)) -
          (-1 : ℤ) ^ (i : ℕ) * (D i + D (i + 1)) := by
      intro i
      rw [hU i, hX i, hZ i]
      ring
    unfold eulerChar
    rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i * (D i + D (i + 1))) n, tele, hDn]
    simp [D, Dseq]
