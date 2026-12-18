import OMAStatements.S_mo_79821
import Mathlib.Tactic

open OMA.S_mo_79821

namespace OMA.P_mo_79821

variable {R : CommRingData} {M : StarAlg R} {A : SubStarAlg M} {φ : LinearFunc M}

lemma cancel (u v : R.Carrier) : R.add u (R.neg v) = R.zero ↔ u = v := by
  constructor
  · intro h
    have k := congrArg (fun w => R.add w v) h
    rwa [R.add_assoc, R.add_comm (R.neg v) v, R.add_neg, R.add_zero, R.zero_add] at k
  · rintro rfl
    exact R.add_neg _

lemma map_neg (φ : LinearFunc M) (x : M.Carrier) : φ.toFun (M.neg x) = R.neg (φ.toFun x) := by
  have hz : φ.toFun M.zero = R.zero := by
    have h := φ.map_add M.zero M.zero
    rw [M.zero_add] at h
    have k := congrArg (fun w => R.add w (R.neg (φ.toFun M.zero))) h
    rwa [R.add_neg, R.add_assoc, R.add_neg, R.add_zero, eq_comm] at k
  have h := φ.map_add (M.neg x) x
  rw [M.add_comm (M.neg x), M.add_neg, hz] at h
  have k := congrArg (fun w => R.add w (R.neg (φ.toFun x))) h.symm
  rwa [R.add_assoc, R.add_neg, R.add_zero, R.zero_add] at k

lemma zero_val (φ : LinearFunc M) : φ.toFun M.zero = R.zero := by
  rw [← M.add_neg M.zero, φ.map_add, map_neg, R.add_neg]

lemma mul_neg (b x : M.Carrier) : M.mul b (M.neg x) = M.neg (M.mul b x) := by
  have hz := M.left_distrib b M.zero M.zero
  rw [M.zero_add] at hz
  have z := congrArg (fun w => M.add (M.neg (M.mul b M.zero)) w) hz
  rw [← M.add_assoc, M.add_comm (M.neg (M.mul b M.zero)), M.add_neg, M.zero_add] at z
  have h := M.left_distrib b (M.neg x) x
  rw [M.add_comm (M.neg x), M.add_neg, ← z] at h
  have k := congrArg (fun w => M.add w (M.neg (M.mul b x))) h.symm
  rwa [M.add_assoc, M.add_neg, M.add_zero, M.zero_add] at k

lemma diff (b u v : M.Carrier) :
    φ.toFun (M.mul b (M.add u (M.neg v))) = R.zero ↔
      φ.toFun (M.mul b u) = φ.toFun (M.mul b v) := by
  rw [M.left_distrib, mul_neg, φ.map_add, map_neg, cancel]

lemma eq_of_diff (u v : M.Carrier) (h : M.add u (M.neg v) = M.zero) : u = v := by
  have k := congrArg (fun w => M.add w v) h
  rwa [M.add_assoc, M.add_comm (M.neg v) v, M.add_neg, M.add_zero, M.zero_add] at k

lemma separate (h : IsFaithful φ) (u v : M.Carrier)
    (e : ∀ b, φ.toFun (M.mul b u) = φ.toFun (M.mul b v)) : u = v :=
  eq_of_diff u v (h _ fun y => (diff _ _ _).mpr (e _))

lemma separate_on (h : IsFaithfulOn A φ) {u v : M.Carrier} (hu : A.mem u) (hv : A.mem v)
    (e : ∀ b, A.mem b → φ.toFun (M.mul b u) = φ.toFun (M.mul b v)) : u = v :=
  eq_of_diff u v (h _ (A.add_mem hu (A.neg_mem hv)) fun y hy => (diff _ _ _).mpr (e _ (A.star_mem hy)))

lemma central (ha : IsAbelianSub A) (E : CondExp M A) (hp : PreservesState E φ)
    (a : M.Carrier) (h : A.mem a) : InCentralizer φ a := by
  intro x
  rw [← hp (M.mul a x), ← hp (M.mul x a), E.bimod_left _ _ h, E.bimod_right _ _ h,
    ha _ _ h (E.range_mem x)]

lemma test_exp (E : CondExp M A) (hp : PreservesState E φ) (x b : M.Carrier) (hb : A.mem b) :
    φ.toFun (M.mul b (E.toFun x)) = φ.toFun (M.mul b x) := by
  rw [← E.bimod_left _ _ hb, hp]

lemma faithful_on (h : IsFaithful φ) (E : CondExp M A) (hp : PreservesState E φ) :
    IsFaithfulOn A φ := by
  intro a ha hz
  apply h
  intro y
  rw [← hp (M.mul (M.star y) a), E.bimod_right _ _ ha, E.preserves_star]
  exact hz _ (E.range_mem y)

lemma unique (h : IsFaithful φ) (E F : CondExp M A) (he : PreservesState E φ)
    (hf : PreservesState F φ) (x : M.Carrier) : E.toFun x = F.toFun x :=
  separate_on (faithful_on h E he) (E.range_mem x) (F.range_mem x)
    fun b hb => (test_exp E he x b hb).trans (test_exp F hf x b hb).symm

lemma fixed (h : IsFaithful φ) (σ : ModularAut M φ) (a : M.Carrier) :
    InCentralizer φ a ↔ σ.toFun a = a := by
  refine ⟨fun hc => separate h _ _ fun b => (σ.kms a b).symm.trans (hc b), ?_⟩
  intro hf b
  simpa only [hf] using σ.kms a b

lemma projection (h : IsFaithful φ) (ho : IsFaithfulOn A φ) (hs : IsHermitian φ)
    (hc : ∀ a, A.mem a → InCentralizer φ a) (P : OrthProjData M A φ) :
    ∃ E : CondExp M A, PreservesState E φ ∧ (∀ x, E.toFun x = P.proj x) ∧
      (∀ E' : CondExp M A, PreservesState E' φ → ∀ x, E'.toFun x = E.toFun x) := by
  have test (x b) (hb : A.mem b) : φ.toFun (M.mul b (P.proj x)) = φ.toFun (M.mul b x) := by
    simpa only [M.star_star] using ((diff _ _ _).mp (P.orth x (M.star b) (A.star_mem hb))).symm
  let E : CondExp M A :=
    { toFun := P.proj
      range_mem := P.proj_mem
      map_add := fun x y => separate_on ho (P.proj_mem _) (A.add_mem (P.proj_mem _) (P.proj_mem _)) fun b hb => by
        simp only [test _ b hb, M.left_distrib, φ.map_add]
      map_smul := fun r x => separate_on ho (P.proj_mem _) (A.smul_mem _ (P.proj_mem _)) fun b hb => by
        rw [test _ b hb, M.smul_mul_right, M.smul_mul_right, φ.map_smul, φ.map_smul, test _ b hb]
      idemp := fun a ha => separate_on ho (P.proj_mem _) ha fun b hb => test _ b hb
      bimod_left := fun a x ha => separate_on ho (P.proj_mem _) (A.mul_mem ha (P.proj_mem _)) fun b hb => by
        rw [test _ b hb, ← M.mul_assoc, ← M.mul_assoc, test _ _ (A.mul_mem hb ha)]
      bimod_right := fun x a ha => separate_on ho (P.proj_mem _) (A.mul_mem (P.proj_mem _) ha) fun b hb => by
        rw [test _ b hb, ← M.mul_assoc, ← M.mul_assoc, ← hc a ha, ← hc a ha,
          ← M.mul_assoc, ← M.mul_assoc, test _ _ (A.mul_mem ha hb)]
      preserves_star := fun x => separate_on ho (P.proj_mem _) (A.star_mem (P.proj_mem _)) fun b hb => by
        rw [test _ b hb, ← hs (M.mul b (M.star x)), ← hs (M.mul b (M.star (P.proj x))),
          M.star_mul, M.star_mul, M.star_star, M.star_star,
          ← hc _ (A.star_mem hb), ← hc _ (A.star_mem hb), test _ _ (A.star_mem hb)] }
  have he : PreservesState E φ := fun x => by simpa only [M.one_mul] using test x M.one A.one_mem
  exact ⟨E, he, fun _ => rfl, fun F hf => unique h F E hf he⟩

def diag_exp : CondExp mat2Alg diagSub where
  toFun x := ⟨x.a, 0, 0, x.d⟩
  range_mem _ := ⟨rfl, rfl⟩
  map_add _ _ := by simp [mat2Alg, mat2Add]
  map_smul := fun (r : Rat) x => by simp [mat2Alg, mat2Smul]
  idemp x h := by rcases x with ⟨a,b,c,d⟩; rcases h with ⟨rfl,rfl⟩; rfl
  bimod_left a x h := by
    rcases a with ⟨a,b,c,d⟩; rcases h with ⟨rfl,rfl⟩
    simp [mat2Alg, mat2Mul]
  bimod_right x a h := by
    rcases a with ⟨a,b,c,d⟩; rcases h with ⟨rfl,rfl⟩
    simp [mat2Alg, mat2Mul]
  preserves_star _ := rfl

def sym_proj (x : Mat2) : Mat2 :=
  ⟨(x.a+x.d)/2, (x.b+x.c)/2, (x.b+x.c)/2, (x.a+x.d)/2⟩

def sym_exp : CondExp mat2Alg symOffSub where
  toFun := sym_proj
  range_mem _ := ⟨rfl, rfl⟩
  map_add x y := by simp only [sym_proj, mat2Alg, mat2Add, Mat2.mk.injEq]; (repeat' apply And.intro) <;> (first | trivial | ring1)
  map_smul := fun (r : Rat) x => by simp only [sym_proj, mat2Alg, mat2Smul, Mat2.mk.injEq]; (repeat' apply And.intro) <;> (first | trivial | ring1)
  idemp x h := by
    rcases x with ⟨a,b,c,d⟩
    change a = d ∧ b = c at h
    rcases h with ⟨rfl,rfl⟩
    change Mat2.mk ((a+a)/2) ((b+b)/2) ((b+b)/2) ((a+a)/2) = Mat2.mk a b b a
    simp only [Mat2.mk.injEq]; (repeat' apply And.intro) <;> (first | trivial | ring1)
  bimod_left a x h := by
    rcases a with ⟨a,b,c,d⟩
    change a = d ∧ b = c at h
    rcases h with ⟨rfl,rfl⟩
    simp only [sym_proj, mat2Alg, mat2Mul, Mat2.mk.injEq]; (repeat' apply And.intro) <;> (first | trivial | ring1)
  bimod_right x a h := by
    rcases a with ⟨a,b,c,d⟩
    change a = d ∧ b = c at h
    rcases h with ⟨rfl,rfl⟩
    simp only [sym_proj, mat2Alg, mat2Mul, Mat2.mk.injEq]; (repeat' apply And.intro) <;> (first | trivial | ring1)
  preserves_star x := by simp only [sym_proj, mat2Alg, mat2Star, Mat2.mk.injEq]; (repeat' apply And.intro) <;> (first | trivial | ring1)

lemma matrix_faithful (p q : Rat) (hp : p ≠ 0) (hq : q ≠ 0) (f : LinearFunc mat2Alg)
    (hf : ∀ x : Mat2, f.toFun x = p*x.a + q*x.d) : IsFaithful f := by
  intro x h
  have ha := h ⟨1,0,0,0⟩
  have hb := h ⟨0,1,0,0⟩
  have hc := h ⟨0,0,1,0⟩
  have hd := h ⟨0,0,0,1⟩
  simp [hf, mat2Alg, mat2Mul, mat2Star, ratRing, hp, hq] at ha hb hc hd
  cases x
  simpa [mat2Alg, mat2Zero, Mat2.mk.injEq] using And.intro ha (And.intro hb (And.intro hc hd))

end OMA.P_mo_79821

open OMA.P_mo_79821

theorem OMA.solution : type_of% @OMA.S_mo_79821.main := by
  refine ⟨?_, ?_, fun _ _ _ _ _ h ho hs hc P => projection h ho hs hc P, ?_⟩
  · intro R M A ha
    refine ⟨fun φ h => ⟨fun E F he hf => unique h E F he hf, central ha, ?_⟩, ?_⟩
    · intro σ
      refine ⟨fixed h σ, fun E he => ⟨fun a hm => (fixed h σ a).mp (central ha E he a hm), ?_⟩⟩
      intro x
      apply separate_on (faithful_on h E he) (E.range_mem _) (E.range_mem _)
      intro b hb
      rw [test_exp E he _ b hb, test_exp E he _ b hb, ← σ.kms, central ha E he b hb]
    · intro E ψ hE hψ
      let φ : LinearFunc M := ⟨fun x => ψ.toFun (E.toFun x),
        fun x y => by rw [E.map_add, ψ.map_add], fun r x => by rw [E.map_smul, ψ.map_smul]⟩
      have hp : PreservesState E φ := fun x => congrArg ψ.toFun (E.idemp _ (E.range_mem x))
      refine ⟨φ, fun x hx => hE x fun y => hψ _ (E.range_mem _) fun b hb => ?_, hp, central ha E hp⟩
      rw [← E.bimod_left _ _ (A.star_mem hb), ← M.mul_assoc, ← M.star_mul]
      exact hx _
  · intro R M τ h ht
    exact ⟨fun σ x => (fixed h σ x).mp (ht x), fun _ _ a _ => ht a⟩
  have tr : IsTracial trState := by
    intro x y
    simp only [trState, mat2Alg, mat2Mul]
    change (show Rat from _) = _
    ring1
  have hf : IsFaithful powersState := matrix_faithful _ _ (by norm_num) (by norm_num) _ fun _ => rfl
  have hdp : PreservesState diag_exp powersState := fun _ => rfl
  have hdt : PreservesState diag_exp trState := fun _ => rfl
  have hst : PreservesState sym_exp trState := by
    intro x
    simp only [trState, sym_exp, sym_proj]
    change (show Rat from _) = _
    ring1
  have hdiag : IsAbelianSub diagSub := by
    intro x y hx hy
    rcases x with ⟨a,b,c,d⟩; rcases y with ⟨e,f,g,h⟩
    rcases hx with ⟨rfl,rfl⟩; rcases hy with ⟨rfl,rfl⟩
    simp [mat2Alg, mat2Mul, mul_comm]
  have hsym : IsAbelianSub symOffSub := by
    intro x y hx hy
    rcases x with ⟨a,b,c,d⟩; rcases y with ⟨e,f,g,h⟩
    change a = d ∧ b = c at hx
    change e = h ∧ f = g at hy
    rcases hx with ⟨rfl,rfl⟩; rcases hy with ⟨rfl,rfl⟩
    simp only [mat2Alg, mat2Mul, Mat2.mk.injEq]; (repeat' apply And.intro) <;> (first | trivial | ring1)
  refine ⟨⟨hdiag, ?_⟩, ⟨hsym, ?_⟩, matrix_faithful (1/2) (1/2) (by norm_num) (by norm_num) _
    (fun x => by simp only [trState]; change (show Rat from _) = _; ring1), tr, ⟨diag_exp,hdt⟩, ⟨sym_exp,hst⟩, hf, ?_,
    central hdiag diag_exp hdp, ⟨diag_exp, ?_, hdp⟩, ?_, ?_⟩
  · intro x h
    have e := h ⟨1,0,0,0⟩ ⟨rfl,rfl⟩
    simp [mat2Alg, mat2Mul, Mat2.mk.injEq] at e
    exact ⟨e.1, e.2.symm⟩
  · intro x h
    have e := h ⟨0,1,1,0⟩ ⟨rfl,rfl⟩
    simp [mat2Alg, mat2Mul, Mat2.mk.injEq] at e
    exact ⟨e.2.1.symm, e.1.symm⟩
  · intro h
    have k := h ⟨0,1,0,0⟩ ⟨0,0,1,0⟩
    change (1/3 : Rat) * (0*0 + 1*1) + (2/3 : Rat) * (0*0 + 0*0) =
      (1/3 : Rat) * (0*0 + 0*0) + (2/3 : Rat) * (1*1 + 0*0) at k
    norm_num at k
  · intro x h
    apply hf
    intro y
    rw [← hdp, h y]
    exact zero_val _
  · refine ⟨⟨0,1,1,0⟩, ⟨rfl,rfl⟩, fun h => ?_⟩
    have k := h.2
    change (1 / 2 : Rat) * 1 = 2 * 1 at k
    norm_num at k
  · rintro ⟨E,he⟩
    have e := (fixed hf powersModAut ⟨0,1,1,0⟩).mp
      (central hsym E he ⟨0,1,1,0⟩ ⟨rfl,rfl⟩)
    have k := congrArg Mat2.b e
    change (1 / 2 : Rat) * 1 = 1 at k
    norm_num at k
