import OMAStatements.S_mo_371724
import Mathlib

open OMA.S_mo_371724

namespace OMA.P_mo_371724

universe u

variable {K B : Type u} [Field K] [Ring B] [Algebra K B]

theorem extTriv {a b : TrivExt K B} (h : a.fst = b.fst) (k : a.snd = b.snd) : a = b := by
  cases a
  cases b
  cases h
  cases k
  rfl

@[simp] theorem snd_eval (a b : TrivExt K B) (x : B) :
    (trivExtMul a b).snd x = b.snd (x * a.fst) + a.snd (b.fst * x) := rfl

@[simp] theorem fst_mul (a b : TrivExt K B) :
    (trivExtMul a b).fst = a.fst * b.fst := rfl

theorem trace_mul (a b : TrivExt K B) :
    trivExtTrace (trivExtMul a b) = b.snd a.fst + a.snd b.fst := by
  unfold trivExtTrace
  simp

def functional (a : K) : Module.Dual K K := a • (LinearMap.id : K →ₗ[K] K)

@[simp] theorem functional_apply (a t : K) : functional a t = a * t := rfl

theorem dual_example (K : Type u) [Field K] :
    ∃ f g, IsDualNumTrivExtIso K f g := by
  refine ⟨fun a => ⟨a.a0, functional a.a1⟩, fun b => ⟨b.fst, b.snd 1⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩
    simp
  · intro b
    refine extTriv (by rfl) ?_
    apply LinearMap.ext
    intro t
    change functional (b.snd 1) t = b.snd t
    rw [functional_apply, mul_comm]
    simpa using (b.snd.map_smul t (1 : K)).symm
  · intro a b
    refine extTriv (by rfl) ?_
    apply LinearMap.ext
    intro t
    simp [dualNumMul]
    ring
  · intro c a
    refine extTriv (by rfl) ?_
    apply LinearMap.ext
    intro t
    simp [mul_assoc]
  · intro a b
    refine extTriv (by rfl) ?_
    apply LinearMap.ext
    intro t
    simp [add_mul]

theorem no_equiv (f : TruncPoly3 K → TrivExt K B) (g : TrivExt K B → TruncPoly3 K)
    (h : IsTruncPoly3LinearEquiv f g) : False := by
  rcases h with ⟨hl, hr, ha, hs⟩
  let e : (K × K × K) ≃ₗ[K] (B × Module.Dual K B) :=
    { toFun := fun x => ((f ⟨x.1, x.2.1, x.2.2⟩).fst, (f ⟨x.1, x.2.1, x.2.2⟩).snd)
      invFun := fun y => ((g ⟨y.1, y.2⟩).a0, (g ⟨y.1, y.2⟩).a1, (g ⟨y.1, y.2⟩).a2)
      left_inv := by
        rintro ⟨a, b, c⟩
        change ((g (f ⟨a, b, c⟩)).a0, (g (f ⟨a, b, c⟩)).a1,
          (g (f ⟨a, b, c⟩)).a2) = (a, b, c)
        rw [hl]
      right_inv := by
        rintro ⟨b, q⟩
        change ((f (g ⟨b, q⟩)).fst, (f (g ⟨b, q⟩)).snd) = (b, q)
        rw [hr]
      map_add' := by
        rintro ⟨a, b, c⟩ ⟨x, y, z⟩
        exact congrArg (fun t : TrivExt K B => (t.fst, t.snd)) (ha ⟨a, b, c⟩ ⟨x, y, z⟩)
      map_smul' := by
        rintro k ⟨a, b, c⟩
        exact congrArg (fun t : TrivExt K B => (t.fst, t.snd)) (hs k ⟨a, b, c⟩) }
  let p := (LinearMap.fst K B (Module.Dual K B)).comp e.toLinearMap
  letI : Module.Finite K B := Module.Finite.of_surjective p (by
    intro b
    exact ⟨e.symm (b, 0), congrArg Prod.fst (e.apply_symm_apply (b, 0))⟩)
  have hd := e.finrank_eq
  simp only [Module.finrank_prod, Module.finrank_self, Subspace.dual_finrank_eq] at hd
  omega

end OMA.P_mo_371724

open OMA.P_mo_371724

theorem OMA.solution : type_of% @OMA.S_mo_371724.main := by
  refine ⟨?_, ?_, dual_example, ?_, ?_⟩
  · intro K _ B _ _
    refine ⟨?_, ?_, ?_⟩
    · intro a b c
      apply extTriv
      · simp [mul_assoc]
      · apply LinearMap.ext
        intro x
        simp [mul_assoc, add_assoc]
    · intro a
      constructor <;> apply extTriv
      all_goals first | simp | (apply LinearMap.ext; intro x; simp)
    · intro q r
      apply extTriv
      · simp
      · apply LinearMap.ext
        intro x
        simp
  · intro K _ B _ _
    refine ⟨fun a b => by simp only [trace_mul, add_comm], ?_⟩
    intro a h
    apply extTriv
    · apply (Module.forall_dual_apply_eq_zero_iff K a.fst).mp
      intro q
      simpa [trace_mul] using h ⟨0, q⟩
    · apply LinearMap.ext
      intro x
      simpa [trace_mul] using h ⟨x, 0⟩
  · intro K _
    refine ⟨?_, ?_, fun B _ _ f g h => no_equiv f g h⟩
    · intro a b
      dsimp [truncPoly3Mul]
      ring
    · rintro ⟨a, b, c⟩ h
      have ha : a = 0 := by simpa [truncPoly3Mul] using h ⟨0, 0, 1⟩
      have hb : b = 0 := by simpa [truncPoly3Mul] using h ⟨0, 1, 0⟩
      have hc : c = 0 := by simpa [truncPoly3Mul] using h ⟨1, 0, 0⟩
      simp [ha, hb, hc]
  · intro r C v
    let s := ∑ i : Fin r, ∑ j : Fin r, v i * C i j * v j
    have hswap : (∑ i : Fin r, ∑ j : Fin r, v i * C j i * v j) = s := by
      unfold s
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hsum : (∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j) = s + s := by
      simp only [mul_add, add_mul, Finset.sum_add_distrib, hswap] <;> rfl
    exact ⟨⟨s, hsum⟩, by rw [hsum]; omega⟩
