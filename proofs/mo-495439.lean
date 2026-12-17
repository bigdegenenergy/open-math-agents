import OMAStatements.S_mo_495439

open OMA.S_mo_495439

namespace OMA.P_mo_495439

private def e (i : Fin 3) : Coord 3 := Pi.single i 1

private def axis : Endomorphism 3 :=
  LinearMap.pi fun i => if i = 2 then 0 else LinearMap.proj i

private def rho : Coord 1 →ₗ[ℝ] Endomorphism 3 :=
  (LinearMap.proj 0).smulRight axis

private lemma rho_apply (a : Coord 1) (v : Coord 3) (i : Fin 3) :
    rho a v i = a 0 * (if i = 2 then 0 else v i) := by
  change a 0 * axis v i = _
  congr 1
  simp only [axis, LinearMap.pi_apply]
  split_ifs <;> rfl

private lemma spencer_apply {m n : ℕ} (r : Coord m →ₗ[ℝ] Endomorphism n)
    (b : Coord n →ₗ[ℝ] Coord m) (u v : Coord n) :
    spencer r b u v = r (b u) v - r (b v) u := rfl

private lemma action_apply {n : ℕ} (A : Endomorphism n) (t : TorsionSpace n) (u v : Coord n) :
    torsionAction A t u v = A (t u v) - t (A u) v - t u (A v) := rfl

private lemma spencer_alternating {m n : ℕ} (r : Coord m →ₗ[ℝ] Endomorphism n)
    (b : Coord n →ₗ[ℝ] Coord m) : spencer r b ∈ alternatingSpace n := by
  change ∀ u, spencer r b u u = 0
  intro u
  rw [spencer_apply, sub_self]

private lemma alternating_sub {n : ℕ} (x y : TorsionSpace n)
    (hx : x ∈ alternatingSpace n) (hy : y ∈ alternatingSpace n) :
    x - y ∈ alternatingSpace n := by
  change ∀ v, x v v = 0 at hx
  change ∀ v, y v v = 0 at hy
  change ∀ v, x v v - y v v = 0
  intro v
  rw [hx, hy, sub_self]

private lemma action_alternating {n : ℕ} (A : Endomorphism n) (t : TorsionSpace n)
    (ht : t ∈ alternatingSpace n) : torsionAction A t ∈ alternatingSpace n := by
  change ∀ u, t u u = 0 at ht
  change ∀ u, torsionAction A t u u = 0
  intro u
  have cross : t (A u) u + t u (A u) = 0 := by
    simpa only [map_add, LinearMap.add_apply, ht, zero_add, add_zero] using ht (u + A u)
  rw [action_apply, ht, map_zero]
  calc
    0 - t (A u) u - t u (A u) = -(t (A u) u + t u (A u)) := by abel
    _ = 0 := by rw [cross, neg_zero]

private def entry (i j k : Fin 3) : TorsionSpace 3 →ₗ[ℝ] ℝ :=
  (LinearMap.proj k).comp
    ((LinearMap.applyₗ (R := ℝ) (e j)).comp (LinearMap.applyₗ (R := ℝ) (e i)))

private def coordinate (j : Fin 3) : Coord 3 →ₗ[ℝ] Coord 1 :=
  LinearMap.pi fun _ => LinearMap.proj j

private def normalize : TorsionSpace 3 →ₗ[ℝ] (Coord 3 →ₗ[ℝ] Coord 1) :=
  (entry 0 1 1 - entry 0 1 2).smulRight (coordinate 0) -
    (entry 0 1 0).smulRight (coordinate 1) -
    (entry 0 2 0).smulRight (coordinate 2)

private lemma normalize_apply (t : TorsionSpace 3) (v : Coord 3) (i : Fin 1) :
    normalize t v i =
      (t (e 0) (e 1) 1 - t (e 0) (e 1) 2) * v 0 -
        t (e 0) (e 1) 0 * v 1 - t (e 0) (e 2) 0 * v 2 := by
  rfl

private lemma basisExpansion (v : Coord 3) :
    v 0 • e 0 + v 1 • e 1 + v 2 • e 2 = v := by
  funext i
  fin_cases i <;> norm_num [e, Pi.single_apply, ← Fin.val_inj, Pi.smul_apply, smul_eq_mul]
  congr 1 <;> exact Fin.ext rfl

private lemma normalize_spencer (b : Coord 3 →ₗ[ℝ] Coord 1) :
    normalize (spencer rho b) = b := by
  apply LinearMap.ext
  intro v
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rw [normalize_apply]
  simp only [spencer_apply, Pi.sub_apply, rho_apply]
  norm_num [e, Pi.single_apply, ← Fin.val_inj]
  conv_rhs => rw [← basisExpansion v]
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
  ring

private lemma normalize_sub (x y : TorsionSpace 3) :
    normalize (x - y) = normalize x - normalize y :=
  normalize.map_sub x y

private def C : Submodule ℝ (TorsionSpace 3) :=
  alternatingSpace 3 ⊓ LinearMap.ker normalize

private lemma mem_C (t : TorsionSpace 3) :
    t ∈ C ↔ t ∈ alternatingSpace 3 ∧ normalize t = 0 := Iff.rfl

private lemma normalization : IsNormalization rho C := by
  refine ⟨inf_le_left, ?_⟩
  intro t ht
  refine ⟨normalize t, ?_, ?_⟩
  · exact (mem_C _).2 ⟨alternating_sub t (spencer rho (normalize t)) ht (spencer_alternating _ _), by
      rw [normalize_sub, normalize_spencer, sub_self]⟩
  · intro b hb
    have h := ((mem_C _).1 hb).2
    rw [normalize_sub, normalize_spencer, sub_eq_zero] at h
    exact h.symm

private lemma rho_injective : Function.Injective rho := by
  intro a b h
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  have hv := congrArg (fun f : Endomorphism 3 => f (e 0) 0) h
  simpa [rho_apply, e, Pi.single_apply, ← Fin.val_inj] using hv

private lemma rho_closed : ClosedUnderBracket rho := by
  intro a b
  use 0
  apply LinearMap.ext
  intro v
  funext i
  simp only [map_zero, LinearMap.zero_apply, Pi.zero_apply, LinearMap.sub_apply, Pi.sub_apply,
    LinearMap.comp_apply, rho_apply]
  split_ifs <;> ring

private def b : Coord 3 →ₗ[ℝ] Coord 1 := coordinate 0

private def seed : TorsionSpace 3 :=
  let q : TorsionSpace 3 :=
    (LinearMap.proj 0).smulRight ((LinearMap.proj 1).smulRight (e 2))
  q - q.flip

private lemma seed_apply (u v : Coord 3) (i : Fin 3) :
    seed u v i = u 0 * (v 1 * e 2 i) - v 0 * (u 1 * e 2 i) := rfl

private def c : TorsionSpace 3 := seed + spencer rho b

private lemma c_apply (u v : Coord 3) (i : Fin 3) :
    c u v i = u 0 * (v 1 * e 2 i) - v 0 * (u 1 * e 2 i) +
      (u 0 * (if i = 2 then 0 else v i) - v 0 * (if i = 2 then 0 else u i)) := by
  rw [show c u v i = seed u v i + spencer rho b u v i from rfl]
  simp only [seed_apply, spencer_apply, Pi.sub_apply, rho_apply]
  rfl

private lemma c_alternating : c ∈ alternatingSpace 3 := by
  change ∀ u, c u u = 0
  intro u
  funext i
  simp only [c_apply, sub_self, add_zero, Pi.zero_apply]

private lemma c_normalized : c ∈ C := by
  refine (mem_C _).2 ⟨c_alternating, ?_⟩
  apply LinearMap.ext
  intro v
  funext i
  rw [normalize_apply]
  norm_num [c_apply, e, Pi.single_apply, ← Fin.val_inj]

private lemma mixed_term :
    torsionAction (rho (fun _ => 1)) c - spencer rho b ∈ C := by
  refine (mem_C _).2 ⟨alternating_sub (torsionAction (rho (fun _ => 1)) c) (spencer rho b)
    (action_alternating _ _ c_alternating) (spencer_alternating _ _), ?_⟩
  rw [normalize_sub, normalize_spencer, sub_eq_zero]
  apply LinearMap.ext
  intro v
  funext i
  rw [normalize_apply]
  simp only [action_apply, Pi.sub_apply, rho_apply]
  norm_num [c_apply, rho_apply, e, Pi.single_apply, ← Fin.val_inj, b, coordinate]

private lemma b_ne_zero : b ≠ 0 := by
  intro h
  have hv := congrArg (fun f : Coord 3 →ₗ[ℝ] Coord 1 => f (e 0) 0) h
  norm_num [b, coordinate, e, Pi.single_apply, ← Fin.val_inj] at hv

lemma counterexample : ¬ (type_of% @OMA.S_mo_495439.main) := by
  intro h
  have hδ : Function.Injective (spencer rho) :=
    (show Function.LeftInverse normalize (spencer rho) from normalize_spencer).injective
  exact b_ne_zero
    (h 1 3 rho rho_injective rho_closed hδ C normalization c c_normalized
      (fun _ => 1) b mixed_term)

end OMA.P_mo_495439

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495439.main) :=
  OMA.P_mo_495439.counterexample
