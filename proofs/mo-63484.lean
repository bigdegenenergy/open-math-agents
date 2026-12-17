import OMAStatements.S_mo_63484

open OMA.S_mo_63484

namespace OMA.P_mo_63484

lemma add_zero' {V : SymplecticModule} (x : V.Carrier) : V.add x V.zero = x := by
  rw [V.add_comm]; exact V.zero_add x

lemma neg_add' {V : SymplecticModule} (x : V.Carrier) : V.add (V.neg x) x = V.zero := by
  rw [V.add_comm]; exact V.add_neg x

lemma cancel_left {V : SymplecticModule} {a b c : V.Carrier}
    (h : V.add a b = V.add a c) : b = c := by
  have h2 : V.add (V.neg a) (V.add a b) = V.add (V.neg a) (V.add a c) := by rw [h]
  rw [← V.add_assoc, ← V.add_assoc, neg_add', V.zero_add, V.zero_add] at h2
  exact h2

lemma P_zero {V : SymplecticModule} (P : SymplecticAuto V) : P.toFun V.zero = V.zero := by
  have h := P.map_add V.zero V.zero
  rw [V.zero_add] at h
  apply cancel_left (a := P.toFun V.zero)
  exact h.symm.trans (add_zero' _).symm

lemma P_neg {V : SymplecticModule} (P : SymplecticAuto V) (x : V.Carrier) :
    P.toFun (V.neg x) = V.neg (P.toFun x) := by
  apply cancel_left (a := P.toFun x)
  rw [← P.map_add, V.add_neg, V.add_neg, P_zero]

lemma om_zero_right {V : SymplecticModule} (x : V.Carrier) : V.omega x V.zero = 0 := by
  have h := V.omega_add_right x V.zero V.zero
  rw [V.zero_add] at h
  omega

lemma om_zero_left {V : SymplecticModule} (x : V.Carrier) : V.omega V.zero x = 0 := by
  have h := V.omega_add_left V.zero V.zero x
  rw [V.zero_add] at h
  omega

lemma om_sub_right {V : SymplecticModule} (x y z : V.Carrier) :
    V.omega x (smSub V y z) = V.omega x y - V.omega x z := by
  unfold smSub; rw [V.omega_add_right, V.omega_neg_right]; omega

lemma om_sub_left {V : SymplecticModule} (x y z : V.Carrier) :
    V.omega (smSub V x y) z = V.omega x z - V.omega y z := by
  unfold smSub; rw [V.omega_add_left, V.omega_neg_left]; omega

lemma kR {V : SymplecticModule} {A B : SymplecticAuto V} {u : V.Carrier × V.Carrier}
    (h : InMeyerKernel A B u) (z : V.Carrier) :
    V.omega z (A.invFun u.1) - V.omega z u.1 + V.omega z (B.toFun u.2) - V.omega z u.2 = 0 := by
  unfold InMeyerKernel at h
  have h2 := congrArg (fun t => V.omega z t) h
  simp only [V.omega_add_right, om_sub_right, om_zero_right] at h2
  omega

lemma kL {V : SymplecticModule} {A B : SymplecticAuto V} {u : V.Carrier × V.Carrier}
    (h : InMeyerKernel A B u) (z : V.Carrier) :
    V.omega (A.invFun u.1) z - V.omega u.1 z + V.omega (B.toFun u.2) z - V.omega u.2 z = 0 := by
  unfold InMeyerKernel at h
  have h2 := congrArg (fun t => V.omega t z) h
  simp only [V.omega_add_left, om_sub_left, om_zero_left] at h2
  omega

end OMA.P_mo_63484

open OMA.P_mo_63484 in
theorem OMA.solution : type_of% @OMA.S_mo_63484.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V A B u v hu hv
    have hA : V.omega (A.invFun u.1) (A.invFun v.1) = V.omega u.1 v.1 :=
      (autoInv A).map_omega u.1 v.1
    have hB : V.omega (B.toFun u.2) (B.toFun v.2) = V.omega u.2 v.2 := B.map_omega u.2 v.2
    have k0 := kL hu (A.invFun v.1)
    have k1 := kR hv u.1
    have k2 := kR hv (B.toFun u.2)
    have k3 := kR hv u.2
    have s1 := V.omega_skew v.1 u.2
    have s2 := V.omega_skew v.1 (B.toFun u.2)
    have s3 := V.omega_skew v.2 u.2
    have s4 := V.omega_skew v.2 (B.toFun u.2)
    unfold meyerForm
    simp only [om_sub_right, V.omega_add_left]
    omega
  · intro V B u₁ u₂ v₁ v₂
    constructor
    · unfold meyerForm
      simp only [V.omega_add_left]
      omega
    · unfold meyerForm
      rw [B.map_add]
      simp only [om_sub_right, V.omega_add_right]
      omega
  · intro V P A B u v h
    refine ⟨?_, ?_⟩
    · unfold InMeyerKernel at h ⊢
      show V.add (smSub V (P.toFun (A.invFun (P.invFun (P.toFun u.1)))) (P.toFun u.1))
        (smSub V (P.toFun (B.toFun (P.invFun (P.toFun u.2)))) (P.toFun u.2)) = V.zero
      rw [P.left_inv, P.left_inv]
      unfold smSub at h ⊢
      rw [← P_neg, ← P_neg, ← P.map_add, ← P.map_add, ← P.map_add, h, P_zero]
    · show V.omega (V.add (P.toFun u.1) (P.toFun u.2))
          (smSub V (P.toFun v.2) (P.toFun (B.toFun (P.invFun (P.toFun v.2))))) =
        V.omega (V.add u.1 u.2) (smSub V v.2 (B.toFun v.2))
      rw [P.left_inv]
      unfold smSub
      rw [← P_neg, ← P.map_add, ← P.map_add, P.map_omega]
  · intro V A B u v hu hv
    refine ⟨?_, ?_⟩
    · unfold InMeyerKernel at hu ⊢
      show V.add (smSub V (B.toFun u.2) u.2) (smSub V (A.invFun u.1) u.1) = V.zero
      rw [V.add_comm]; exact hu
    · have k1 := kR hv u.1
      have k2 := kR hv u.2
      show V.omega (V.add u.2 u.1) (smSub V v.1 (A.invFun v.1)) =
        -(V.omega (V.add u.1 u.2) (smSub V v.2 (B.toFun v.2)))
      simp only [om_sub_right, V.omega_add_left]
      omega
  · intro V A B u v
    refine ⟨fun hv => ?_, ?_, fun hu => ?_⟩
    · have k : V.omega (V.add u.1 u.2) v.1 - V.omega (V.add u.1 u.2) v.1 +
          V.omega (V.add u.1 u.2) (B.toFun v.2) - V.omega (V.add u.1 u.2) v.2 = 0 :=
        kR hv (V.add u.1 u.2)
      unfold meyerForm
      rw [om_sub_right]
      omega
    · show V.omega (V.add u.1 u.2) (smSub V v.2 v.2) = 0
      rw [om_sub_right]
      omega
    · have k : V.omega (A.invFun u.1) (A.invFun v.2) - V.omega u.1 (A.invFun v.2) +
          V.omega (A.invFun u.2) (A.invFun v.2) - V.omega u.2 (A.invFun v.2) = 0 :=
        kL hu (A.invFun v.2)
      have h1 : V.omega (A.invFun u.1) (A.invFun v.2) = V.omega u.1 v.2 :=
        (autoInv A).map_omega u.1 v.2
      have h2 : V.omega (A.invFun u.2) (A.invFun v.2) = V.omega u.2 v.2 :=
        (autoInv A).map_omega u.2 v.2
      show V.omega (V.add u.1 u.2) (smSub V v.2 (A.invFun v.2)) = 0
      rw [om_sub_right, V.omega_add_left, V.omega_add_left]
      omega
  · intro V₁ V₂ B₁ B₂ x₁ y₁ x₂ y₂ x₁' y₁' x₂' y₂'
    rfl
