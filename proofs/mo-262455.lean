import OMAStatements.S_mo_262455

open OMA.S_mo_262455

namespace OMA.P_mo_262455

lemma mapDef {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (g : Gen → R)
    (s : ℤ) (r : Relation) : f (defect s g r) = defect s (f ∘ g) r := by
  cases r <;> simp only [defect, quadraticCoeff, Function.comp_apply, map_sum,
    map_add,map_sub,map_mul,map_zero,map_one,map_intCast,map_neg]
  all_goals split_ifs <;> simp only [map_add,map_sub,map_mul,map_zero,map_one,map_intCast,map_neg]

lemma rel (s : ℤ) (r : Relation) : defect s (named s) r = 0 := by
  have h := RingQuot.mkAlgHom_rel Coeff (show definingRelation s (defect s (FreeAlgebra.ι Coeff) r) 0 from ⟨r,rfl,rfl⟩)
  rw [map_zero] at h
  exact (mapDef (RingQuot.mkAlgHom Coeff (definingRelation s)).toRingHom _ s r).symm.trans h

def wF : Word := ![0,1,1]
def wG : Word := ![1,1,0]

lemma vanishAux {R : Type*} [Ring R] [Algebra Coeff R] (A B X Y Z E F G k : R)
    (hk : k = 1 ∨ k = -1)
    (hbr : (A*B*A-B*A*B)*E = k*E)
    (hbrG : (A*B*A-B*A*B)*G = 0)
    (hAF : F*(A*E) = A*E) (hBG : G*(B*E) = B*E)
    (hBF : B*F = F*B)
    (hAA : A*A*F = (X-Y)*F) (hBB : B*B*E = (Y-Z)*E)
    (hAY : A*Y*E = X*A*E) (hAZ : A*Z = Z*A)
    (hBX : B*X = X*B)
    (hBZ : B*Z*F = Y*B*F-k*F) : A*E = 0 := by
  have h1 : A*A*B*A*E = (X-Y)*B*A*E := calc
    _ = (A*A)*(B*F)*(A*E) := by simp only [mul_assoc, hAF]
    _ = (A*A)*(F*B)*(A*E) := by rw [hBF]
    _ = (A*A*F)*B*(A*E) := by simp only [mul_assoc]
    _ = (X-Y)*(F*B)*(A*E) := by rw [hAA]; simp only [mul_assoc]
    _ = (X-Y)*(B*F)*(A*E) := by rw [hBF]
    _ = _ := by simp only [mul_assoc,hAF]
  have h2 : A*B*A*B*E = B*A*B*B*E := by
    have h := congrArg (fun t => t*(B*E)) hbrG
    change ((A*B*A-B*A*B)*G)*(B*E) = 0*(B*E) at h
    rw [mul_assoc, hBG, zero_mul, sub_mul] at h
    simpa only [mul_assoc] using sub_eq_zero.mp h
  have h3 : B*A*B*B*E = (X-Y)*B*A*E+k*A*E := calc
    _ = B*A*(B*B*E) := by simp only [mul_assoc]
    _ = B*A*((Y-Z)*E) := by rw [hBB]
    _ = B*(A*(Y*E)-A*(Z*E)) := by rw [sub_mul, mul_assoc, mul_sub]
    _ = B*(X*A*E-Z*A*E) := by rw [← mul_assoc A Y, hAY, ← mul_assoc A Z, hAZ, mul_assoc]
    _ = (B*X)*(A*E)-B*Z*(A*E) := by simp only [mul_sub,mul_assoc]
    _ = X*B*(A*E)-B*Z*(F*(A*E)) := by rw [hBX,hAF]
    _ = X*B*(A*E)-(B*Z*F)*(A*E) := by simp only [mul_assoc]
    _ = X*B*(A*E)-(Y*B*F-k*F)*(A*E) := by rw [hBZ]
    _ = _ := by simp only [sub_mul,mul_assoc,hAF]; abel
  have h4' : - (k*(A*E)) = A*(k*E) := calc
    _ = (X-Y)*B*A*E - ((X-Y)*B*A*E+k*A*E) := by rw [mul_assoc k]; abel
    _ = A*A*B*A*E-B*A*B*B*E := by rw [h1,h3]
    _ = A*((A*B*A-B*A*B)*E) := by rw [← h2]; simp only [sub_mul,mul_sub,mul_assoc]
    _ = _ := by rw [hbr]
  have h5 : (5 : R) = 0 := by
    calc
      (5:R) = algebraMap Coeff R (5:Coeff) := (map_natCast (algebraMap Coeff R) 5).symm
      _ = 0 := by rw [show (5:Coeff)=0 by decide,map_zero]
  have hn : -(A*E) = A*E := by
    rcases hk with rfl | rfl
    · simpa using h4'
    · have h := h4'
      simp only [neg_mul,one_mul,neg_neg,mul_neg] at h
      exact h.symm
  have htwo : (2:R)*(A*E) = 0 := by
    rw [two_mul]
    calc
      A*E+A*E = A*E+ -(A*E) := congrArg (fun t => A*E+t) hn.symm
      _ = 0 := add_neg_cancel _
  calc
    A*E = (3:R)*(2*(A*E))-5*(A*E) := by noncomm_ring
    _ = 0 := by rw [htwo,h5]; simp

lemma idemR (w : Word) : named 1 (.idem w) * named 1 (.idem w) = named 1 (.idem w) := by
  simpa [defect,sub_eq_zero] using rel 1 (.orthogonal w w)
lemma crossR (i : Fin 2) (w : Word) : named 1 (.cross i)*named 1 (.idem w) =
    named 1 (.idem (swap i w))*named 1 (.cross i) := by
  simpa [defect,sub_eq_zero] using rel 1 (.crossIdem i w)
lemma supportR (i : Fin 2) (w : Word) :
    named 1 (.idem (swap i w)) * (named 1 (.cross i)*named 1 (.idem w)) =
    named 1 (.cross i)*named 1 (.idem w) := by
  rw [← mul_assoc, ← crossR, mul_assoc, idemR]

lemma braidR (w : Word) : (named 1 (.cross 0)*named 1 (.cross 1)*named 1 (.cross 0) -
    named 1 (.cross 1)*named 1 (.cross 0)*named 1 (.cross 1))*named 1 (.idem w) =
    (braidCoeff w : Presented 1)*named 1 (.idem w) := by
  simpa [defect,sub_mul,sub_eq_zero] using rel 1 (.braid w)
lemma quadR (i : Fin 2) (w : Word) : named 1 (.cross i)*named 1 (.cross i)*named 1 (.idem w) =
    quadraticCoeff (named 1) i w * named 1 (.idem w) := by
  simpa [defect,sub_mul,sub_eq_zero] using rel 1 (.quadratic i w)
lemma mlR (i : Fin 2) (w : Word) :
    named 1 (.dot i.castSucc)*named 1 (.cross i)*named 1 (.idem w) -
    named 1 (.cross i)*named 1 (.dot i.succ)*named 1 (.idem w) =
    (if w i.castSucc = w i.succ then 1 else 0)*named 1 (.idem w) := by
  simpa [defect,sub_mul,sub_eq_zero] using rel 1 (.mixedLeft i w)
lemma mrR (i : Fin 2) (w : Word) :
    named 1 (.dot i.succ)*named 1 (.cross i)*named 1 (.idem w) -
    named 1 (.cross i)*named 1 (.dot i.castSucc)*named 1 (.idem w) =
    -(if w i.castSucc = w i.succ then 1 else 0)*named 1 (.idem w) := by
  have h := rel 1 (.mixedRight i w)
  simp only [defect,Int.cast_one,add_mul,sub_mul] at h
  calc
    _ = -((if w i.castSucc = w i.succ then 1 else 0)*named 1 (.idem w)) :=
      eq_neg_of_add_eq_zero_left h
    _ = _ := (neg_mul (if w i.castSucc = w i.succ then (1 : Presented 1) else 0) (named 1 (.idem w))).symm
lemma farR (i : Fin 2) : named 1 (.cross i)*named 1 (.dot (farIndex i)) =
    named 1 (.dot (farIndex i))*named 1 (.cross i) := by
  simpa [defect,sub_eq_zero] using rel 1 (.far i)

def labels : Fin 6 → Fin 3 → Fin 3 :=
  ![![0,1,2], ![0,2,1], ![1,0,2], ![1,2,0], ![2,0,1], ![2,1,0]]

def colors (i : Fin 3) : ZMod 3 := if i = 1 then 0 else 1

def wOf (p : Fin 6) : Word := colors ∘ labels p

def val (p : Fin 6) (i : Fin 3) : Coeff := (labels p i).val

def rep : Gen → Matrix (Fin 6) (Fin 6) Coeff
  | .idem w => fun p q => if p = q ∧ wOf q = w then 1 else 0
  | .dot i => fun p q => if p = q then val q i else 0
  | .cross i => fun p q =>
      let u := wOf q i.castSucc
      let v := wOf q i.succ
      let x := val q i.castSucc
      let y := val q i.succ
      let sw := labels p = labels q ∘ Equiv.swap i.castSucc i.succ
      if u = v then (if p = q ∨ sw then -(x-y)⁻¹ else 0)
      else if sw then (if u = v + 1 then y-x else 1) else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma repRel (r : Relation) : defect (-1) rep r = 0 := by
  ext p q
  cases r with
  | orthogonal v w =>
    change (rep (.idem v)*rep (.idem w) - (if v=w then rep (.idem w) else 0)) p q = 0
    rw [Matrix.sub_apply,Matrix.mul_apply,sub_eq_zero]
    by_cases hv : v = w
    · subst v
      simp only [if_pos rfl]
      change (∑ j : Fin 6, (if p=j ∧ wOf j=w then (1:Coeff) else 0) *
          (if j=q ∧ wOf q=w then 1 else 0)) = if p=q ∧ wOf q=w then 1 else 0
      rw [Finset.sum_eq_single q]
      · by_cases h : wOf q = w <;> simp [h]
      · intro j _ hj
        simp [hj]
      · simp
    · rw [if_neg hv,Matrix.zero_apply]
      apply Finset.sum_eq_zero
      intro j _
      change (if p=j ∧ wOf j=v then (1:Coeff) else 0) *
        (if j=q ∧ wOf q=w then 1 else 0) = 0
      by_cases h : wOf j = v
      · by_cases hp : p = j
        · subst j
          by_cases hq : p = q
          · subst q
            have hne : wOf p ≠ w := fun e => hv (h.symm.trans e)
            simp [h,hne,hv]
          · simp [hq]
        · simp [hp]
      · simp [h]
  | unit =>
    change ((∑ w : Word, rep (.idem w)) - 1) p q = 0
    rw [Matrix.sub_apply,Matrix.sum_apply,Matrix.one_apply,sub_eq_zero]
    change (∑ w : Word, if p=q ∧ wOf q=w then (1:Coeff) else 0) = if p=q then 1 else 0
    by_cases h : p = q
    · subst p
      simp
    · simp [h]
  | dotIdem i w => revert i w p q; decide +kernel
  | crossIdem i w => revert i w p q; decide +kernel
  | dots i j => revert i j p q; decide +kernel
  | far i => revert i p q; decide +kernel
  | mixedLeft i w => revert i w p q; decide +kernel
  | mixedRight i w => revert i w p q; decide +kernel
  | quadratic i w => revert i w p q; decide +kernel
  | braid w => revert w p q; decide +kernel

end OMA.P_mo_262455

open OMA.P_mo_262455

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_262455.main := by
  constructor
  · let A := named 1 (.cross 0)
    let B := named 1 (.cross 1)
    let X := named 1 (.dot 0)
    let Y := named 1 (.dot 1)
    let Z := named 1 (.dot 2)
    let E := named 1 (.idem alternating)
    let F := named 1 (.idem wF)
    let G := named 1 (.idem wG)
    have hAF : F*(A*E)=A*E := by
      have h := supportR 0 alternating
      rw [show swap 0 alternating = wF by decide] at h
      exact h
    have hBG : G*(B*E)=B*E := by
      have h := supportR 1 alternating
      rw [show swap 1 alternating = wG by decide] at h
      exact h
    have hBF : B*F=F*B := by
      have h := crossR 1 wF
      rw [show swap 1 wF = wF by decide] at h
      exact h
    have hAG : A*G=G*A := by
      have h := crossR 0 wG
      rw [show swap 0 wG = wG by decide] at h
      exact h
    have hbr : (A*B*A-B*A*B)*E = 1*E := braidR alternating
    have hbrF : (A*B*A-B*A*B)*F = 0 := by
      have h := braidR wF
      change _ = (0:Presented 1)*F at h
      simpa using h
    have hbrG : (A*B*A-B*A*B)*G = 0 := by
      have h := braidR wG
      change _ = (0:Presented 1)*G at h
      simpa using h
    have hAA : A*A*F=(X-Y)*F := by
      have h := quadR 0 wF
      change A*A*F=(-(Y-X))*F at h
      simpa only [neg_sub] using h
    have hBB : B*B*E=(Y-Z)*E := by
      have h := quadR 1 alternating
      change B*B*E=(-(Z-Y))*E at h
      simpa only [neg_sub] using h
    have hAA' : A*A*E=(Y-X)*E := quadR 0 alternating
    have hBB' : B*B*G=(Z-Y)*G := quadR 1 wG
    have hAY : A*Y*E=X*A*E := by
      have h := mlR 0 alternating
      change X*A*E-A*Y*E=0*E at h
      exact (sub_eq_zero.mp (by simpa only [zero_mul] using h)).symm
    have hBY : B*Y*E=Z*B*E := by
      have h := mrR 1 alternating
      change Z*B*E-B*Y*E=-(0:Presented 1)*E at h
      exact (sub_eq_zero.mp (by simpa only [neg_zero,zero_mul] using h)).symm
    have hAZ : A*Z=Z*A := farR 0
    have hBX : B*X=X*B := farR 1
    have hBZ : B*Z*F=Y*B*F-1*F := by
      have h := mlR 1 wF
      change Y*B*F-B*Z*F=1*F at h
      linear_combination (norm := noncomm_ring) -h
    have hAX : A*X*G=Y*A*G-(-1)*G := by
      have h := mrR 0 wG
      change Y*A*G-A*X*G=-(1:Presented 1)*G at h
      linear_combination (norm := noncomm_ring) -h
    have hae := vanishAux A B X Y Z E F G 1 (Or.inl rfl) hbr hbrG hAF hBG hBF hAA hBB hAY hAZ hBX hBZ
    have hbe := vanishAux B A Z Y X E G F (-1) (Or.inr rfl)
      (by
        calc
          _ = -((A*B*A-B*A*B)*E) := by simp only [sub_mul]; abel
          _ = _ := by rw [hbr]; exact (neg_mul 1 E).symm)
      (by
        calc
          _ = -((A*B*A-B*A*B)*F) := by simp only [sub_mul]; abel
          _ = _ := by rw [hbrF,neg_zero])
      hBG hAF hAG hBB' hAA' hBY hBX hAZ hAX
    calc
      E = (A*B*A-B*A*B)*E := by rw [hbr,one_mul]
      _ = A*B*(A*E)-B*A*(B*E) := by simp only [sub_mul, mul_assoc]
      _ = 0 := by rw [hae,hbe]; simp
  · intro h
    let f := FreeAlgebra.lift Coeff rep
    have hf : ∀ ⦃x y⦄, definingRelation (-1) x y → f x = f y := by
      rintro x y ⟨r,rfl,rfl⟩
      rw [map_zero]
      change f.toRingHom (defect (-1) (FreeAlgebra.ι Coeff) r) = 0
      rw [mapDef f.toRingHom]
      have hh : f.toRingHom ∘ FreeAlgebra.ι Coeff = rep := by
        funext g
        exact FreeAlgebra.lift_ι_apply _ _
      rw [hh]
      exact repRel r
    have hh := congrArg (RingQuot.liftAlgHom Coeff ⟨f,hf⟩) h
    rw [named, RingQuot.liftAlgHom_mkAlgHom_apply, map_zero] at hh
    rw [show f (FreeAlgebra.ι Coeff (.idem alternating)) = rep (.idem alternating) from FreeAlgebra.lift_ι_apply _ _] at hh
    have hh' := congrArg (fun m : Matrix (Fin 6) (Fin 6) Coeff => m 0 0) hh
    exact (by decide : ¬ rep (.idem alternating) 0 0 = 0) hh'

