import OMAStatements.S_mo_319258

open OMA.S_mo_319258
open scoped BigOperators

namespace OMA.P_mo_319258


/- The algebra has odd exterior generators x, y and an even generator z with z² = 0.
   On x times a monomial lacking x, the operator removes x and multiplies by
   the exponent of z minus the exponent of y. It vanishes on all other monomials. -/
private abbrev Index := Fin 8
private abbrev Vec := Index → ℂ
private abbrev Term := ℤ × Index

private def bit (i : Index) (n : ℕ) : ℕ := (i.val / 2^n) % 2
private def deg (i : Index) : ℤ := (bit i 0 : ℤ) + bit i 1
private def basis (i : Index) : Vec := Pi.single i 1
private def atom (i : Index) : Term := (1, i)
private def coeff (a : Term) (i : Index) : ℤ := if i = a.2 then a.1 else 0

private def tmul (a b : Term) : Term :=
  (a.1 * b.1 * (if a.2.val &&& b.2.val ≠ 0 then 0
                else if bit a.2 1 * bit b.2 0 = 1 then -1 else 1),
    Fin.ofNat 8 (a.2.val ||| b.2.val))

private def tdelta (a : Term) : Term :=
  (a.1 * (bit a.2 0 : ℤ) * ((bit a.2 2 : ℤ) - bit a.2 1),
    Fin.ofNat 8 (a.2.val - bit a.2 0))

private def val (a : Term) : Vec := (a.1 : ℂ) • basis a.2

@[simp] private theorem val_atom (i : Index) : val (atom i) = basis i := by
  simp [val, atom]

private theorem val_apply (a : Term) (i : Index) : val a i = (coeff a i : ℂ) := by
  by_cases h : i = a.2 <;> simp [val, basis, coeff, h]

private noncomputable def lin {M : Type} [AddCommGroup M] [Module ℂ M]
    (f : Index → M) : Vec →ₗ[ℂ] M :=
  LinearMap.lsum ℂ (fun _ : Index => ℂ) ℂ
    (fun i => (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (f i))

@[simp] private theorem lin_basis {M : Type} [AddCommGroup M] [Module ℂ M]
    (f : Index → M) (i : Index) : lin f (basis i) = f i := by
  simp [lin, basis]

private noncomputable def wedge : Vec →ₗ[ℂ] Vec →ₗ[ℂ] Vec :=
  lin (fun i => lin (fun j => val (tmul (atom i) (atom j))))

private noncomputable def delta : Vec →ₗ[ℂ] Vec :=
  lin (fun i => val (tdelta (atom i)))

@[simp] private theorem wedge_val (a b : Term) :
    wedge (val a) (val b) = val (tmul a b) := by
  simp [wedge, val, tmul, atom, smul_smul] <;>
    rw [mul_comm (b.1 : ℂ) (a.1 : ℂ)]

@[simp] private theorem delta_val (a : Term) : delta (val a) = val (tdelta a) := by
  simp [delta, val, tdelta, atom, smul_smul, mul_assoc]

@[simp] private theorem wedge_basis (i j : Index) :
    wedge (basis i) (basis j) = val (tmul (atom i) (atom j)) := by
  simp [wedge]

@[simp] private theorem delta_basis (i : Index) : delta (basis i) = val (tdelta (atom i)) := by
  simp [delta]

private def iparity (p : ℤ) : ℤ := if p % 2 = 0 then 1 else -1

private theorem sign_cast (p : ℤ) : sign p = (iparity p : ℂ) := by
  by_cases h : p % 2 = 0 <;> simp [sign, iparity, h]

private def bracketCoeffs (p : ℤ) (a b : Term) (c : Term → ℤ) : ℤ :=
  iparity p * (c (tdelta (tmul a b)) -
    c (tmul (tdelta a) b) - iparity p * c (tmul a (tdelta b)))

private theorem mapped_bracket (p : ℤ) (a b : Term) (F : Vec →ₗ[ℂ] Vec)
    (i : Index) (c : Term → ℤ) (h : ∀ t, F (val t) i = (c t : ℂ)) :
    F (bvBracket wedge delta p (val a) (val b)) i = (bracketCoeffs p a b c : ℂ) := by
  simp only [bvBracket, bracketCoeffs, wedge_val, delta_val, map_smul, map_sub,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h, sign_cast, Int.cast_mul, Int.cast_sub]

private def project (p : ℤ) : Vec →ₗ[ℂ] Vec where
  toFun x i := if deg i = p then x i else 0
  map_add' x y := by
    funext i
    by_cases h : deg i = p <;> simp [h]
  map_smul' a x := by
    funext i
    by_cases h : deg i = p <;> simp [h]

private theorem project_apply (p : ℤ) (x : Vec) (i : Index) :
    project p x i = if deg i = p then x i else 0 := rfl

private theorem project_basis (p : ℤ) (i : Index) :
    project p (basis i) = if deg i = p then basis i else 0 := by
  funext k
  by_cases h : k = i
  · subst k
    by_cases hp : deg i = p <;> simp [project_apply, basis, hp]
  · by_cases hp : deg i = p <;> simp [project_apply, basis, h, hp]

private theorem project_val (p : ℤ) (a : Term) :
    project p (val a) = if deg a.2 = p then val a else 0 := by
  by_cases h : deg a.2 = p <;> simp [val, project_basis, h]

private def LinearIn (f : Vec → Vec) : Prop :=
  (∀ x y, f (x + y) = f x + f y) ∧ (∀ (c : ℂ) x, f (c • x) = c • f x)

private theorem extend {f g : Vec → Vec} (hf : LinearIn f) (hg : LinearIn g)
    (h : ∀ i, f (basis i) = g (basis i)) : ∀ x, f x = g x := by
  let fl : Vec →ₗ[ℂ] Vec := ⟨⟨f, hf.1⟩, hf.2⟩
  let gl : Vec →ₗ[ℂ] Vec := ⟨⟨g, hg.1⟩, hg.2⟩
  have eq : fl = gl := LinearMap.pi_ext fun i a => by
    have ha : Pi.single i a = a • basis i := by
      funext j
      by_cases hj : j = i <;> simp [basis, hj]
    rw [ha, map_smul, map_smul]
    exact congrArg (a • ·) (h i)
  intro x
  exact LinearMap.congr_fun eq x

private def BilinearIn (f : Vec → Vec → Vec) : Prop :=
  (∀ y, LinearIn (fun x => f x y)) ∧ (∀ x, LinearIn (f x))

private theorem extend₂ {f g : Vec → Vec → Vec} (hf : BilinearIn f) (hg : BilinearIn g)
    (h : ∀ i j, f (basis i) (basis j) = g (basis i) (basis j)) : ∀ x y, f x y = g x y :=
  fun x y => extend (hf.1 y) (hg.1 y)
    (fun i => extend (hf.2 (basis i)) (hg.2 (basis i)) (h i) y) x

private def TrilinearIn (f : Vec → Vec → Vec → Vec) : Prop :=
  (∀ y z, LinearIn (fun x => f x y z)) ∧
    (∀ x z, LinearIn (fun y => f x y z)) ∧ (∀ x y, LinearIn (f x y))

private theorem extend₃ {f g : Vec → Vec → Vec → Vec} (hf : TrilinearIn f)
    (hg : TrilinearIn g)
    (h : ∀ i j k, f (basis i) (basis j) (basis k) = g (basis i) (basis j) (basis k)) :
    ∀ x y z, f x y z = g x y z :=
  fun x y z => extend (hf.1 y z) (hg.1 y z)
    (fun i => extend₂ ⟨hf.2.1 (basis i), hf.2.2 (basis i)⟩
      ⟨hg.2.1 (basis i), hg.2.2 (basis i)⟩ (h i) y z) x

private theorem assoc_data : ∀ i j k t : Index,
    coeff (tmul (tmul (atom i) (atom j)) (atom k)) t =
      coeff (tmul (atom i) (tmul (atom j) (atom k))) t := by
  intro i
  fin_cases i <;> decide

private theorem comm_data : ∀ i j t : Index,
    coeff (tmul (atom i) (atom j)) t =
      iparity (deg i * deg j) * coeff (tmul (atom j) (atom i)) t := by decide

private theorem mul_degree_data : ∀ i j : Index,
    (tmul (atom i) (atom j)).1 = 0 ∨
      deg (tmul (atom i) (atom j)).2 = deg i + deg j := by decide

private theorem delta_degree_data : ∀ i : Index,
    (tdelta (atom i)).1 = 0 ∨ deg (tdelta (atom i)).2 = deg i - 1 := by decide

private theorem bv_data : ∀ i j k t : Index,
    bracketCoeffs (deg i) (atom i) (tmul (atom j) (atom k)) (fun a => coeff a t) =
      bracketCoeffs (deg i) (atom i) (atom j) (fun a => coeff (tmul a (atom k)) t) +
        iparity ((deg i - 1) * deg j) *
          bracketCoeffs (deg i) (atom i) (atom k) (fun a => coeff (tmul (atom j) a) t) := by
  intro i
  fin_cases i <;> decide

private theorem associative : ∀ x y z, wedge (wedge x y) z = wedge x (wedge y z) := by
  apply extend₃
  · refine ⟨?_, ?_, ?_⟩ <;> intros <;> constructor <;> intros <;>
      simp [map_add, LinearMap.add_apply, LinearMap.smul_apply]
  · refine ⟨?_, ?_, ?_⟩ <;> intros <;> constructor <;> intros <;>
      simp [map_add, LinearMap.add_apply, LinearMap.smul_apply]
  · intro i j k
    funext t
    simp only [← val_atom k, ← val_atom i, ← val_atom j, wedge_val, val_apply]
    exact_mod_cast assoc_data i j k t

private theorem gradedCommutative (p q : ℤ) : ∀ x y,
    wedge (project p x) (project q y) = sign (p * q) • wedge (project q y) (project p x) := by
  apply extend₂
  · constructor <;> intro <;> constructor <;> intros <;>
      simp [map_add, LinearMap.add_apply, LinearMap.smul_apply]
  · constructor <;> intro
    all_goals
      constructor
      · intro u v
        simp only [map_add, LinearMap.add_apply, smul_add]
      · intro c u
        simp only [map_smul, LinearMap.smul_apply, smul_comm (sign (p * q)) c]
  · intro i j
    by_cases hi : deg i = p <;> by_cases hj : deg j = q
    · subst p
      subst q
      funext t
      simp only [project_basis, if_true, wedge_basis, val_apply, Pi.smul_apply,
        smul_eq_mul, sign_cast, ← Int.cast_mul]
      exact congrArg (Int.cast : ℤ → ℂ) (comm_data i j t)
    all_goals simp [project_basis, hi, hj]

private theorem mul_degree (p q : ℤ) : ∀ x y,
    project (p + q) (wedge (project p x) (project q y)) =
      wedge (project p x) (project q y) := by
  apply extend₂
  · constructor <;> intro <;> constructor <;> intros <;>
      simp [map_add, LinearMap.add_apply, LinearMap.smul_apply]
  · constructor <;> intro <;> constructor <;> intros <;>
      simp [map_add, LinearMap.add_apply, LinearMap.smul_apply]
  · intro i j
    by_cases hi : deg i = p <;> by_cases hj : deg j = q
    · subst p
      subst q
      rcases mul_degree_data i j with h | h
      · simp [project_basis, val, h]
      · simp [project_basis, project_val, h]
    all_goals simp [project_basis, hi, hj]

private theorem delta_degree (p : ℤ) : ∀ x,
    project (p - 1) (delta (project p x)) = delta (project p x) := by
  apply extend
  · constructor <;> intros <;> simp
  · constructor <;> intros <;> simp
  · intro i
    by_cases hi : deg i = p
    · subst p
      rcases delta_degree_data i with h | h
      · simp [project_basis, val, h]
      · simp [project_basis, project_val, h]
    · simp [project_basis, hi]

private noncomputable def bracketMap (p : ℤ) : Vec →ₗ[ℂ] Vec →ₗ[ℂ] Vec :=
  LinearMap.mk₂ ℂ (bvBracket wedge delta p)
    (by
      intro x y z
      simp only [bvBracket, map_add, LinearMap.add_apply, smul_add, smul_sub]
      abel)
    (by
      intro c x y
      simp only [bvBracket, map_smul, LinearMap.smul_apply, smul_sub, smul_comm (sign p) c])
    (by
      intro x y z
      simp only [bvBracket, map_add, smul_add, smul_sub]
      abel)
    (by
      intro c x y
      simp only [bvBracket, map_smul, smul_sub, smul_comm (sign p) c])

private theorem bracketMap_apply (p : ℤ) (x y : Vec) :
    bracketMap p x y = bvBracket wedge delta p x y := rfl

private theorem bvRule (p q : ℤ) : ∀ x y z,
    bvBracket wedge delta p (project p x) (wedge (project q y) z) =
      wedge (bvBracket wedge delta p (project p x) (project q y)) z +
        sign ((p - 1) * q) • wedge (project q y) (bvBracket wedge delta p (project p x) z) := by
  simp only [← bracketMap_apply]
  apply extend₃
  · refine ⟨?_, ?_, ?_⟩ <;> intros <;> constructor <;> intros <;>
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  · refine ⟨?_, ?_, ?_⟩ <;> intros
    all_goals
      constructor
      · intro u v
        simp only [map_add, LinearMap.add_apply, smul_add]
        abel
      · intro c u
        simp only [map_smul, LinearMap.smul_apply, smul_add, smul_comm (sign ((p - 1) * q)) c]
  · intro i j k
    by_cases hi : deg i = p <;> by_cases hj : deg j = q
    · subst p
      subst q
      simp only [project_basis, if_true, bracketMap_apply]
      funext t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← val_atom i, ← val_atom j,
        ← val_atom k, wedge_val]
      have hL := mapped_bracket (deg i) (atom i) (tmul (atom j) (atom k)) LinearMap.id t
        (fun a => coeff a t) (fun a => val_apply a t)
      have hR₁ := mapped_bracket (deg i) (atom i) (atom j)
        (LinearMap.flip wedge (val (atom k))) t (fun a => coeff (tmul a (atom k)) t)
        (fun a => by simp only [LinearMap.flip_apply, wedge_val, val_apply])
      have hR₂ := mapped_bracket (deg i) (atom i) (atom k) (wedge (val (atom j))) t
        (fun a => coeff (tmul (atom j) a) t)
        (fun a => by simp only [wedge_val, val_apply])
      simp only [LinearMap.id_apply] at hL
      simp only [LinearMap.flip_apply] at hR₁
      rw [hL, hR₁, hR₂]
      simpa only [sign_cast, ← Int.cast_mul, ← Int.cast_add] using
        congrArg (Int.cast : ℤ → ℂ) (bv_data i j k t)
    all_goals simp [project_basis, hi, hj]

private noncomputable def exampleAlgebra : DGBV Vec where
  grade := project
  grade_self p x := by
    funext i
    by_cases h : deg i = p <;> simp [project_apply, h]
  grade_other p q hpq x := by
    funext i
    by_cases h : deg i = p
    · simp [project_apply, h, hpq]
    · simp [project_apply, h]
  grade_sum x := by
    refine ⟨Finset.univ.image deg, ?_⟩
    funext i
    simp [Finset.sum_apply, project_apply, eq_comm]
  mul := wedge
  unit := basis 0
  unit_deg := by simp [project_basis, deg, bit]
  unit_left := by
    apply extend
    · constructor <;> intros <;> simp
    · constructor <;> intros <;> rfl
    · intro i
      have h : ∀ i : Index, tmul (atom 0) (atom i) = atom i := by decide
      simp [h]
  unit_right := by
    apply extend
    · constructor <;> intros <;> simp [LinearMap.add_apply, LinearMap.smul_apply]
    · constructor <;> intros <;> rfl
    · intro i
      have h : ∀ i : Index, tmul (atom i) (atom 0) = atom i := by decide
      simp [h]
  assoc := associative
  mul_deg p q x y hx hy := by simpa only [hx, hy] using mul_degree p q x y
  graded_comm p q x y hx hy := by simpa only [hx, hy] using gradedCommutative p q x y
  d := 0
  delta := delta
  d_deg := by simp
  delta_deg p x hx := by simpa only [hx] using delta_degree p x
  d_sq := by simp
  delta_sq := by
    apply extend
    · constructor <;> intros <;> simp
    · constructor <;> intros <;> simp
    · intro i
      have h : ∀ i : Index, (tdelta (tdelta (atom i))).1 = 0 := by decide
      rw [delta_basis, delta_val]
      simp only [val, h, Int.cast_zero, zero_smul]
  mixed := by simp
  d_leibniz := by simp
  bv_leibniz p q x y z hx hy := by simpa only [hx, hy] using bvRule p q x y z

private theorem diff_coeff (x : EquivComplex Vec) (i : ℕ) :
    equivDiff exampleAlgebra x i = delta (x (i + 1)) := by
  change (0 : Vec) + delta (x (i + 1)) = _
  exact zero_add _

private theorem undetected (x : Vec) : delta x 6 = 0 := by
  have h : (LinearMap.proj 6).comp delta = (0 : Vec →ₗ[ℂ] ℂ) := by
    apply LinearMap.pi_ext
    intro i a
    have ha : Pi.single i a = a • basis i := by
      funext j
      by_cases hj : j = i <;> simp [basis, hj]
    have hz : ∀ i : Index, coeff (tdelta (atom i)) 6 = 0 := by decide
    simp [ha, val_apply, hz]
  exact LinearMap.congr_fun h x

private noncomputable def x : EquivComplex Vec := Finsupp.single 0 (basis 5)
private noncomputable def y : EquivComplex Vec := Finsupp.single 0 (basis 3)

private theorem homogeneous_single (p : ℤ) (i : Index) (h : deg i = p) :
    Homogeneous exampleAlgebra p (Finsupp.single 0 (basis i)) := by
  intro k
  by_cases hk : k = 0
  · subst k
    simp [exampleAlgebra, project_basis, h]
  · simp [exampleAlgebra, Finsupp.single_eq_of_ne hk]

private theorem bracket_xy : displayedBracket exampleAlgebra x y 0 6 = -1 := by
  simp only [displayedBracket, x, y, Finsupp.single_eq_same, exampleAlgebra,
    delta_basis, wedge_val, val_apply]
  have h : coeff (tmul (tdelta (atom 5)) (tdelta (atom 3))) 6 = -1 := by decide
  simp [h]

private theorem bracket_yx : displayedBracket exampleAlgebra y x 0 6 = -1 := by
  simp only [displayedBracket, x, y, Finsupp.single_eq_same, exampleAlgebra,
    delta_basis, wedge_val, val_apply]
  have h : coeff (tmul (tdelta (atom 3)) (tdelta (atom 5))) 6 = -1 := by decide
  simp [h]

/- The coefficient of yz in the displayed operation is the same in both orders.
   This coefficient vanishes on every equivariant boundary. -/
private theorem no_lift (l : Operations Vec) (hl : IsLift exampleAlgebra l) : False := by
  have hx : Homogeneous exampleAlgebra 1 x := homogeneous_single 1 5 (by decide)
  have hy : Homogeneous exampleAlgebra 2 y := homogeneous_single 2 3 (by decide)
  have dx : equivDiff exampleAlgebra x = 0 := by
    ext i
    simp [diff_coeff, x]
  have dy : equivDiff exampleAlgebra y = 0 := by
    ext i
    simp [diff_coeff, y]
  have hdegrees : ∀ i : Fin 2, Homogeneous exampleAlgebra (![1, 2] i) (![x, y] i) := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have hswap : (![x, y] : Fin 2 → EquivComplex Vec) ∘ Equiv.swap 0 1 = ![y, x] := by
    funext i
    fin_cases i <;> simp
  have hs := hl.adjacent_skew 1 ![1, 2] ![x, y] hdegrees 0 1 rfl
  rw [hswap] at hs
  have hsign : sign (1 + (![1, 2] : Fin 2 → ℤ) 0 * ![1, 2] 1) = -1 := by
    norm_num [sign]
  rw [hsign, neg_one_smul] at hs
  obtain ⟨_, w, hw⟩ := hl.agrees 1 2 x y hx hy dx dy
  obtain ⟨_, v, hv⟩ := hl.agrees 2 1 y x hy hx dy dx
  have hw' := congrArg (fun f : EquivComplex Vec => f 0 6) hw
  have hv' := congrArg (fun f : EquivComplex Vec => f 0 6) hv
  have hs' := congrArg (fun f : EquivComplex Vec => f 0 6) hs
  simp only [Finsupp.sub_apply, Pi.sub_apply, bracket_xy, bracket_yx, diff_coeff,
    undetected] at hw' hv'
  simp only [Finsupp.neg_apply, Pi.neg_apply] at hs'
  rw [hs'] at hv'
  have hbad : (2 : ℂ) = 0 := by linear_combination hw' + hv'
  norm_num at hbad

end OMA.P_mo_319258

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319258.main) := by
  rintro ⟨l, hl, _⟩
  exact OMA.P_mo_319258.no_lift _ (hl _ OMA.P_mo_319258.exampleAlgebra)
