import OMAStatements.S_mo_468894
import Mathlib

open OMA.S_mo_468894

namespace OMA.P_mo_468894

lemma disc_spec (D : ℤ) (h : IsNegDisc D) :
    D < -4 ∨ D = -4 ∨ D = -3 := by
  rcases h with ⟨hn, h | h⟩ <;> omega

lemma norm_bound (D x y : ℤ) (h : IsNegDisc D) (hu : IsQuadUnit D (x,y)) :
    (2*x + discTrace D*y)^2 + (-D)*y^2 = 4 := by
  rcases h with ⟨_, h | h⟩ <;>
    simp [IsQuadUnit, qNorm, discTrace, discNorm, h] at hu ⊢
  · have hd : 4*((-D)/4) = -D := by omega
    linear_combination 4*hu - y^2*hd
  · have hd : 4*((1-D)/4) = 1-D := by omega
    linear_combination 4*hu - y^2*hd

lemma ybounds (D x y : ℤ) (h : IsNegDisc D) (hu : IsQuadUnit D (x,y)) :
    -1 ≤ y ∧ y ≤ 1 := by
  have hs := norm_bound D x y h hu
  have hd : 0 ≤ -D-3 := by rcases disc_spec D h with h' | h' | h' <;> omega
  have hy : 3*y^2 ≤ 4 :=
    by nlinarith [mul_nonneg hd (sq_nonneg y), sq_nonneg (2*x + discTrace D*y)]
  constructor <;> nlinarith [sq_nonneg (y-1), sq_nonneg (y+1)]

lemma ordinary (D : ℤ) (h : IsNegDisc D) (hd : D < -4) (u : ℤ × ℤ) :
    IsQuadUnit D u ↔ u = (1,0) ∨ u = (-1,0) := by
  rcases u with ⟨x,y⟩
  constructor
  · intro hu
    obtain ⟨hl, hr⟩ := ybounds D x y h hu
    have hs := norm_bound D x y h hu
    have hy : y = 0 := by
      have hc : y = -1 ∨ y = 0 ∨ y = 1 := by omega
      have hp := sq_nonneg (2*x + discTrace D*y)
      rcases hc with rfl | rfl | rfl <;> first | rfl | nlinarith
    subst y
    simp [IsQuadUnit, qNorm] at hu
    have hx : (x-1)*(x+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hx with hx | hx
    · left; congr 1 <;> omega
    · right; congr 1 <;> omega
  · rintro (he | he) <;> rw [he] <;> simp [IsQuadUnit, qNorm]

lemma exceptional4 (u : ℤ × ℤ) :
    IsQuadUnit (-4) u ↔ u = (1,0) ∨ u = (-1,0) ∨ u = (0,1) ∨ u = (0,-1) := by
  rcases u with ⟨x,y⟩
  constructor
  · intro hu
    obtain ⟨hl, hr⟩ := ybounds (-4) x y (by unfold IsNegDisc; decide) hu
    norm_num [IsQuadUnit, qNorm, discTrace, discNorm] at hu
    have hx : x*x ≤ 1 := by nlinarith [sq_nonneg y]
    have hxl : -1 ≤ x := by nlinarith [sq_nonneg (x+1)]
    have hxr : x ≤ 1 := by nlinarith [sq_nonneg (x-1)]
    interval_cases x <;> interval_cases y <;> first | decide | norm_num at hu
  · rintro (he | he | he | he) <;> rw [he] <;> unfold IsQuadUnit <;> decide

lemma exceptional3 (u : ℤ × ℤ) :
    IsQuadUnit (-3) u ↔ u = (1,0) ∨ u = (-1,0) ∨ u = (0,1) ∨ u = (0,-1) ∨
      u = (-1,1) ∨ u = (1,-1) := by
  rcases u with ⟨x,y⟩
  constructor
  · intro hu
    obtain ⟨hl, hr⟩ := ybounds (-3) x y (by unfold IsNegDisc; decide) hu
    have hs := norm_bound (-3) x y (by unfold IsNegDisc; decide) hu
    norm_num [discTrace] at hs
    have hw : (2*x+y)^2 ≤ 4 := by nlinarith [sq_nonneg y]
    have hwl : -2 ≤ 2*x+y := by nlinarith [sq_nonneg (2*x+y+2)]
    have hwr : 2*x+y ≤ 2 := by nlinarith [sq_nonneg (2*x+y-2)]
    have hxl : -1 ≤ x := by omega
    have hxr : x ≤ 1 := by omega
    interval_cases x <;> interval_cases y <;> first | decide | norm_num at hs
  · rintro (he | he | he | he | he | he) <;> rw [he] <;> unfold IsQuadUnit <;> decide

lemma unit_bounds (D x y : ℤ) (h : IsNegDisc D) (hu : IsQuadUnit D (x,y)) :
    (-1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1) ∧
    ((x,y) ≠ (1,0) → (x,y) ≠ (-1,0) →
      1 ≤ 2-2*x-discTrace D*y ∧ 2-2*x-discTrace D*y ≤ 3) := by
  rcases disc_spec D h with hd | rfl | rfl
  · rcases (ordinary D h hd _).mp hu with he | he <;> cases he <;> simp
  · rcases (exceptional4 _).mp hu with he | he | he | he <;>
      cases he <;> norm_num [discTrace]
  · rcases (exceptional3 _).mp hu with he | he | he | he | he | he <;>
      cases he <;> norm_num [discTrace]

lemma fix_order (D : ℤ) (h : IsNegDisc D) (N : ℕ) (hN : 4 ≤ N)
    (u v : ℤ × ℤ) (hu : IsQuadUnit D u) (hne : u ≠ (1,0))
    (hf : qCongrMod N (qMul D u v) v) (ho : HasExactOrderMod N v) : False := by
  rcases u with ⟨x,y⟩
  rcases v with ⟨a,b⟩
  by_cases hm : (x,y) = (-1,0)
  · cases hm
    apply ho.2 2 (by omega) (by omega)
    rcases hf with ⟨⟨p,hp⟩,⟨q,hq⟩⟩
    simp [qMul] at hp hq
    change (N : ℤ) ∣ 2*a-0 ∧ (N : ℤ) ∣ 2*b-0
    exact ⟨⟨-p, by linear_combination -hp⟩, ⟨-q, by linear_combination -hq⟩⟩
  · let t := discTrace D
    let n := discNorm D
    let k := 2-2*x-t*y
    obtain ⟨_, hk⟩ := unit_bounds D x y h hu
    obtain ⟨hk1, hk3⟩ : 1 ≤ k ∧ k ≤ 3 := hk hne hm
    have kc : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
    apply ho.2 k.toNat (by omega) (by omega)
    rcases hf with ⟨ha,hb⟩
    change (N : ℤ) ∣ x*a-n*y*b-a at ha
    change (N : ℤ) ∣ x*b+y*a+t*y*b-b at hb
    change (N : ℤ) ∣ (k.toNat : ℤ)*a-0 ∧ (N : ℤ) ∣ (k.toNat : ℤ)*b-0
    rw [kc, sub_zero, sub_zero]
    change x*x+t*x*y+n*y*y = 1 at hu
    have ea : k*a = (x+t*y-1)*(x*a-n*y*b-a) + (n*y)*(x*b+y*a+t*y*b-b) := by
      dsimp [k]
      linear_combination -a*hu
    have eb : k*b = (-y)*(x*a-n*y*b-a) + (x-1)*(x*b+y*a+t*y*b-b) := by
      dsimp [k]
      linear_combination -b*hu
    exact ⟨ea ▸ dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _),
      eb ▸ dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)⟩

abbrev ringOf (R : CommRingData) : CommRing R.Carrier := by
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  exact CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm _ _).trans (R.add_neg a)) R.mul_assoc R.mul_comm R.one_mul R.mul_add

end OMA.P_mo_468894

open OMA.P_mo_468894

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_468894.main := by
  refine ⟨?_, ?_, ?_, by decide +kernel, by decide +kernel, ?_, ?_, ?_, by decide +kernel⟩
  · intro D h
    refine ⟨?_, ?_, ordinary D h, ?_, ?_, ?_, ?_, fix_order D h⟩
    · intro u v
      simp only [qNorm, qMul]
      ring
    · intro u hu
      simp only [IsQuadUnit, qNorm] at hu
      apply Prod.ext
      · change u.1 * (u.1 + discTrace D*u.2) - discNorm D*u.2*(-u.2) = 1
        linear_combination hu
      · simp only [qMul, qConj]
        ring
    · rintro rfl; exact exceptional4
    · rintro rfl; exact exceptional3
    · rintro N hn ⟨x,y⟩ hu ⟨hx,hy⟩
      obtain ⟨⟨hxl,hxr,hyl,hyr⟩,_⟩ := unit_bounds D x y h hu
      change (N : ℤ) ∣ x-1 at hx
      change (N : ℤ) ∣ y-0 at hy
      have h1 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hx (by omega)
      have h2 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hy (by omega)
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    · exact ⟨(-1,0), by simp [IsQuadUnit, qNorm], by decide, by unfold qCongrMod; decide⟩
  · refine ⟨(-1,1), (1,1), by unfold IsQuadUnit; decide, by decide,
      by unfold qCongrMod; decide, by decide, ?_⟩
    intro k hkl hkr
    interval_cases k <;> unfold qCongrMod <;> decide
  · rintro D a b c ⟨ha,hac,hab,hba,_,hd,_⟩
    nlinarith [mul_nonneg (show 0 ≤ a from ha.le) (sub_nonneg.mpr hac),
      mul_nonneg (show 0 ≤ a+b by omega) (sub_nonneg.mpr hba)]
  · intro R i hi
    dsimp only
    intro x y hp
    letI := ringOf R
    change i*i = -1 at hi
    change y*y = x*x*x + (-1)*x + 0 at hp
    change (i*y)*(i*y) = (-x)*(-x)*(-x) + (-1)*(-x) + 0 ∧
      (-(-x), i*(i*y)) = (x, -y)
    refine ⟨?_, Prod.ext (neg_neg x) ?_⟩
    · linear_combination y^2*hi - hp
    · change i*(i*y) = -y
      rw [← mul_assoc, hi, neg_one_mul]
  · intro R z hz
    letI := ringOf R
    change z*z+z+1 = 0 at hz
    have hz3 : z*z*z = 1 := by linear_combination (z-1)*hz
    constructor
    · intro x y hp
      change y*y = x*x*x + 0*x + 1 at hp
      change y*y = (z*x)*(z*x)*(z*x) + 0*(z*x) + 1 ∧ (z*(z*(z*x)), y) = (x,y)
      refine ⟨?_, Prod.ext ?_ rfl⟩
      · linear_combination hp - x^3*hz3
      · change z*(z*(z*x)) = x
        rw [← mul_assoc z z x, ← mul_assoc z (z*z) x, ← mul_assoc z z z, hz3, one_mul]
    · change 1*1 = (0 : R.Carrier)*0*0 + 0*0 + 1 ∧ (z*0,1) = (0,1)
      simp
  · intro α β _ _ G e mul inv X act hG he hm hi ha hl hx hX hc heX haX hf
    classical
    let A := ↥G.toFinset
    let B := ↥X.toFinset
    have memA (g : A) : g.val ∈ G := List.mem_toFinset.mp g.property
    have memB (x : B) : x.val ∈ X := List.mem_toFinset.mp x.property
    letI : Mul A := ⟨fun g h => ⟨mul g h, List.mem_toFinset.mpr (hm g (memA g) h (memA h))⟩⟩
    letI : Inv A := ⟨fun g => ⟨inv g, List.mem_toFinset.mpr (hi g (memA g))⟩⟩
    letI : One A := ⟨⟨e, List.mem_toFinset.mpr he⟩⟩
    letI : Group A := Group.ofLeftAxioms
      (fun g h k => Subtype.ext (ha g (memA g) h (memA h) k (memA k)))
      (fun g => Subtype.ext (hl g (memA g))) (fun g => Subtype.ext (hx g (memA g)))
    letI : MulAction A B :=
      { smul := fun g x => ⟨act g x, List.mem_toFinset.mpr (hc g (memA g) x (memB x))⟩
        one_smul := fun x => Subtype.ext (heX x (memB x))
        mul_smul := fun g h x => Subtype.ext (haX g (memA g) h (memA h) x (memB x)) }
    have free (g : A) (x : B) (hh : g • x = x) : g = 1 :=
      Subtype.ext (hf g (memA g) x (memB x) (congrArg Subtype.val hh))
    have inj (x : B) : Function.Injective (fun g : A => g • x) := by
      intro g h hh
      change g • x = h • x at hh
      have hh' : (g⁻¹ * h) • x = x := by rw [mul_smul, ← hh, inv_smul_smul]
      exact inv_mul_eq_one.mp (free _ _ hh')
    let equiv (x : B) : MulAction.orbit A x ≃ A :=
      (Equiv.ofBijective (fun g : A => (⟨g • x, ⟨g,rfl⟩⟩ : MulAction.orbit A x))
        ⟨fun _ _ hh => inj x (congrArg Subtype.val hh), fun ⟨y,g,hg⟩ =>
          ⟨g, Subtype.ext hg⟩⟩).symm
    have cardA : Nat.card A = G.length :=
      Nat.card_eq_fintype_card.trans ((Fintype.card_coe _).trans (List.toFinset_card_of_nodup hG))
    have cardB : Nat.card B = X.length :=
      Nat.card_eq_fintype_card.trans ((Fintype.card_coe _).trans (List.toFinset_card_of_nodup hX))
    rw [← cardA, ← cardB, Nat.card_congr ((MulAction.selfEquivSigmaOrbits A B).trans
      ((Equiv.sigmaCongrRight fun (w : MulAction.orbitRel.Quotient A B) => equiv w.out).trans (Equiv.sigmaEquivProd _ _))),
      Nat.card_prod, mul_comm]
    exact dvd_mul_right _ _
