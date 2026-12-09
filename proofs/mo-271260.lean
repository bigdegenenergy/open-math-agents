import OMAStatements.S_mo_271260

open OMA.S_mo_271260

namespace OMA.P_mo_271260

lemma orbit_bij {G X : Type*} [Group G] [MulAction G X]
    (h : IsTorsor G X) (x : X) : Function.Bijective (fun g : G => g • x) := by
  constructor
  · intro a b hab
    obtain ⟨c, _, hc⟩ := h.2 x (b • x)
    exact (hc a hab).trans (hc b rfl).symm
  · intro y
    obtain ⟨a, ha, _⟩ := h.2 x y
    exact ⟨a, ha⟩

lemma of_surj (G : Type*) [Group G] : Function.Surjective (Abelianization.of : G → Abelianization G) :=
  QuotientGroup.mk_surjective

lemma comm_iff_inj (G : Type*) [Group G] :
    (∀ a b : G, a * b = b * a) ↔ Function.Injective (Abelianization.of : G → Abelianization G) := by
  constructor
  · intro hc a b hab
    letI := IsMulCommutative.of_comm hc
    have hm : a / b ∈ commutator G := QuotientGroup.eq_iff_div_mem.mp hab
    rw [commutator_eq_bot] at hm
    exact div_eq_one.mp (Subgroup.mem_bot.mp hm)
  · intro hi a b
    apply hi
    simp only [map_mul, mul_comm]

end OMA.P_mo_271260

open OMA.P_mo_271260

theorem OMA.solution : type_of% @OMA.S_mo_271260.main := by
  classical
  intro G _ X Y _ _ hx hy
  obtain ⟨x₀⟩ := hx.1
  obtain ⟨y₀⟩ := hy.1
  let Q := Quot (rel G X Y)
  let m : X → Y → Q := fun x y => Quot.mk (rel G X Y) (x,y)
  let ex : G ≃ X := Equiv.ofBijective _ (orbit_bij hx x₀)
  let ey : G ≃ Y := Equiv.ofBijective _ (orbit_bij hy y₀)
  have cx (a : G) : ex.symm (a • x₀) = a := ex.symm_apply_apply a
  have cy (b : G) : ey.symm (b • y₀) = b := ey.symm_apply_apply b
  have sx (g : G) (x : X) : ex.symm (g • x) = g * ex.symm x := by
    obtain ⟨a, rfl⟩ := ex.surjective x
    change ex.symm (g • (a • x₀)) = g * ex.symm (a • x₀)
    rw [← mul_smul, cx, cx]
  have sy (g : G) (y : Y) : ey.symm (g • y) = g * ey.symm y := by
    obtain ⟨b, rfl⟩ := ey.surjective y
    change ey.symm (g • (b • y₀)) = g * ey.symm (b • y₀)
    rw [← mul_smul, cy, cy]
  have R (g : G) (x : X) (y : Y) : m (g • x) y = m x (g • y) :=
    Quot.sound ⟨g, x, y, rfl, rfl⟩
  let F : Q → Abelianization G := Quot.lift
    (fun p : X × Y => Abelianization.of (ex.symm p.1 * ey.symm p.2)) (by
      rintro p q ⟨g, x, y, rfl, rfl⟩
      dsimp only
      rw [sx, sy]
      simp only [map_mul]
      ac_rfl)
  let h : G → Q := fun a => m (a • x₀) y₀
  have hp (a b : G) : h (a*b) = m (a • x₀) (b • y₀) := by
    change m ((a*b) • x₀) y₀ = _
    rw [R, mul_smul, R]
  have hf (a : G) : F (h a) = Abelianization.of a := by
    change Abelianization.of (ex.symm (a • x₀) * ey.symm y₀) = _
    have hy1 : ey.symm y₀ = 1 := by simpa only [one_smul] using cy 1
    rw [cx, hy1, mul_one]
  have hs : Function.Surjective h := by
    intro q
    refine Quot.inductionOn q ?_
    rintro ⟨x,y⟩
    obtain ⟨a, rfl⟩ := ex.surjective x
    obtain ⟨b, rfl⟩ := ey.surjective y
    exact ⟨a*b, hp a b⟩
  have swap (a b c : G) : h (a*b*c) = h (b*a*c) := by
    calc
      h (a*b*c) = m ((a*b) • x₀) (c • y₀) := hp (a*b) c
      _ = m (b • x₀) ((a*c) • y₀) := by rw [mul_smul, R, mul_smul]
      _ = h (b*a*c) := by rw [mul_assoc, hp]
  let N : Subgroup G := {
    carrier := {a | ∀ c : G, h (a*c) = h c}
    one_mem' := by simp
    mul_mem' := by
      intro a b ha hb c
      change h ((a*b)*c) = h c
      rw [mul_assoc]
      exact (ha (b*c)).trans (hb c)
    inv_mem' := by
      intro a ha c
      have he := ha (a⁻¹*c)
      simpa only [← mul_assoc, mul_inv_cancel, one_mul] using he.symm }
  have hN : commutator G ≤ N := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a,b,rfl⟩ c
    change h ((a*b*a⁻¹*b⁻¹)*c) = h c
    simp only [mul_assoc]
    rw [← mul_assoc a b, swap a b]
    simp only [mul_assoc, mul_inv_cancel_left]
  have hi : Function.Injective F := by
    intro q q' he
    obtain ⟨a,rfl⟩ := hs q
    obtain ⟨b,rfl⟩ := hs q'
    rw [hf, hf] at he
    have hm : a / b ∈ N := hN (QuotientGroup.eq_iff_div_mem.mp he)
    have hh := hm b
    simpa only [div_eq_mul_inv, mul_assoc, inv_mul_cancel, mul_one] using hh
  have fs : Function.Surjective F := by
    intro z
    obtain ⟨a,rfl⟩ := of_surj G z
    exact ⟨h a, hf a⟩
  let e := Equiv.ofBijective F ⟨hi,fs⟩
  let act (g : G) (q : Q) := e.symm (Abelianization.of g * e q)
  have ha (g : G) (x : X) (y : Y) : act g (m x y) = m (g • x) y := by
    apply e.injective
    simp only [act, Equiv.apply_symm_apply]
    change Abelianization.of g * Abelianization.of (ex.symm x * ey.symm y) =
      Abelianization.of (ex.symm (g • x) * ey.symm y)
    rw [sx]
    simp only [map_mul, mul_assoc]
  have huni : (∀ q q' : Q, ∃! g : G, act g q = q') ↔ ∀ a b : G, a*b = b*a := by
    rw [comm_iff_inj]
    constructor
    · intro hu a b hab
      obtain ⟨c, _, hc⟩ := hu (e.symm 1) (act b (e.symm 1))
      exact (hc a (by simp only [act, hab])).trans (hc b rfl).symm
    · intro inj q q'
      obtain ⟨g,hg⟩ := of_surj G (e q' / e q)
      have eqg : act g q = q' := by
        apply e.injective
        simp [act, hg, div_mul_cancel₀]
      refine ⟨g,eqg,fun k hk => inj ?_⟩
      have hh := congrArg e (hk.trans eqg.symm)
      simp only [act, Equiv.apply_symm_apply] at hh
      exact mul_right_cancel hh
  refine ⟨⟨e⟩, ⟨act, ha, huni⟩, ?_⟩
  intro hfin
  constructor
  · rintro ⟨inst, ht⟩
    letI := inst
    obtain ⟨q⟩ := ht.1
    let eq := Equiv.ofBijective _ (orbit_bij ht q)
    exact (comm_iff_inj G).mpr ((Nat.bijective_iff_surjective_and_card _).mpr
      ⟨of_surj G, Nat.card_congr (eq.trans e)⟩).1
  · intro hc
    let inst : MulAction G Q := {
      smul := act
      one_smul := by intro q; change act 1 q = q; simp [act]
      mul_smul := by
        intro a b q
        change act (a*b) q = act a (act b q)
        simp [act, map_mul, mul_assoc] }
    exact ⟨inst, ⟨⟨h 1⟩, huni.mpr hc⟩⟩
