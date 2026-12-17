import OMAStatements.S_mo_221519
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

open OMA.S_mo_221519

namespace OMA.P_mo_221519

universe u

theorem comm_central {E : Type*} [Group E] (x y z w : E) (hz : ∀ e, z * e = e * z)
    (hw : ∀ e, w * e = e * w) :
    (x * z) * (y * w) * (x * z)⁻¹ * (y * w)⁻¹ = x * y * x⁻¹ * y⁻¹ := by
  have e1 : (x * z) * (y * w) * (x * z)⁻¹ * (y * w)⁻¹
      = x * (z * (y * w * z⁻¹)) * x⁻¹ * w⁻¹ * y⁻¹ := by group
  rw [e1, hz (y * w * z⁻¹)]
  have e2 : x * (y * w * z⁻¹ * z) * x⁻¹ * w⁻¹ * y⁻¹ = x * y * (w * x⁻¹) * w⁻¹ * y⁻¹ := by group
  rw [e2, hw x⁻¹]
  group

theorem part1 {A E G : Type*} [CommGroup A] [Group E] [Group G]
    (ι : A →* E) (π : E →* G) (h : IsCentralExt ι π) (g t : G) (hgt : g * t = t * g) :
    (∀ eg₁ eg₂ et₁ et₂ : E,
        π eg₁ = g → π eg₂ = g → π et₁ = t → π et₂ = t →
        eg₁ * et₁ * eg₁⁻¹ * et₁⁻¹ = eg₂ * et₂ * eg₂⁻¹ * et₂⁻¹) ∧
      (∀ eg et : E, π eg = g → π et = t → eg * et ≠ et * eg →
        ¬ ∃ s : G →* E, ∀ x : G, π (s x) = x) := by
  obtain ⟨_, _, hker, hcent⟩ := h
  have key : ∀ e₁ e₂ : E, π e₁ = π e₂ → ∃ a : A, e₂ = e₁ * ι a := by
    intro e₁ e₂ he
    obtain ⟨a, ha⟩ := (hker (e₁⁻¹ * e₂)).1 (by rw [map_mul, map_inv, he, inv_mul_cancel])
    exact ⟨a, by rw [ha]; group⟩
  have indep : ∀ eg₁ eg₂ et₁ et₂ : E,
        π eg₁ = g → π eg₂ = g → π et₁ = t → π et₂ = t →
        eg₁ * et₁ * eg₁⁻¹ * et₁⁻¹ = eg₂ * et₂ * eg₂⁻¹ * et₂⁻¹ := by
    intro eg₁ eg₂ et₁ et₂ h1 h2 h3 h4
    obtain ⟨a, rfl⟩ := key eg₁ eg₂ (h1.trans h2.symm)
    obtain ⟨b, rfl⟩ := key et₁ et₂ (h3.trans h4.symm)
    exact (comm_central eg₁ et₁ (ι a) (ι b) (hcent a) (hcent b)).symm
  refine ⟨indep, ?_⟩
  rintro eg et hg ht hne ⟨s, hs⟩
  apply hne
  have hsc : s g * s t = s t * s g := by rw [← map_mul, ← map_mul, hgt]
  have hc : s g * s t * (s g)⁻¹ * (s t)⁻¹ = 1 := by rw [hsc]; group
  have := indep eg (s g) et (s t) hg (hs g) ht (hs t)
  rw [hc] at this
  calc eg * et = (eg * et * eg⁻¹ * et⁻¹) * (et * eg) := by group
    _ = et * eg := by rw [this, one_mul]

theorem part2 {A E G X : Type*} [CommGroup A] [Group E] [Group G]
    (ι : A →* E) (π : E →* G)
    (gAct : G → X → X) (eAct : E → X × A → X × A)
    (hc : IsCentralExt ι π) (ha : IsLineBundleAction ι π gAct eAct)
    (x₀ : X) (g t : G) (et : E) (χ₀ χ₁ : A)
    (hgt : g * t = t * g) (hfix : gAct t x₀ = x₀) (het : π et = t)
    (h0 : (eAct et (x₀, 1)).2 = χ₀) (h1 : (eAct et (gAct g x₀, 1)).2 = χ₁)
    (hne : χ₀ ≠ χ₁) :
    (∀ eg et' : E, π eg = g → π et' = t →
      eg * et' * eg⁻¹ * et'⁻¹ = ι (χ₀ * χ₁⁻¹)) ∧
    ¬ ∃ s : G →* E, ∀ x : G, π (s x) = x := by
  have P1 := part1 ι π hc g t hgt
  obtain ⟨hinj, hsurj, hker, hcent⟩ := hc
  obtain ⟨hg1, hgmul, he1, hemul, hfst, hsnd, hι⟩ := ha
  have main1 : ∀ eg : E, π eg = g → eg * et * eg⁻¹ * et⁻¹ = ι (χ₀ * χ₁⁻¹) := by
    intro eg hg
    obtain ⟨α, hα⟩ := (hker (eg * et * eg⁻¹ * et⁻¹)).1 (by
      simp only [map_mul, map_inv, hg, het]; rw [hgt]; group)
    have hrel : eg * et = ι α * (et * eg) := by rw [hα]; group
    have hp : eAct et (x₀, 1) = (x₀, χ₀) := Prod.ext (by rw [hfst, het, hfix]) h0
    obtain ⟨β, hβ⟩ : ∃ β, (eAct eg (x₀, 1)).2 = β := ⟨_, rfl⟩
    have hq : eAct eg (x₀, 1) = (gAct g x₀, β) := Prod.ext (by rw [hfst, hg]) hβ
    have L : (eAct (eg * et) (x₀, 1)).2 = β * χ₀ := by
      rw [hemul, hp]
      have := hsnd eg x₀ 1 χ₀
      rw [one_mul] at this
      rw [this, hβ]
    have hr1 : eAct et (gAct g x₀, β) = (gAct g x₀, χ₁ * β) := by
      apply Prod.ext
      · rw [hfst, het, ← hgmul, ← hgt, hgmul, hfix]
      · have := hsnd et (gAct g x₀) 1 β
        rw [one_mul] at this
        rw [this, h1]
    have R : (eAct (ι α * (et * eg)) (x₀, 1)).2 = α * (χ₁ * β) := by
      rw [hemul, hemul, hq, hr1, hι]
    rw [hrel, R] at L
    have hαv : α = χ₀ * χ₁⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]
      calc α * χ₁ = α * (χ₁ * β) * β⁻¹ := by group
        _ = β * χ₀ * β⁻¹ := by rw [L]
        _ = χ₀ := by rw [mul_comm β, mul_inv_cancel_right]
    rw [← hα, hαv]
  have hall : ∀ eg et' : E, π eg = g → π et' = t →
      eg * et' * eg⁻¹ * et'⁻¹ = ι (χ₀ * χ₁⁻¹) := by
    intro eg et' hg ht'
    rw [← P1.1 eg eg et et' hg hg het ht']
    exact main1 eg hg
  refine ⟨hall, ?_⟩
  obtain ⟨eg, hg⟩ := hsurj g
  apply P1.2 eg et hg het
  intro hcomm
  apply hne
  have h2 : ι (χ₀ * χ₁⁻¹) = ι 1 := by
    rw [← hall eg et hg het, map_one, hcomm]; group
  exact mul_inv_eq_one.1 (hinj h2)

structure HE {A : Type u} (c : A) : Type u where
  m : ℤ
  k : ℤ
  a : A

structure HG (A : Type u) : Type u where
  m : ℤ
  k : ℤ

section
variable {A : Type u} [CommGroup A] {c : A}

theorem HE.ext' {x y : HE c} (h1 : x.m = y.m) (h2 : x.k = y.k) (h3 : x.a = y.a) : x = y := by
  cases x; cases y; cases h1; cases h2; cases h3; rfl

theorem HG.ext' {x y : HG A} (h1 : x.m = y.m) (h2 : x.k = y.k) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

instance : Mul (HE c) := ⟨fun x y => ⟨x.m + y.m, x.k + y.k, x.a * y.a * c ^ (-2 * y.m * x.k)⟩⟩
instance : One (HE c) := ⟨⟨0, 0, 1⟩⟩
instance : Inv (HE c) := ⟨fun x => ⟨-x.m, -x.k, x.a⁻¹ * c ^ (-2 * x.m * x.k)⟩⟩

@[simp] theorem HE.mul_m (x y : HE c) : (x * y).m = x.m + y.m := rfl
@[simp] theorem HE.mul_k (x y : HE c) : (x * y).k = x.k + y.k := rfl
@[simp] theorem HE.mul_a (x y : HE c) : (x * y).a = x.a * y.a * c ^ (-2 * y.m * x.k) := rfl
@[simp] theorem HE.one_m : (1 : HE c).m = 0 := rfl
@[simp] theorem HE.one_k : (1 : HE c).k = 0 := rfl
@[simp] theorem HE.one_a : (1 : HE c).a = 1 := rfl
@[simp] theorem HE.inv_m (x : HE c) : (x⁻¹).m = -x.m := rfl
@[simp] theorem HE.inv_k (x : HE c) : (x⁻¹).k = -x.k := rfl
@[simp] theorem HE.inv_a (x : HE c) : (x⁻¹).a = x.a⁻¹ * c ^ (-2 * x.m * x.k) := rfl

instance : Group (HE c) where
  mul_assoc x y z := by
    apply HE.ext'
    · simp only [HE.mul_m]; ring
    · simp only [HE.mul_k]; ring
    · simp only [HE.mul_a, HE.mul_m, HE.mul_k]
      have he : -2 * (y.m + z.m) * x.k = -2 * y.m * x.k + -2 * z.m * x.k := by ring
      have he2 : -2 * z.m * (x.k + y.k) = -2 * z.m * x.k + -2 * z.m * y.k := by ring
      rw [he, he2, zpow_add, zpow_add]
      ac_rfl
  one_mul x := by
    apply HE.ext' <;> simp
  mul_one x := by
    apply HE.ext' <;> simp
  inv_mul_cancel x := by
    apply HE.ext'
    · simp
    · simp
    · simp only [HE.mul_a, HE.inv_a, HE.inv_k, HE.one_a]
      have he : -2 * x.m * -x.k = -(-2 * x.m * x.k) := by ring
      rw [he, zpow_neg]
      calc x.a⁻¹ * c ^ (-2 * x.m * x.k) * x.a * (c ^ (-2 * x.m * x.k))⁻¹
          = (x.a⁻¹ * x.a) * (c ^ (-2 * x.m * x.k) * (c ^ (-2 * x.m * x.k))⁻¹) := by ac_rfl
        _ = 1 := by rw [inv_mul_cancel, mul_inv_cancel, one_mul]

instance : Mul (HG A) := ⟨fun x y => ⟨x.m + y.m, x.k + y.k⟩⟩
instance : One (HG A) := ⟨⟨0, 0⟩⟩
instance : Inv (HG A) := ⟨fun x => ⟨-x.m, -x.k⟩⟩

@[simp] theorem HG.mul_m (x y : HG A) : (x * y).m = x.m + y.m := rfl
@[simp] theorem HG.mul_k (x y : HG A) : (x * y).k = x.k + y.k := rfl
@[simp] theorem HG.one_m : (1 : HG A).m = 0 := rfl
@[simp] theorem HG.one_k : (1 : HG A).k = 0 := rfl
@[simp] theorem HG.inv_m (x : HG A) : (x⁻¹).m = -x.m := rfl
@[simp] theorem HG.inv_k (x : HG A) : (x⁻¹).k = -x.k := rfl

instance : Group (HG A) where
  mul_assoc x y z := by apply HG.ext' <;> simp <;> ring
  one_mul x := by apply HG.ext' <;> simp
  mul_one x := by apply HG.ext' <;> simp
  inv_mul_cancel x := by apply HG.ext' <;> simp

def ιH (c : A) : A →* HE c where
  toFun a := ⟨0, 0, a⟩
  map_one' := rfl
  map_mul' a b := by apply HE.ext' <;> simp

def πH (c : A) : HE c →* HG A where
  toFun x := ⟨x.m, x.k⟩
  map_one' := rfl
  map_mul' x y := rfl

def gActH : HG A → ℤ → ℤ := fun g n => n + g.m

def eActH (c : A) : HE c → ℤ × A → ℤ × A :=
  fun e p => (p.1 + e.m, e.a * c ^ (-2 * p.1 * e.k) * p.2)

end

theorem part3 {A : Type u} [CommGroup A] (c : A) (hc : c * c ≠ 1) :
    ∃ (G E : Type u) (_ : Group G) (_ : Group E)
        (ι : A →* E) (π : E →* G)
        (gAct : G → ℤ → ℤ) (eAct : E → ℤ × A → ℤ × A)
        (g_loop t_const : G),
        IsCentralExt ι π ∧
        IsLineBundleAction ι π gAct eAct ∧
        g_loop * t_const = t_const * g_loop ∧
        (∀ n : ℤ, gAct g_loop n = n + 1) ∧
        (∀ n : ℤ, gAct t_const n = n) ∧
        (∃ et : E, π et = t_const ∧ ∀ n : ℤ, (eAct et (n, 1)).2 = c ^ (-2 * n)) ∧
        ¬ ∃ s : G →* E, ∀ x : G, π (s x) = x := by
  have hcent : IsCentralExt (ιH c) (πH c) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b h
      exact congrArg HE.a h
    · intro g
      exact ⟨⟨g.m, g.k, 1⟩, rfl⟩
    · intro e
      constructor
      · intro h
        have h1 : e.m = 0 := congrArg HG.m h
        have h2 : e.k = 0 := congrArg HG.k h
        exact ⟨e.a, by apply HE.ext' <;> simp [ιH, h1, h2]⟩
      · rintro ⟨a, rfl⟩
        rfl
    · intro a e
      apply HE.ext'
      · simp [ιH]
      · simp [ιH]
      · simp [ιH, mul_comm]
  have hact : IsLineBundleAction (ιH c) (πH c) gActH (eActH c) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; simp [gActH]
    · intro g₁ g₂ x; simp only [gActH, HG.mul_m]; ring
    · intro p; ext <;> simp [eActH]
    · intro e₁ e₂ p
      ext
      · simp only [eActH, HE.mul_m]; ring
      · simp only [eActH, HE.mul_a, HE.mul_k]
        have he : -2 * (p.1 + e₂.m) * e₁.k = -2 * e₂.m * e₁.k + -2 * p.1 * e₁.k := by ring
        have he2 : -2 * p.1 * (e₁.k + e₂.k) = -2 * p.1 * e₁.k + -2 * p.1 * e₂.k := by ring
        rw [he, he2, zpow_add, zpow_add]
        ac_rfl
    · intro e x a; rfl
    · intro e x a₁ a₂; simp only [eActH, mul_assoc]
    · intro c' x a; simp [eActH, ιH]
  let gl : HG A := ⟨1, 0⟩
  let tc : HG A := ⟨0, 1⟩
  let et : HE c := ⟨0, 1, 1⟩
  have hgt : gl * tc = tc * gl := by apply HG.ext' <;> simp [gl, tc]
  have hfix : gActH tc (0 : ℤ) = 0 := by simp [gActH, tc]
  have hpt : πH c et = tc := rfl
  have hchar : ∀ n : ℤ, (eActH c et (n, 1)).2 = c ^ (-2 * n) := by
    intro n; simp [eActH, et]
  have hne : (1 : A) ≠ c ^ (-2 : ℤ) := by
    intro h
    apply hc
    rw [zpow_neg, eq_comm, inv_eq_one, zpow_two] at h
    exact h
  have h0 : (eActH c et ((0 : ℤ), 1)).2 = 1 := by simp [eActH, et]
  have h1 : (eActH c et (gActH gl (0 : ℤ), 1)).2 = c ^ (-2 : ℤ) := by
    simp [eActH, et, gActH, gl]
  have P2 := part2 (ιH c) (πH c) gActH (eActH c) hcent hact (0 : ℤ) gl tc et 1 (c ^ (-2 : ℤ))
    hgt hfix hpt h0 h1 hne
  refine ⟨HG A, HE c, inferInstance, inferInstance, ιH c, πH c, gActH, eActH c, gl, tc,
    hcent, hact, hgt, ?_, ?_, ⟨et, hpt, hchar⟩, P2.2⟩
  · intro n; rfl
  · intro n; simp [gActH, tc]

end OMA.P_mo_221519

theorem OMA.solution : type_of% @OMA.S_mo_221519.main := by
  exact ⟨fun ι π h g t hgt => OMA.P_mo_221519.part1 ι π h g t hgt,
    fun ι π gAct eAct hc ha x₀ g t et χ₀ χ₁ hgt hfix het h0 h1 hne =>
      OMA.P_mo_221519.part2 ι π gAct eAct hc ha x₀ g t et χ₀ χ₁ hgt hfix het h0 h1 hne,
    fun c hc => OMA.P_mo_221519.part3 c hc⟩
