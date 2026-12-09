import OMAStatements.S_mo_252506

open OMA.S_mo_252506
open Set Filter Topology
open scoped Pointwise

namespace OMA.P_mo_252506

def G := ℝ × ℝ × ℝ

def pack (a b c : ℝ) : G := (a,b,c)

def a (g : G) : ℝ := (show ℝ × ℝ × ℝ from g).1
def b (g : G) : ℝ := (show ℝ × ℝ × ℝ from g).2.1
def c (g : G) : ℝ := (show ℝ × ℝ × ℝ from g).2.2

noncomputable instance : Group G where
  one := pack 0 0 0
  mul x y := pack (a x + a y + c x * b y) (b x + b y) (c x + c y)
  inv x := pack (-a x + c x * b x) (-b x) (-c x)
  mul_assoc x y z := by
    change (pack _ _ _ : ℝ × ℝ × ℝ) = pack _ _ _
    apply Prod.ext
    · change (a x + a y + c x * b y) + a z + (c x + c y) * b z =
        a x + (a y + a z + c y * b z) + c x * (b y + b z)
      ring
    · apply Prod.ext <;> change _ + _ + _ = _ + (_ + _) <;> ring
  one_mul x := by
    change (pack (0 + a x + 0 * b x) (0 + b x) (0 + c x) : ℝ × ℝ × ℝ) = x
    simp [pack, a, b, c] <;> rfl
  mul_one x := by
    change (pack (a x + 0 + c x * 0) (b x + 0) (c x + 0) : ℝ × ℝ × ℝ) = x
    simp [pack, a, b, c] <;> rfl
  inv_mul_cancel x := by
    change pack (-a x + c x * b x + a x + -c x * b x) (-b x + b x) (-c x + c x) = pack 0 0 0
    have h : -a x + c x * b x + a x + -c x * b x = 0 := by ring
    rw [h, neg_add_cancel, neg_add_cancel]

instance : TopologicalSpace G := inferInstanceAs (TopologicalSpace (ℝ × ℝ × ℝ))
instance : LocallyCompactSpace G := inferInstanceAs (LocallyCompactSpace (ℝ × ℝ × ℝ))
instance : T2Space G := inferInstanceAs (T2Space (ℝ × ℝ × ℝ))

instance : IsTopologicalGroup G where
  continuous_mul := by
    change Continuous (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      (p.1.1 + p.2.1 + p.1.2.2 * p.2.2.1, p.1.2.1 + p.2.2.1, p.1.2.2 + p.2.2.2))
    fun_prop
  continuous_inv := by
    change Continuous (fun p : ℝ × ℝ × ℝ =>
      (-p.1 + p.2.2 * p.2.1, -p.2.1, -p.2.2))
    fun_prop

def H : Subgroup G where
  carrier := {x | a x = 0 ∧ b x = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := by
    intro x y hx hy
    change a x = 0 ∧ b x = 0 at hx
    change a y = 0 ∧ b y = 0 at hy
    change (a x + a y + c x * b y = 0) ∧ (b x + b y = 0)
    simp [hx.1, hx.2, hy.1, hy.2]
  inv_mem' := by
    intro x hx
    change a x = 0 ∧ b x = 0 at hx
    change -a x + c x * b x = 0 ∧ -b x = 0
    simp [hx.1, hx.2]

lemma rel (x y : G) : (QuotientGroup.mk x : G ⧸ H) = QuotientGroup.mk y ↔ a x = a y ∧ b x = b y := by
  rw [QuotientGroup.eq]
  change (-a x + c x * b x + a y + -c x * b y = 0 ∧ -b x + b y = 0) ↔ _
  constructor
  · rintro ⟨h₁,h₂⟩
    have h : b x = b y := by linarith
    rw [h] at h₁
    exact ⟨by linarith, h⟩
  · rintro ⟨h₁,h₂⟩
    rw [h₁,h₂]
    constructor <;> ring

noncomputable def A : G ⧸ H → ℝ := Quotient.lift a (fun x y h => (rel x y |>.mp (Quotient.sound h)).1)
noncomputable def B : G ⧸ H → ℝ := Quotient.lift b (fun x y h => (rel x y |>.mp (Quotient.sound h)).2)

lemma contA : Continuous A := by
  rw [(QuotientGroup.isQuotientMap_mk H).continuous_iff]
  change Continuous (fun x : ℝ × ℝ × ℝ => x.1)
  fun_prop

lemma contB : Continuous B := by
  rw [(QuotientGroup.isQuotientMap_mk H).continuous_iff]
  change Continuous (fun x : ℝ × ℝ × ℝ => x.2.1)
  fun_prop

lemma distal : IsCodistal H := by
  intro x y hxy z hz
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective y
  have hb := closure_minimal (t := {p : (G ⧸ H) × (G ⧸ H) | B p.1 - B p.2 = b x - b y})
    (by rintro _ ⟨g,rfl⟩; change b g + b x - (b g + b y) = b x - b y; ring)
    (isClosed_eq (contB.comp continuous_fst |>.sub (contB.comp continuous_snd)) continuous_const) hz
  change B z - B z = b x - b y at hb
  have hby : b x = b y := by linarith
  have ha := closure_minimal (t := {p : (G ⧸ H) × (G ⧸ H) | A p.1 - A p.2 = a x - a y})
    (by rintro _ ⟨g,rfl⟩; change a g + a x + c g * b x - (a g + a y + c g * b y) = a x - a y; rw [hby]; ring)
    (isClosed_eq (contA.comp continuous_fst |>.sub (contA.comp continuous_snd)) continuous_const) hz
  change A z - A z = a x - a y at ha
  exact hxy ((rel x y).2 ⟨by linarith, hby⟩)

lemma notSmall : ¬ HasSmallInvariantNhds H := by
  intro hs
  have hn : {q : G ⧸ H | A q < 1} ∈ 𝓝 (QuotientGroup.mk (1 : G) : G ⧸ H) :=
    (isOpen_lt contA continuous_const).mem_nhds (by change (0 : ℝ) < 1; norm_num)
  obtain ⟨U,hU,hsub⟩ := hs.mem_iff.mp hn
  have ht : Continuous (fun t : ℝ => pack 0 t 0) := by
    change Continuous (fun t : ℝ => ((0 : ℝ),t,(0 : ℝ)))
    fun_prop
  have hpre : (fun t : ℝ => pack 0 t 0) ⁻¹' U ∈ 𝓝 (0 : ℝ) := ht.continuousAt.preimage_mem_nhds hU
  obtain ⟨l,r,hlr,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hpre
  have hr0 : 0 < r := hlr.2
  have htpos : 0 < r / 2 := by linarith
  have hu : pack 0 (r / 2) 0 ∈ U := hr ⟨by linarith [hlr.1], by linarith⟩
  have hh : pack 0 0 (2 / (r / 2)) ∈ H := ⟨rfl,rfl⟩
  have hm := hsub (show (QuotientGroup.mk (pack 0 0 (2 / (r / 2)) * pack 0 (r / 2) 0 * 1) : G ⧸ H) ∈
      QuotientGroup.mk '' ((H : Set G) * U * (H : Set G)) from
    ⟨_, mul_mem_mul (mul_mem_mul hh hu) H.one_mem, rfl⟩)
  change (0 + 0 + 2 / (r / 2) * (r / 2)) + 0 + (2 / (r / 2) + 0) * 0 < 1 at hm
  simp only [add_zero, zero_add, mul_zero] at hm
  rw [div_mul_cancel₀ _ (ne_of_gt htpos)] at hm
  norm_num at hm

end OMA.P_mo_252506

open OMA.P_mo_252506

theorem OMA.solution : type_of% @OMA.S_mo_252506.main := by
  refine ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, H, ?_, distal, notSmall⟩
  exact (isClosed_eq (continuous_fst : Continuous (fun x : ℝ × ℝ × ℝ => x.1)) continuous_const).inter
    (isClosed_eq (continuous_fst.comp continuous_snd : Continuous (fun x : ℝ × ℝ × ℝ => x.2.1)) continuous_const)
