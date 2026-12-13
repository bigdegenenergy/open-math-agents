import OMAStatements.S_mo_427128

open CategoryTheory OMA.S_mo_427128

theorem OMA.solution : type_of% @OMA.S_mo_427128.main := by
  intro C category X I₁ I₂ f₁ f₂ essential₁ essential₂ injective₁ injective₂
  letI : Mono f₁ := essential₁.1
  obtain ⟨g, hg⟩ := Injective.factors f₂ f₁
  letI : Mono g := essential₁.2 g (by rw [hg]; exact essential₂.1)
  obtain ⟨r, hr⟩ := Injective.factors (𝟙 I₁) g
  have hfr : f₂ ≫ r = f₁ := by
    rw [← hg, Category.assoc, hr, Category.comp_id]
  letI : Mono r := essential₂.2 r (by rw [hfr]; exact essential₁.1)
  have hrg : r ≫ g = 𝟙 I₂ := by
    apply (cancel_mono r).1
    rw [Category.assoc, hr, Category.comp_id, Category.id_comp]
  exact ⟨⟨g, r, hr, hrg⟩, hg⟩
