import OMAStatements.S_mo_500419

open OMA.S_mo_500419
open Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_500419.main := by
  intro G _
  have hc : ∀ S : Set G, (S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      x * y⁻¹ * z ∈ S) ↔ ∃ (H : Subgroup G) (g : G), S = g • (H : Set G) := by
    intro S
    constructor
    · rintro ⟨⟨g, hg⟩, h⟩
      let H : Subgroup G :=
        { carrier := {x | g * x ∈ S}
          one_mem' := by simpa using hg
          mul_mem' := by
            intro a b ha hb
            change g * a ∈ S at ha
            change g * b ∈ S at hb
            change g * (a * b) ∈ S
            convert h (g * a) ha g hg (g * b) hb using 1 <;> group
          inv_mem' := by
            intro a ha
            change g * a ∈ S at ha
            change g * a⁻¹ ∈ S
            convert h g hg (g * a) ha g hg using 1 <;> group }
      refine ⟨H, g, ?_⟩
      ext x
      rw [Set.mem_smul_set]
      constructor
      · intro hx
        refine ⟨g⁻¹ * x, ?_, ?_⟩
        · change g * (g⁻¹ * x) ∈ S
          simpa [mul_assoc] using hx
        · change g * (g⁻¹ * x) = x
          group
      · rintro ⟨a, ha, he⟩
        change g * a ∈ S at ha
        change g * a = x at he
        rwa [← he]
    · rintro ⟨H, g, rfl⟩
      constructor
      · refine ⟨g, Set.mem_smul_set.mpr ⟨1, H.one_mem, ?_⟩⟩
        change g * 1 = g
        simp
      · intro x hx y hy z hz
        obtain ⟨a, ha, rfl⟩ := Set.mem_smul_set.mp hx
        obtain ⟨b, hb, rfl⟩ := Set.mem_smul_set.mp hy
        obtain ⟨c, hc, rfl⟩ := Set.mem_smul_set.mp hz
        refine Set.mem_smul_set.mpr ⟨a * b⁻¹ * c, H.mul_mem (H.mul_mem ha (H.inv_mem hb)) hc, ?_⟩
        change g * (a * b⁻¹ * c) = (g * a) * (g * b)⁻¹ * (g * c)
        group
  refine ⟨hc, ?_⟩
  intro S hS
  let T : Set G := {x | ∀ (H : Subgroup G) (g : G),
    S ⊆ g • (H : Set G) → x ∈ g • (H : Set G)}
  have hST : S ⊆ T := by
    intro x hx H g h
    exact h hx
  have hT : T.Nonempty ∧ ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x * y⁻¹ * z ∈ T := by
    refine ⟨hS.mono hST, ?_⟩
    intro x hx y hy z hz H g h
    exact ((hc _).mpr ⟨H, g, rfl⟩).2 x (hx H g h) y (hy H g h) z (hz H g h)
  obtain ⟨H, g, he⟩ := (hc T).mp hT
  refine ⟨H, g, he ▸ hST, ?_⟩
  intro H' g' h x hx
  have ht : x ∈ T := he.symm ▸ hx
  exact ht H' g' h
