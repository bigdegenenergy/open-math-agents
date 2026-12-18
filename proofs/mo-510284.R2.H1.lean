import OMAReductions.R_mo_510284_R2

/- Credit: @bigdegenenergy -/

open OMA.S_mo_510284

namespace PistolProof

private def pistol : Finset Cell := {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)}

private lemma connected : IsPolyomino pistol := by
  let C := {c : Cell // c ∈ pistol}
  let adj : C → C → Prop := fun u v =>
    (u.val.1 - v.val.1).natAbs + (u.val.2 - v.val.2).natAbs = 1
  let root : C := ⟨(0, 0), by decide⟩
  let u₁ : C := ⟨(0, 1), by decide⟩
  let u₂ : C := ⟨(0, 2), by decide⟩
  let u₃ : C := ⟨(0, 3), by decide⟩
  let v₀ : C := ⟨(1, 0), by decide⟩
  let v₁ : C := ⟨(1, 1), by decide⟩
  let both : C → Prop := fun u =>
    Relation.ReflTransGen adj root u ∧ Relation.ReflTransGen adj u root
  have extend {u v : C} (hu : both u) (e : adj u v) (e' : adj v u) : both v :=
    ⟨hu.1.trans (Relation.ReflTransGen.single e), (Relation.ReflTransGen.single e').trans hu.2⟩
  have hroot : both root := ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  have hu₁ : both u₁ := extend hroot (by rfl) (by rfl)
  have hu₂ : both u₂ := extend hu₁ (by rfl) (by rfl)
  have hu₃ : both u₃ := extend hu₂ (by rfl) (by rfl)
  have hv₀ : both v₀ := extend hroot (by rfl) (by rfl)
  have hv₁ : both v₁ := extend hv₀ (by rfl) (by rfl)
  have hboth (u : C) : both u := by
    obtain ⟨c, hc⟩ := u
    change c ∈ pistol at hc
    simp only [pistol, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hroot, hu₁, hu₂, hu₃, hv₀, hv₁]
  exact ⟨⟨root.val, root.property⟩, fun u v => (hboth u).2.trans (hboth v).1⟩

private lemma twoCopies (s : ℕ × ℕ) (t : Cell)
    (cover : ({pistol, pistol.image (place false true true t)} : Finset (Finset Cell)).biUnion id = rectangle s)
    (sep : Disjoint pistol (pistol.image (place false true true t))) :
    Tiles pistol (rectangle s) := by
  let q := pistol.image (place false true true t)
  refine ⟨{pistol, q}, cover, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact sep
    · exact sep.symm
    · exact (hab rfl).elim
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · refine ⟨false, false, false, (0, 0), ?_⟩
      decide
    · exact ⟨false, true, true, t, rfl⟩

private lemma coords {c : Cell} {s : ℕ × ℕ} (hc : c ∈ rectangle s) :
    0 ≤ c.1 ∧ c.1 < (s.1 : ℤ) ∧ 0 ≤ c.2 ∧ c.2 < (s.2 : ℤ) := by
  unfold rectangle at hc
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hc
  simp only [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range] at hxy
  change 0 ≤ (x : ℤ) ∧ (x : ℤ) < (s.1 : ℤ) ∧ 0 ≤ (y : ℤ) ∧ (y : ℤ) < (s.2 : ℤ)
  exact ⟨by omega, by exact_mod_cast hxy.1, by omega, by exact_mod_cast hxy.2⟩

private lemma bounds {w h : ℕ} (hw : 0 < w) (hwh : w ≤ h)
    (ht : Tiles pistol (rectangle (w, h))) : 2 ≤ w ∧ 4 ≤ h := by
  obtain ⟨pieces, hc, _, hp⟩ := ht
  have origin : ((0, 0) : Cell) ∈ rectangle (w, h) := by
    unfold rectangle
    apply Finset.mem_image.mpr
    exact ⟨(0, 0), by simpa using And.intro hw (show 0 < h by omega), rfl⟩
  rw [← hc] at origin
  obtain ⟨q, hq, _⟩ := Finset.mem_biUnion.mp origin
  obtain ⟨sw, fx, fy, t, rfl⟩ := hp q hq
  have inc : pistol.image (place sw fx fy t) ⊆ rectangle (w, h) := by
    intro c hc'
    rw [← hc]
    exact Finset.mem_biUnion.mpr ⟨_, hq, hc'⟩
  have hu := coords (inc (Finset.mem_image_of_mem _ (show ((1, 0) : Cell) ∈ pistol by decide)))
  have hv := coords (inc (Finset.mem_image_of_mem _ (show ((0, 3) : Cell) ∈ pistol by decide)))
  cases sw <;> cases fx <;> cases fy <;> simp [place] at hu hv <;> omega

private lemma placeInj (sw fx fy : Bool) (t : Cell) :
    Function.Injective (place sw fx fy t) := by
  intro a b hab
  have hx := congrArg Prod.fst hab
  have hy := congrArg Prod.snd hab
  apply Prod.ext
  all_goals
    cases sw <;> cases fx <;> cases fy <;> simp [place] at hx hy <;> omega

private lemma area {w h : ℕ} (ht : Tiles pistol (rectangle (w, h))) : 6 ∣ w * h := by
  obtain ⟨pieces, hc, hd, hp⟩ := ht
  have hpair : (pieces : Set (Finset Cell)).PairwiseDisjoint id := fun _ ha _ hb hab =>
    hd _ ha _ hb hab
  have hcount : 6 ∣ (rectangle (w, h)).card := by
    rw [← hc, Finset.card_biUnion hpair]
    apply Finset.dvd_sum
    intro a ha
    obtain ⟨sw, fx, fy, t, rfl⟩ := hp a ha
    rw [id_eq, Finset.card_image_of_injective _ (placeInj sw fx fy t)]
    decide
  unfold rectangle at hcount
  rw [Finset.card_image_of_injective, Finset.product_eq_sprod, Finset.card_product,
    Finset.card_range, Finset.card_range] at hcount
  · exact hcount
  · intro a b hab
    apply Prod.ext
    · have hx : (a.1 : ℤ) = (b.1 : ℤ) := congrArg Prod.fst hab
      exact_mod_cast hx
    · have hy : (a.2 : ℤ) = (b.2 : ℤ) := congrArg Prod.snd hab
      exact_mod_cast hy

set_option maxRecDepth 2048 in
private lemma minFirst : Irreducible pistol (2, 6) := by
  refine ⟨by decide, by decide, twoCopies (2, 6) (1, 5) (by decide) (by decide), ?_⟩
  rintro ⟨w, h⟩ hw hwh hW hH hne ht
  change w ≤ 2 at hW
  change h ≤ 6 at hH
  obtain ⟨hw', hh'⟩ := bounds hw hwh ht
  have hA := area ht
  interval_cases w <;> interval_cases h <;> norm_num at hA <;> exact hne rfl

set_option maxRecDepth 2048 in
private lemma minSecond : Irreducible pistol (3, 4) := by
  refine ⟨by decide, by decide, twoCopies (3, 4) (2, 3) (by decide) (by decide), ?_⟩
  rintro ⟨w, h⟩ hw hwh hW hH hne ht
  change w ≤ 3 at hW
  change h ≤ 4 at hH
  obtain ⟨hw', hh'⟩ := bounds hw hwh ht
  have hA := area ht
  interval_cases w <;> interval_cases h <;> norm_num at hA <;> exact hne rfl

end PistolProof

theorem OMA.solution : OMA.R_mo_510284_R2.H1 :=
  ⟨PistolProof.connected, PistolProof.minFirst, PistolProof.minSecond⟩
