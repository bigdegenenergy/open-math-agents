import OMAStatements.S_mo_179424

open OMA.S_mo_179424

theorem OMA.solution : type_of% @OMA.S_mo_179424.main := by
  intro p hp
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let f : ℕ → ℕ × ℕ := fun x => (x, x ^ 2 % p)
  have hinj : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have hmem {a : ℕ × ℕ} (ha : a ∈ points p) : ∃ x < p, f x = a := by
    simpa only [points, Finset.mem_image, Finset.mem_range] using ha
  refine ⟨?_, ?_, ?_⟩
  · change ((Finset.range p).image f).card = p
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := hmem ha
    exact ⟨hx, Nat.mod_lt _ hp.pos⟩
  · intro a ha b hb c hc hab hbc hca
    obtain ⟨x, hx, rfl⟩ := hmem ha
    obtain ⟨y, hy, rfl⟩ := hmem hb
    obtain ⟨z, hz, rfl⟩ := hmem hc
    intro h
    change (x : ℤ) * (((y ^ 2 % p : ℕ) : ℤ) - ((z ^ 2 % p : ℕ) : ℤ)) +
      (y : ℤ) * (((z ^ 2 % p : ℕ) : ℤ) - ((x ^ 2 % p : ℕ) : ℤ)) +
      (z : ℤ) * (((x ^ 2 % p : ℕ) : ℤ) - ((y ^ 2 % p : ℕ) : ℤ)) = 0 at h
    have hmod : (x : ZMod p) * ((y : ZMod p)^2 - (z : ZMod p)^2) +
        (y : ZMod p) * ((z : ZMod p)^2 - (x : ZMod p)^2) +
        (z : ZMod p) * ((x : ZMod p)^2 - (y : ZMod p)^2) = 0 := by
      simpa only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast,
        Int.cast_zero, ZMod.natCast_mod, Nat.cast_pow] using
        (congrArg (fun n : ℤ => (n : ZMod p)) h)
    have hne {u v : ℕ} (hu : u < p) (hv : v < p) (huv : f u ≠ f v) :
        (u : ZMod p) - (v : ZMod p) ≠ 0 := by
      intro he
      have hval := congrArg ZMod.val (sub_eq_zero.mp he)
      rw [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv] at hval
      exact huv (congrArg f hval)
    have hprod : ((x : ZMod p) - y) * ((y : ZMod p) - z) *
        ((z : ZMod p) - x) = 0 := by
      rw [← hmod]
      ring
    exact (mul_ne_zero (mul_ne_zero (hne hx hy hab) (hne hy hz hbc))
      (hne hz hx hca)) hprod
