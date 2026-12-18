import OMAReductions.R_mo_507809_R2

-- Credit: @bigdegenenergy.

open OMA.S_mo_507809 (layer)

private theorem odd_factor {m e q : ℕ} (h : 2 ^ e * q = m) (hq : q % 2 = 1) :
    m.divMaxPow 2 = q := by
  have hn : m ≠ 0 := by
    rw [← h]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) (by omega)
  have hd : ¬ 2 ∣ q := by
    rw [Nat.dvd_iff_mod_eq_zero, hq]
    decide
  exact congrArg Prod.snd (Nat.maxPowDvdDiv_of_pow_mul_eq hn h hd)

private def stepInput (x w : ℕ) : ℕ :=
  if w % 2 = 0 then 3 * x + 1 else 3 * x + 3

private theorem stepInput_mem {x n : ℕ} (hx : x ∈ layer n) (w : ℕ) :
    (stepInput x w).divMaxPow 2 ∈ layer (n + 1) := by
  simp only [layer, Finset.mem_union, Finset.mem_image]
  unfold stepInput
  split
  · exact Or.inl ⟨x, hx, rfl⟩
  · exact Or.inr ⟨x, hx, rfl⟩

-- Each base-32 digit gives a branch in its low bit and a division exponent
-- in the other four bits. Read the digits from least to most significant.
private def walk : ℕ → ℕ → ℕ → Option ℕ
  | 0, x, _ => some x
  | k + 1, x, w =>
      let m := stepInput x w
      let d := 2 ^ (w % 32 / 2)
      let q := m / d
      if d * q = m ∧ q % 2 = 1 then walk k q (w / 32) else none

private theorem walk_sound (k x w n y : ℕ) (hx : x ∈ layer n)
    (hy : walk k x w = some y) : y ∈ layer (n + k) := by
  induction k generalizing x w n with
  | zero =>
      have h : x = y := Option.some.inj hy
      simpa [h] using hx
  | succ k ih =>
      simp only [walk] at hy
      split at hy
      next h =>
        have hf := odd_factor h.1 h.2
        have hq := stepInput_mem hx w
        rw [hf] at hq
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using
          ih _ _ _ hq hy
      next _ => contradiction

private def certificates : Array ℕ := #[
  0x10842108421084210842108421084, 0xc842108421084210842108421084, 0x8642108421084210842108421084, 0x10621908421084210842108421084,
  0xc432108421084210842108421084, 0x88310c8421084210842108421084, 0x104220c4321084210842108421084, 0xc621908421084210842108421084,
  0x8441886421084210842108421084, 0x10831904220c43210842108421084, 0xc821106219084210842108421084, 0x86310c8421084210842108421084,
  0x10632084418864210842108421084, 0xc4220c4321084210842108421084, 0x88418c8211062190842108421084, 0x10431088310c84210842108421084,
  0xc641088310c84210842108421084, 0x8431886421084210842108421084, 0x1086110622084320c641088310c84, 0xc831904220c43210842108421084,
  0x8621106219084210842108421084, 0x208210c4219063208441886421084, 0xc4420c641088310c842108421084, 0x8821884418864210842108421084,
  0x10c220c441086418c821106219084, 0xc632084418864210842108421084, 0x84218c4321084210842108421084, 0x110220c8210c42190632084418864,
  0x1c8320c6218c641088310c8421084, 0x86418c8211062190842108421084, 0x10621086310c84210842108421084, 0xc431088310c84210842108421084,
  0x18441888210c831904220c4321084, 0x10421906320844188642108421084, 0xc622106320844188642108421084, 0x84410c4220c43210842108421084,
  0x2044190421884320c641088310c84, 0x2c8320c4218863108431886421084, 0x8631904220c43210842108421084, 0x10a410c621086310c842108421084,
  0xc4210c6219084210842108421084, 0x1847208431888210c831904220c43, 0x10c410c6310c63208441886421084, 0x14831104219063208441886421084,
  0x84320c641088310c842108421084, 0x10821084410c4220c432108421084, 0xc831084318864210842108421084, 0x8621884418864210842108421084,
  0x2082188431086418c821106219084, 0xcc220c441086418c821106219084, 0x88210c831904220c432108421084]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem certificates_ok : ∀ k : Fin 51,
    walk 23 1 certificates[k.val]! = some (2 * k.val + 1) := by
  decide

theorem OMA.solution : OMA.R_mo_507809_R2.H1 := by
  intro x _ hx ho
  obtain ⟨k, rfl⟩ := ho
  have hk : k < 51 := by omega
  let i : Fin 51 := ⟨k, hk⟩
  have hbase : 1 ∈ layer 0 := by simp [layer]
  simpa [i, two_mul] using
    walk_sound 23 1 certificates[i.val]! 0 (2 * i.val + 1) hbase (certificates_ok i)
