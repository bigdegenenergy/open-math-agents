import OMAReductions.R_mo_336138_R1

-- Credit: @bigdegenenergy

private theorem consecutive_cubes {d e : ℤ} (h : e ^ 3 = d ^ 3 + 1) :
    d = 0 ∨ d = -1 := by
  have oddThree : Odd (3 : ℕ) := by decide
  have hmono : StrictMono (fun a : ℤ => a ^ 3) := oddThree.strictMono_pow
  have hlt : d < e := hmono.lt_iff_lt.mp (by omega)
  have hgap : 1 ≤ e - d := by omega
  let s : ℤ := e ^ 2 + e * d + d ^ 2
  have hs : 0 ≤ s := by
    dsimp [s]
    nlinarith [sq_nonneg e, sq_nonneg d, sq_nonneg (e + d)]
  have hprod : (e - d) * s = 1 := by
    calc
      (e - d) * s = e ^ 3 - d ^ 3 := by dsimp [s]; ring
      _ = 1 := by omega
  have hsne : s ≠ 0 := by
    intro hz
    simp [hz] at hprod
  have hsone : 1 ≤ s := by omega
  have hle : (e - d) * 1 ≤ (e - d) * s :=
    mul_le_mul_of_nonneg_left hsone (by omega)
  have he : e = d + 1 := by
    rw [mul_one, hprod] at hle
    omega
  rw [he] at h
  have hz : d * (d + 1) = 0 := by nlinarith only [h]
  rcases mul_eq_zero.mp hz with hd | hd
  · exact Or.inl hd
  · exact Or.inr (by omega)

private theorem translated_point {x y c t : ℤ}
    (h : (y + t) * (y + t + 1) = (x - c) ^ 3) :
    x = c ∧ (y = -t ∨ y = -t - 1) := by
  have hcop : IsCoprime (y + t) (y + t + 1) := ⟨-1, 1, by ring⟩
  have oddThree : Odd (3 : ℕ) := by decide
  obtain ⟨⟨d, hd⟩, ⟨e, he⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd hcop oddThree h
  have hz : y + t = 0 ∨ y + t + 1 = 0 := by
    rcases consecutive_cubes (hd ▸ he.symm) with hd0 | hd1
    · left
      simp [hd0] at hd
      exact hd
    · right
      norm_num [hd1] at hd
      omega
  have hx : (x - c) ^ 3 = 0 := h.symm.trans (mul_eq_zero.mpr hz)
  have hmono : StrictMono (fun a : ℤ => a ^ 3) := oddThree.strictMono_pow
  have hxc : x - c = 0 := hmono.injective (by simpa using hx)
  refine ⟨sub_eq_zero.mp hxc, ?_⟩
  omega

open OMA.S_mo_336138 (boxPointCount)

theorem OMA.solution : OMA.R_mo_336138_R1.H1 := by
  intro c t M
  let W : WeierstrassCurve ℤ := ⟨0, -3 * c, 2 * t + 1, 3 * c ^ 2, -c ^ 3 - t * (t + 1)⟩
  let T : Finset (ℤ × ℤ) := {(c, -t), (c, -t - 1)}
  let f : ℕ × ℕ → ℤ × ℤ := fun p => (p.1, p.2)
  have hf : Function.Injective f := by
    intro p q hpq
    apply Prod.ext
    · have h : (p.1 : ℤ) = (q.1 : ℤ) := congrArg Prod.fst hpq
      exact_mod_cast h
    · have h : (p.2 : ℤ) = (q.2 : ℤ) := congrArg Prod.snd hpq
      exact_mod_cast h
  change boxPointCount W M ≤ 2
  unfold boxPointCount
  refine (Finset.card_le_card_of_injOn (t := T) f ?_ hf.injOn).trans ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter] at hp
    have hp' : W.toAffine.Equation (p.1 : ℤ) (p.2 : ℤ) := hp.2
    have he := (WeierstrassCurve.Affine.equation_iff _ _).mp hp'
    change (p.2 : ℤ) ^ 2 + 0 * (p.1 : ℤ) * (p.2 : ℤ) + (2 * t + 1) * (p.2 : ℤ) =
      (p.1 : ℤ) ^ 3 + (-3 * c) * (p.1 : ℤ) ^ 2 + (3 * c ^ 2) * (p.1 : ℤ) +
        (-c ^ 3 - t * (t + 1)) at he
    have h : ((p.2 : ℤ) + t) * ((p.2 : ℤ) + t + 1) = ((p.1 : ℤ) - c) ^ 3 := by
      linarith only [he]
    obtain ⟨hx, hy⟩ := translated_point h
    change ((p.1 : ℤ), (p.2 : ℤ)) ∈ T
    rcases hy with hy | hy <;> simp [T, hx, hy]
  · simpa [T] using Finset.card_insert_le (c, -t) ({(c, -t - 1)} : Finset (ℤ × ℤ))
