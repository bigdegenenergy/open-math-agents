import OMAStatements.S_mo_271412

open OMA.S_mo_271412

namespace OMA.P_mo_271412

theorem minOrbit (Q : QuotientStackData) :
    IsMinTrdeg Q (Q.dimX - Q.dimOrbit) :=
  ⟨Q.trdeg_ge_moduli, Q.splitRep, Q.splitRep_trdeg⟩

theorem minFormula (Q : QuotientStackData) :
    IsMinTrdeg Q (stackDim Q + Q.dimStab) := by
  have h := Q.orbit_stab
  have he : stackDim Q + Q.dimStab = Q.dimX - Q.dimOrbit := by
    unfold stackDim
    omega
  rw [he]
  exact minOrbit Q

theorem minUnique (Q : QuotientStackData) (a b : Int)
    (ha : IsMinTrdeg Q a) (hb : IsMinTrdeg Q b) : a = b := by
  obtain ⟨ra, hra⟩ := ha.2
  obtain ⟨rb, hrb⟩ := hb.2
  have hab := ha.1 rb
  have hba := hb.1 ra
  omega

end OMA.P_mo_271412

open OMA.P_mo_271412

theorem OMA.solution : type_of% @OMA.S_mo_271412.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Q
    have hmin := minFormula Q
    have hu : ∀ d, IsMinTrdeg Q d → d = stackDim Q + Q.dimStab :=
      fun d hd => minUnique Q d _ hd hmin
    refine ⟨hmin, hu, ?_, ?_⟩
    · intro d hd
      have h := hu d hd
      omega
    · intro h
      simpa [h] using hmin
  · intro Q1 Q2
    have hd : stackDim (prodStack Q1 Q2) = stackDim Q1 + stackDim Q2 := by
      simp only [stackDim, prodStack]
      omega
    refine ⟨hd, ?_⟩
    have he : stackDim (prodStack Q1 Q2) + (prodStack Q1 Q2).dimStab =
        (stackDim Q1 + Q1.dimStab) + (stackDim Q2 + Q2.dimStab) := by
      rw [hd]
      change (stackDim Q1 + stackDim Q2) + (Q1.dimStab + Q2.dimStab) = _
      omega
    rw [← he]
    exact minFormula _
  · intro Q dimZ hZ
    have hd : stackDim (rigidifyStack Q dimZ hZ) = stackDim Q + dimZ := by
      simp only [stackDim, rigidifyStack]
      omega
    refine ⟨hd, ?_⟩
    have he : stackDim (rigidifyStack Q dimZ hZ) +
        (rigidifyStack Q dimZ hZ).dimStab = stackDim Q + Q.dimStab := by
      rw [hd]
      change stackDim Q + dimZ + (Q.dimStab - dimZ) = _
      omega
    rw [← he]
    exact minFormula _
  · intro g r dimGL hg hr hGL
    dsimp only
    refine ⟨?_, ?_, ?_, rfl, ?_⟩
    · simp only [stackDim, bunStackData]
      omega
    · have he : (bunStackData g r hg hr dimGL hGL).dimX -
          (bunStackData g r hg hr dimGL hGL).dimOrbit =
          ((g : Int) - 1) * (r : Int) ^ 2 + 1 := by
        simp only [bunStackData]
        omega
      rw [← he]
      exact minOrbit _
    · simp only [stackDim, rigidifyStack, bunStackData]
      omega
    · let B := bunStackData g r hg hr dimGL hGL
      let Brig := rigidifyStack B 1 (Int.le_refl 1)
      have he : Brig.dimX - Brig.dimOrbit = ((g : Int) - 1) * (r : Int) ^ 2 + 1 := by
        simp only [Brig, B, rigidifyStack, bunStackData]
        omega
      rw [← he]
      exact minOrbit Brig
  · intro n hn
    refine ⟨rfl, ?_, minOrbit (freeGmAction n hn)⟩
    simpa [trivialGmAction] using minOrbit (trivialGmAction n)
