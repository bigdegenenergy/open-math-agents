import OMAStatements.S_mo_487024
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

open OMA.S_mo_487024

theorem OMA.solution : type_of% @OMA.S_mo_487024.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K G R E P _ _ _ _ _ actE actP i p zE lam mu
      hpadd hpsmul hpeq haadd hasmul hsurj hker hzadd hzsmul hzeq hi hquot hne
    classical
    have pLin : IsLinearMap K p := ⟨hpadd, hpsmul⟩
    have actLin (g : G) : IsLinearMap K (actE g) := ⟨haadd g, hasmul g⟩
    let T := centralProj zE lam mu
    have hTadd (e f : E) : T (e + f) = T e + T f := by
      simp only [T, centralProj, hzadd, smul_add, smul_sub]
      abel
    have hTsmul (c : K) (e : E) : T (c • e) = c • T e := by
      change (mu - lam)⁻¹ • (zE (c • e) - lam • (c • e)) = _
      rw [hzsmul, smul_comm lam c e, ← smul_sub, smul_comm (mu - lam)⁻¹ c]
      rfl
    have hTeq (g : G) (e : E) : T (actE g e) = actE g (T e) := by
      simp only [T, centralProj, hasmul, (actLin g).map_sub, hzeq]
    have hTi (y : R) : T (i y) = 0 := by
      simp [T, centralProj, hi]
    have hpT (e : E) : p (T e) = p e := by
      change p ((mu - lam)⁻¹ • (zE e - lam • e)) = p e
      rw [hpsmul, pLin.map_sub, hquot, hpsmul, ← sub_smul, smul_smul,
        inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm), one_smul]
    have hpoly (e : E) : zE (zE e - mu • e) - lam • (zE e - mu • e) = 0 := by
      have h : p (zE e - mu • e) = 0 := by
        rw [pLin.map_sub, hquot, hpsmul, sub_self]
      obtain ⟨y, hy⟩ := hker _ h
      rw [← hy, hi, sub_self]
    have hsame (e f : E) (h : p e = p f) : T e = T f := by
      have hzero : p (e - f) = 0 := by
        rw [pLin.map_sub, h, sub_self]
      obtain ⟨y, hy⟩ := hker _ hzero
      have TLin : IsLinearMap K T := ⟨hTadd, hTsmul⟩
      have hdiff : T e - T f = 0 := by
        rw [← TLin.map_sub, ← hy, hTi]
      exact sub_eq_zero.mp hdiff
    refine ⟨⟨hTadd, hTsmul, hTeq, hTi, hpT, hpoly, fun e => hsame _ _ (hpT e)⟩, ?_⟩
    let lift (x : P) : E := Classical.choose (hsurj x)
    have hlift (x : P) : p (lift x) = x := Classical.choose_spec (hsurj x)
    refine ⟨fun x => T (lift x), fun x => (hpT _).trans (hlift x), ?_, ?_, ?_⟩
    · intro x y
      rw [← hTadd]
      apply hsame
      rw [hlift, hpadd, hlift, hlift]
    · intro c x
      rw [← hTsmul]
      apply hsame
      rw [hlift, hpsmul, hlift]
    · intro g x
      rw [← hTeq]
      apply hsame
      rw [hlift, hpeq, hlift]
  · intro K _ a₁ a₂ b₁ b₂
    constructor
    · rintro ⟨hsum, hprod⟩
      have h : (a₁ - b₁) * (a₁ - b₂) = 0 := calc
        _ = a₁ * a₁ - (b₁ + b₂) * a₁ + b₁ * b₂ := by ring
        _ = a₁ * a₁ - (a₁ + a₂) * a₁ + a₁ * a₂ := by rw [← hsum, ← hprod]
        _ = 0 := by ring
      rcases mul_eq_zero.mp h with h | h
      · have he := sub_eq_zero.mp h
        refine Or.inl ⟨he, add_left_cancel (a := b₁) ?_⟩
        simpa only [he] using hsum
      · have he := sub_eq_zero.mp h
        refine Or.inr ⟨he, add_left_cancel (a := b₂) ?_⟩
        simpa only [he, add_comm b₁ b₂] using hsum
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, rfl⟩
      · exact ⟨add_comm _ _, mul_comm _ _⟩
  · intro K _ lam
    refine ⟨fun x => by simp [jordanAction], fun v => rfl, ?_⟩
    rintro ⟨s, hp, hz⟩
    have h : lam * (s 1).1 + (s 1).2 = lam * (s 1).1 := congrArg Prod.fst (hz 1)
    have hz' : (s 1).2 = 0 := add_left_cancel (h.trans (add_zero _).symm)
    exact one_ne_zero ((hp 1).symm.trans hz')
