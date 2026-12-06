import OMAStatements.S_mo_303026
import Mathlib

open OMA.S_mo_303026

namespace OMA.P_mo_303026

noncomputable def col (f : Point → Fin 7) (v : Tile) : Fin 7 := f (place v 1 (1/2, 0))

def mix (p q : Point) (t : ℝ) : Point :=
  ((1-t)*p.1+t*q.1, (1-t)*p.2+t*q.2)

lemma mix_inside (p q : Point) (hp : Interior p) (hq : Interior q)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : Interior (mix p q t) := by
  rcases hp with ⟨h1,h2,h3,h4,h5⟩
  rcases hq with ⟨k1,k2,k3,k4,k5⟩
  rcases ht with ⟨ht0,ht1⟩
  rcases eq_or_lt_of_le ht0 with rfl | ht0
  · simpa [mix, Interior] using (show Interior p from ⟨h1,h2,h3,h4,h5⟩)
  rcases eq_or_lt_of_le ht1 with rfl | ht1
  · simpa [mix, Interior] using (show Interior q from ⟨k1,k2,k3,k4,k5⟩)
  have H : ∀ x y : ℝ, 0 < x → 0 < y → 0 < (1-t)*x+t*y :=
    fun x y hx hy => add_pos (mul_pos (sub_pos.mpr ht1) hx) (mul_pos ht0 hy)
  unfold Interior mix
  dsimp
  exact ⟨by nlinarith [H _ _ h1 k1], by nlinarith [H _ _ h2 k2],
    by nlinarith [H _ _ h3 k3], by nlinarith [H _ _ h4 k4], by nlinarith [H _ _ h5 k5]⟩

lemma edge (r : ℝ) (hr1 : 1 ≤ r) (hr2 : r ≤ 3/2)
    (f : Point → Fin 7) (hf : Monochromatic f)
    (hd : ∀ p q, distanceSq p q = r^2 → f p ≠ f q)
    (v w : Tile) (p q p' q' : Point)
    (hp : Interior p) (hq : Interior q) (hp' : Interior p') (hq' : Interior q')
    (hl : distanceSq (place v 1 p) (place w 1 q) < 1)
    (hh : 9/4 < distanceSq (place v 1 p') (place w 1 q'))
    : col f v ≠ col f w := by
  let F := fun t : ℝ => distanceSq (place v 1 (mix p p' t)) (place w 1 (mix q q' t))
  have hcont (z : Tile) (u u' : Point) : Continuous (fun t : ℝ => place z 1 (mix u u' t)) := by
    unfold place mix
    split <;> fun_prop
  have hc : Continuous F := by
    unfold F distanceSq
    fun_prop
  have h0 : F 0 = distanceSq (place v 1 p) (place w 1 q) := by simp [F, mix]
  have h1 : F 1 = distanceSq (place v 1 p') (place w 1 q') := by simp [F, mix]
  have hm : r^2 ∈ Set.Icc (F 0) (F 1) := by
    rw [h0,h1]
    constructor <;> nlinarith
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hc.continuousOn hm
  have ha : 0 < a := by unfold a; positivity
  have hmid : Interior (1/2, 0) := by unfold Interior; norm_num; exact ha
  intro heq
  apply hd _ _ he
  calc
    _ = col f v := hf v _ _ (mix_inside p p' hp hp' t ht) hmid
    _ = col f w := heq
    _ = _ := (hf w _ _ (mix_inside q q' hq hq' t ht) hmid).symm

lemma force (a b c d e f g h : Fin 7)
    (hac : a ≠ c)
    (had : a ≠ d)
    (hae : a ≠ e)
    (haf : a ≠ f)
    (hag : a ≠ g)
    (hah : a ≠ h)
    (hbc : b ≠ c)
    (hbd : b ≠ d)
    (hbe : b ≠ e)
    (hbf : b ≠ f)
    (hbg : b ≠ g)
    (hbh : b ≠ h)
    (hcd : c ≠ d)
    (hce : c ≠ e)
    (hcf : c ≠ f)
    (hcg : c ≠ g)
    (hch : c ≠ h)
    (hde : d ≠ e)
    (hdf : d ≠ f)
    (hdg : d ≠ g)
    (hdh : d ≠ h)
    (hef : e ≠ f)
    (heg : e ≠ g)
    (heh : e ≠ h)
    (hfg : f ≠ g)
    (hfh : f ≠ h)
    (hgh : g ≠ h)
    : a = b := by
  by_contra hab
  have na : a ∉ ({b, c, d, e, f, g, h} : Finset (Fin 7)) := by simp [hab, hac, had, hae, haf, hag, hah]
  have nb : b ∉ ({c, d, e, f, g, h} : Finset (Fin 7)) := by simp [hbc, hbd, hbe, hbf, hbg, hbh]
  have nc : c ∉ ({d, e, f, g, h} : Finset (Fin 7)) := by simp [hcd, hce, hcf, hcg, hch]
  have nd : d ∉ ({e, f, g, h} : Finset (Fin 7)) := by simp [hde, hdf, hdg, hdh]
  have ne : e ∉ ({f, g, h} : Finset (Fin 7)) := by simp [hef, heg, heh]
  have nf : f ∉ ({g, h} : Finset (Fin 7)) := by simp [hfg, hfh]
  have ng : g ∉ ({h} : Finset (Fin 7)) := by simp [hgh]
  have hc : ({a, b, c, d, e, f, g, h} : Finset (Fin 7)).card = 8 := by
    rw [Finset.card_insert_of_notMem na, Finset.card_insert_of_notMem nb, Finset.card_insert_of_notMem nc, Finset.card_insert_of_notMem nd, Finset.card_insert_of_notMem ne, Finset.card_insert_of_notMem nf, Finset.card_insert_of_notMem ng]
    simp
  have hh := Finset.card_le_univ ({a, b, c, d, e, f, g, h} : Finset (Fin 7))
  rw [hc, Fintype.card_fin] at hh
  omega
end OMA.P_mo_303026

open OMA.P_mo_303026

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_303026.main := by
  intro r hr hr2 ⟨f,hf,hd⟩
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hsl : (1732:ℝ)/1000 < Real.sqrt 3 := by nlinarith
  have hsu : Real.sqrt 3 < (1733:ℝ)/1000 := by nlinarith
  have ha : (288:ℝ)/1000 < a := by
    unfold a
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hb : a < (289:ℝ)/1000 := by
    unfold a
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  by_cases hr1 : 1 ≤ r
  swap
  · have hlt : r < 1 := lt_of_not_ge hr1
    let p : Point := ((1-r)/2, 0)
    let q : Point := ((1+r)/2, 0)
    have hp : Interior p := by
      unfold Interior p
      dsimp
      have ha0 : 0 < a := by linarith
      have h1 : 0 < (1-r)/2 := by linarith
      have h2 : 0 < 1-(1-r)/2 := by linarith
      norm_num
      and_intros <;> first | linarith | positivity
    have hq : Interior q := by
      unfold Interior q
      dsimp
      have ha0 : 0 < a := by linarith
      have h1 : 0 < (1+r)/2 := by linarith
      have h2 : 0 < 1-(1+r)/2 := by linarith
      norm_num
      and_intros <;> first | linarith | positivity
    apply hd (place (0,0,false) 1 p) (place (0,0,false) 1 q) _ (hf _ _ _ hp hq)
    norm_num [place,tileSign,distanceSq,p,q]
    ring
  let col := OMA.P_mo_303026.col f
  let v0 : Tile := (0, 0, false)
  let v1 : Tile := (2, 1, true)
  let v2 : Tile := (0, 1, true)
  let v3 : Tile := (1, 1, true)
  let v4 : Tile := (1, 0, true)
  let v5 : Tile := (1, 1, false)
  let v6 : Tile := (2, 0, true)
  let v7 : Tile := (1, 0, false)
  let v8 : Tile := (0, 1, false)
  let v9 : Tile := (0, 2, false)
  let v10 : Tile := (1, 2, false)
  have e0_2 : col v0 ≠ col v2 := by
    apply edge r hr1 hr2 f hf hd v0 v2 (450/1000, 257/1000) (5/1000, 0/1000) (709/1000, -495/1000) (995/1000, 0/1000) <;> norm_num [v0, v2, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e0_3 : col v0 ≠ col v3 := by
    apply edge r hr1 hr2 f hf hd v0 v3 (550/1000, 257/1000) (5/1000, 0/1000) (291/1000, -495/1000) (995/1000, 0/1000) <;> norm_num [v0, v3, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e0_4 : col v0 ≠ col v4 := by
    apply edge r hr1 hr2 f hf hd v0 v4 (946/1000, 29/1000) (34/1000, -50/1000) (291/1000, -495/1000) (995/1000, 0/1000) <;> norm_num [v0, v4, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e0_5 : col v0 ≠ col v5 := by
    apply edge r hr1 hr2 f hf hd v0 v5 (995/1000, 0/1000) (291/1000, -495/1000) (291/1000, -495/1000) (995/1000, 0/1000) <;> norm_num [v0, v5, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e0_6 : col v0 ≠ col v6 := by
    apply edge r hr1 hr2 f hf hd v0 v6 (995/1000, 0/1000) (450/1000, 257/1000) (5/1000, 0/1000) (709/1000, -495/1000) <;> norm_num [v0, v6, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e0_7 : col v0 ≠ col v7 := by
    apply edge r hr1 hr2 f hf hd v0 v7 (995/1000, 0/1000) (5/1000, 0/1000) (5/1000, 0/1000) (995/1000, 0/1000) <;> norm_num [v0, v7, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e0_8 : col v0 ≠ col v8 := by
    apply edge r hr1 hr2 f hf hd v0 v8 (500/1000, 286/1000) (500/1000, 286/1000) (709/1000, -495/1000) (291/1000, -495/1000) <;> norm_num [v0, v8, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e1_3 : col v1 ≠ col v3 := by
    apply edge r hr1 hr2 f hf hd v1 v3 (291/1000, -495/1000) (291/1000, -495/1000) (500/1000, 286/1000) (500/1000, 286/1000) <;> norm_num [v1, v3, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e1_4 : col v1 ≠ col v4 := by
    apply edge r hr1 hr2 f hf hd v1 v4 (291/1000, -495/1000) (995/1000, 0/1000) (995/1000, 0/1000) (291/1000, -495/1000) <;> norm_num [v1, v4, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e1_5 : col v1 ≠ col v5 := by
    apply edge r hr1 hr2 f hf hd v1 v5 (262/1000, -446/1000) (550/1000, 257/1000) (995/1000, 0/1000) (291/1000, -495/1000) <;> norm_num [v1, v5, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e1_6 : col v1 ≠ col v6 := by
    apply edge r hr1 hr2 f hf hd v1 v6 (5/1000, 0/1000) (995/1000, 0/1000) (995/1000, 0/1000) (5/1000, 0/1000) <;> norm_num [v1, v6, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e1_7 : col v1 ≠ col v7 := by
    apply edge r hr1 hr2 f hf hd v1 v7 (5/1000, 0/1000) (709/1000, -495/1000) (995/1000, 0/1000) (500/1000, 286/1000) <;> norm_num [v1, v7, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e1_8 : col v1 ≠ col v8 := by
    apply edge r hr1 hr2 f hf hd v1 v8 (291/1000, -495/1000) (995/1000, 0/1000) (500/1000, 286/1000) (5/1000, 0/1000) <;> norm_num [v1, v8, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e1_9 : col v1 ≠ col v9 := by
    apply edge r hr1 hr2 f hf hd v1 v9 (709/1000, -495/1000) (995/1000, 0/1000) (500/1000, 286/1000) (5/1000, 0/1000) <;> norm_num [v1, v9, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e1_10 : col v1 ≠ col v10 := by
    apply edge r hr1 hr2 f hf hd v1 v10 (738/1000, -446/1000) (550/1000, 257/1000) (5/1000, 0/1000) (291/1000, -495/1000) <;> norm_num [v1, v10, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e2_3 : col v2 ≠ col v3 := by
    apply edge r hr1 hr2 f hf hd v2 v3 (500/1000, 286/1000) (500/1000, 286/1000) (709/1000, -495/1000) (291/1000, -495/1000) <;> norm_num [v2, v3, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e2_4 : col v2 ≠ col v4 := by
    apply edge r hr1 hr2 f hf hd v2 v4 (5/1000, 0/1000) (709/1000, -495/1000) (709/1000, -495/1000) (5/1000, 0/1000) <;> norm_num [v2, v4, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e2_5 : col v2 ≠ col v5 := by
    apply edge r hr1 hr2 f hf hd v2 v5 (450/1000, 257/1000) (5/1000, 0/1000) (709/1000, -495/1000) (995/1000, 0/1000) <;> norm_num [v2, v5, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e2_8 : col v2 ≠ col v8 := by
    apply edge r hr1 hr2 f hf hd v2 v8 (54/1000, 29/1000) (34/1000, -50/1000) (709/1000, -495/1000) (995/1000, 0/1000) <;> norm_num [v2, v8, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e2_9 : col v2 ≠ col v9 := by
    apply edge r hr1 hr2 f hf hd v2 v9 (946/1000, 29/1000) (34/1000, -50/1000) (291/1000, -495/1000) (995/1000, 0/1000) <;> norm_num [v2, v9, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e2_10 : col v2 ≠ col v10 := by
    apply edge r hr1 hr2 f hf hd v2 v10 (550/1000, 257/1000) (5/1000, 0/1000) (291/1000, -495/1000) (995/1000, 0/1000) <;> norm_num [v2, v10, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e3_4 : col v3 ≠ col v4 := by
    apply edge r hr1 hr2 f hf hd v3 v4 (5/1000, 0/1000) (995/1000, 0/1000) (995/1000, 0/1000) (5/1000, 0/1000) <;> norm_num [v3, v4, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e3_5 : col v3 ≠ col v5 := by
    apply edge r hr1 hr2 f hf hd v3 v5 (148/1000, -248/1000) (252/1000, 143/1000) (995/1000, 0/1000) (709/1000, -495/1000) <;> norm_num [v3, v5, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e3_6 : col v3 ≠ col v6 := by
    apply edge r hr1 hr2 f hf hd v3 v6 (291/1000, -495/1000) (995/1000, 0/1000) (995/1000, 0/1000) (291/1000, -495/1000) <;> norm_num [v3, v6, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e3_7 : col v3 ≠ col v7 := by
    apply edge r hr1 hr2 f hf hd v3 v7 (5/1000, 0/1000) (291/1000, -495/1000) (995/1000, 0/1000) (500/1000, 286/1000) <;> norm_num [v3, v7, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e3_8 : col v3 ≠ col v8 := by
    apply edge r hr1 hr2 f hf hd v3 v8 (252/1000, 143/1000) (852/1000, -248/1000) (709/1000, -495/1000) (5/1000, 0/1000) <;> norm_num [v3, v8, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e3_9 : col v3 ≠ col v9 := by
    apply edge r hr1 hr2 f hf hd v3 v9 (550/1000, 257/1000) (738/1000, -446/1000) (291/1000, -495/1000) (5/1000, 0/1000) <;> norm_num [v3, v9, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e3_10 : col v3 ≠ col v10 := by
    apply edge r hr1 hr2 f hf hd v3 v10 (738/1000, -446/1000) (450/1000, 257/1000) (5/1000, 0/1000) (709/1000, -495/1000) <;> norm_num [v3, v10, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e4_5 : col v4 ≠ col v5 := by
    apply edge r hr1 hr2 f hf hd v4 v5 (550/1000, 257/1000) (262/1000, -446/1000) (291/1000, -495/1000) (995/1000, 0/1000) <;> norm_num [v4, v5, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e4_6 : col v4 ≠ col v6 := by
    apply edge r hr1 hr2 f hf hd v4 v6 (500/1000, 286/1000) (500/1000, 286/1000) (709/1000, -495/1000) (291/1000, -495/1000) <;> norm_num [v4, v6, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e4_7 : col v4 ≠ col v7 := by
    apply edge r hr1 hr2 f hf hd v4 v7 (252/1000, 143/1000) (148/1000, -248/1000) (709/1000, -495/1000) (995/1000, 0/1000) <;> norm_num [v4, v7, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e4_8 : col v4 ≠ col v8 := by
    apply edge r hr1 hr2 f hf hd v4 v8 (738/1000, -446/1000) (550/1000, 257/1000) (5/1000, 0/1000) (291/1000, -495/1000) <;> norm_num [v4, v8, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e4_9 : col v4 ≠ col v9 := by
    apply edge r hr1 hr2 f hf hd v4 v9 (995/1000, 0/1000) (709/1000, -495/1000) (5/1000, 0/1000) (500/1000, 286/1000) <;> norm_num [v4, v9, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e4_10 : col v4 ≠ col v10 := by
    apply edge r hr1 hr2 f hf hd v4 v10 (995/1000, 0/1000) (450/1000, 257/1000) (5/1000, 0/1000) (709/1000, -495/1000) <;> norm_num [v4, v10, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e5_6 : col v5 ≠ col v6 := by
    apply edge r hr1 hr2 f hf hd v5 v6 (738/1000, -446/1000) (550/1000, 257/1000) (5/1000, 0/1000) (291/1000, -495/1000) <;> norm_num [v5, v6, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e5_7 : col v5 ≠ col v7 := by
    apply edge r hr1 hr2 f hf hd v5 v7 (291/1000, -495/1000) (291/1000, -495/1000) (500/1000, 286/1000) (500/1000, 286/1000) <;> norm_num [v5, v7, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e5_8 : col v5 ≠ col v8 := by
    apply edge r hr1 hr2 f hf hd v5 v8 (5/1000, 0/1000) (995/1000, 0/1000) (995/1000, 0/1000) (5/1000, 0/1000) <;> norm_num [v5, v8, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e5_9 : col v5 ≠ col v9 := by
    apply edge r hr1 hr2 f hf hd v5 v9 (5/1000, 0/1000) (709/1000, -495/1000) (709/1000, -495/1000) (5/1000, 0/1000) <;> norm_num [v5, v9, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e5_10 : col v5 ≠ col v10 := by
    apply edge r hr1 hr2 f hf hd v5 v10 (500/1000, 286/1000) (500/1000, 286/1000) (709/1000, -495/1000) (291/1000, -495/1000) <;> norm_num [v5, v10, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e6_7 : col v6 ≠ col v7 := by
    apply edge r hr1 hr2 f hf hd v6 v7 (450/1000, 257/1000) (738/1000, -446/1000) (709/1000, -495/1000) (5/1000, 0/1000) <;> norm_num [v6, v7, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e6_8 : col v6 ≠ col v8 := by
    apply edge r hr1 hr2 f hf hd v6 v8 (550/1000, 257/1000) (995/1000, 0/1000) (291/1000, -495/1000) (5/1000, 0/1000) <;> norm_num [v6, v8, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e7_8 : col v7 ≠ col v8 := by
    apply edge r hr1 hr2 f hf hd v7 v8 (291/1000, -495/1000) (995/1000, 0/1000) (995/1000, 0/1000) (291/1000, -495/1000) <;> norm_num [v7, v8, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e8_9 : col v8 ≠ col v9 := by
    apply edge r hr1 hr2 f hf hd v8 v9 (291/1000, -495/1000) (291/1000, -495/1000) (500/1000, 286/1000) (500/1000, 286/1000) <;> norm_num [v8, v9, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e8_10 : col v8 ≠ col v10 := by
    apply edge r hr1 hr2 f hf hd v8 v10 (709/1000, -495/1000) (5/1000, 0/1000) (5/1000, 0/1000) (709/1000, -495/1000) <;> norm_num [v8, v10, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have e9_10 : col v9 ≠ col v10 := by
    apply edge r hr1 hr2 f hf hd v9 v10 (995/1000, 0/1000) (5/1000, 0/1000) (5/1000, 0/1000) (995/1000, 0/1000) <;> norm_num [v9, v10, Interior, place, tileSign, distanceSq] <;> and_intros <;> linarith
  have ab : col v0 = col v1 := by
    apply force (col v0) (col v1) (col v3) (col v4) (col v5) (col v6) (col v7) (col v8)
    exact (e0_3)
    exact (e0_4)
    exact (e0_5)
    exact (e0_6)
    exact (e0_7)
    exact (e0_8)
    exact (e1_3)
    exact (e1_4)
    exact (e1_5)
    exact (e1_6)
    exact (e1_7)
    exact (e1_8)
    exact (e3_4)
    exact (e3_5)
    exact (e3_6)
    exact (e3_7)
    exact (e3_8)
    exact (e4_5)
    exact (e4_6)
    exact (e4_7)
    exact (e4_8)
    exact (e5_6)
    exact (e5_7)
    exact (e5_8)
    exact (e6_7)
    exact (e6_8)
    exact (e7_8)
  have bc : col v1 = col v2 := by
    apply force (col v1) (col v2) (col v3) (col v4) (col v5) (col v9) (col v10) (col v8)
    exact (e1_3)
    exact (e1_4)
    exact (e1_5)
    exact (e1_9)
    exact (e1_10)
    exact (e1_8)
    exact (e2_3)
    exact (e2_4)
    exact (e2_5)
    exact (e2_9)
    exact (e2_10)
    exact (e2_8)
    exact (e3_4)
    exact (e3_5)
    exact (e3_9)
    exact (e3_10)
    exact (e3_8)
    exact (e4_5)
    exact (e4_9)
    exact (e4_10)
    exact (e4_8)
    exact (e5_9)
    exact (e5_10)
    exact (e5_8)
    exact (e9_10)
    exact (Ne.symm e8_9)
    exact (Ne.symm e8_10)
  exact e0_2 (ab.trans bc)
