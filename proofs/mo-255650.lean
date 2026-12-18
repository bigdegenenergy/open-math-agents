import OMAStatements.S_mo_255650
import Mathlib

open OMA.S_mo_255650

namespace OMA.P_mo_255650

lemma interior (ds : List Nat) (h : ∀ d ∈ ds, 4 ≤ d) :
    listSum ds = 4 * ds.length + negCurvExcess ds ∧
    countGe5 ds ≤ negCurvExcess ds ∧
    countEq4 ds + countGe5 ds = ds.length := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    have hd := h d (by simp)
    obtain ⟨hs, hg, hc⟩ := ih (fun e he => h e (by simp [he]))
    simp only [listSum, countGe5, countEq4, List.length_cons,
      negCurvExcess, List.map_cons] at *
    by_cases he : d = 4
    · subst d
      simp at *
      omega
    · have h5 : 5 ≤ d := by omega
      simp only [he, h5, if_true, if_false, Nat.zero_add]
      omega

lemma sum_lower (ds : List Nat) (h : ∀ d ∈ ds, 1 ≤ d) :
    ds.length ≤ listSum ds := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    have hd := h d (by simp)
    have ht := ih (fun e he => h e (by simp [he]))
    simp only [List.length_cons, listSum]
    omega

lemma zero_block (blocks : List Nat) (h : listSum blocks < blocks.length) :
    ∃ b ∈ blocks, b = 0 := by
  by_contra hn
  have hb : ∀ b ∈ blocks, 1 ≤ b := by
    intro b hm
    have hne : b ≠ 0 := fun he => hn ⟨b, hm, he⟩
    omega
  have := sum_lower blocks hb
  omega

lemma counts (di db : List Nat) (A e : Nat)
    (hE : (di.length + db.length) + A = (e + db.length) + 1)
    (hF : 4 * A = 2 * e + db.length)
    (hS : listSum di + listSum db = 4 * A)
    (hi : ∀ d ∈ di, 4 ≤ d) :
    4 * di.length + 2 * db.length = 4 * A + 4 ∧
    negCurvExcess di + listSum db + 4 = 2 * db.length := by
  have hs := (interior di hi).1
  exact ⟨by omega, by omega⟩

lemma bounds (di db : List Nat) (A e : Nat)
    (hE : (di.length + db.length) + A = (e + db.length) + 1)
    (hF : 4 * A = 2 * e + db.length)
    (hS : listSum di + listSum db = 4 * A)
    (hi : ∀ d ∈ di, 4 ≤ d) (hb : ∀ d ∈ db, 1 ≤ d) :
    negCurvExcess di + 4 ≤ db.length ∧
    countGe5 di + 4 ≤ db.length ∧
    4 * A + 20 ≤ 4 * countEq4 di + 6 * db.length := by
  obtain ⟨hv, hcurv⟩ := counts di db A e hE hF hS hi
  obtain ⟨_, hg, hc⟩ := interior di hi
  have hsum := sum_lower db hb
  exact ⟨by omega, by omega, by omega⟩

end OMA.P_mo_255650

open OMA.P_mo_255650

theorem OMA.solution : type_of% @OMA.S_mo_255650.main := by
  refine ⟨counts, ?_, ⟨zero_block, ?_⟩, ?_⟩
  · intro di db A e hE hF hS hi hb
    obtain ⟨hx, hg, hf⟩ := bounds di db A e hE hF hS hi hb
    refine ⟨hx, hg, hf, ?_⟩
    intro p q hratio harea
    have hlin : 3 * (q * db.length) ≤ p * db.length * db.length := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right db.length hratio
    have hscaled : 4 * (q * A) + 20 * q ≤
        4 * (q * countEq4 di) + 6 * (q * db.length) := by
      simpa only [Nat.mul_add, Nat.mul_left_comm q, Nat.mul_comm q 20] using
        Nat.mul_le_mul_left q hf
    have hresult : p * db.length * db.length < 2 * (q * countEq4 di) := by omega
    simpa only [Nat.mul_assoc] using hresult
  · intro di db blocks A e hE hF hS hi hb hs hl
    have hg := (bounds di db A e hE hF hS hi hb).2.1
    exact zero_block blocks (by omega)
  · intro blocks A n p q k s r hlen hsum harea hr hlarge hthreshold
    refine ⟨zero_block blocks (by omega), ?_⟩
    have hA : q * A ≤ q * (k * s) + q * r := by
      simpa only [Nat.mul_add] using Nat.mul_le_mul_left q harea
    have hR := Nat.mul_le_mul_left q hr
    rw [Nat.mul_assoc] at hthreshold
    have hresult : p * n * n < 2 * (q * (k * s)) := by omega
    simpa only [Nat.mul_assoc] using hresult
