import OMAStatements.S_mo_325529
import Mathlib

open OMA.S_mo_325529

namespace OMA.P_mo_325529

open Relation

def minus (a : Int × Int) : Int × Int := (-a.1, -a.2)

def move (k : Int) (a b : Int × Int) : Int × Int := (a.1 + k*b.1, a.2 + k*b.2)

theorem step (k : Int) {a b : Int × Int} (h : torusOmega a b = 1) :
    TorusDehnStep k a (move k a b) := ⟨b, Or.inl h, by simp [move, h]⟩

theorem moved (k : Int) (a b : Int × Int) :
    torusOmega (move k a b) b = torusOmega a b := by unfold torusOmega move; dsimp; ring

theorem positive {a c : Int × Int} (h : torusOmega a c = 2)
    (hx : a.1 % 2 = c.1 % 2) (hy : a.2 % 2 = c.2 % 2) : TorusDehnStep 2 a c := by
  let b : Int × Int := ((c.1-a.1)/2, (c.2-a.2)/2)
  have ex : c.1 = a.1 + 2*b.1 := by dsimp [b]; omega
  have ey : c.2 = a.2 + 2*b.2 := by dsimp [b]; omega
  have ec : c = move 2 a b := Prod.ext ex ey
  rw [ec] at h ⊢
  apply step
  unfold torusOmega move at *
  dsimp at h
  nlinarith only [show a.1 * (a.2 + 2*b.2) - a.2 * (a.1 + 2*b.1) =
      2*(a.1*b.2-a.2*b.1) by ring, h]

theorem edge {a c : Int × Int} (h : torusOmega a c = 2 ∨ torusOmega a c = -2)
    (hx : a.1 % 2 = c.1 % 2) (hy : a.2 % 2 = c.2 % 2) :
    ReflTransGen (TorusDehnStep 2) a c := by
  rcases h with h | h
  · exact .single (positive h hx hy)
  · have h₁ : TorusDehnStep 2 a (minus c) :=
      positive (by unfold torusOmega minus at *; dsimp; linarith only [h])
        (by simp only [minus]; omega) (by simp only [minus]; omega)
    have h₂ : TorusDehnStep 2 (minus c) (minus a) :=
      positive (by unfold torusOmega minus at *; dsimp; nlinarith only [h])
        (by simp only [minus]; omega) (by simp only [minus]; omega)
    have h₃ : TorusDehnStep 2 (minus a) c :=
      positive (by unfold torusOmega minus at *; dsimp; linarith only [h])
        (by simp only [minus]; omega) (by simp only [minus]; omega)
    exact ((ReflTransGen.single h₁).tail h₂).tail h₃

theorem flip {a b : Int × Int} (h : torusOmega a b = 1) :
    ReflTransGen (TorusDehnStep 2) a (minus a) := by
  refine (ReflTransGen.single (step 2 h)).tail (positive ?_ ?_ ?_)
  · unfold torusOmega move minus at *; dsimp; nlinarith only [h]
  · simp only [move, minus]; omega
  · simp only [move, minus]; omega

theorem horizontal (r t : Int) : ReflTransGen (TorusDehnStep 2) (r+2*t,1) (r,1) := by
  induction t using Int.induction_on with
  | zero => simpa using (ReflTransGen.refl : ReflTransGen (TorusDehnStep 2) (r,1) (r,1))
  | succ n ih =>
    refine ReflTransGen.trans (b := (r+2*(n : Int),1)) (edge (Or.inl ?_) ?_ (by rfl)) ih
    · simp [torusOmega]; ring
    · dsimp; omega
  | pred n ih =>
    refine ReflTransGen.trans (b := (r+2*(-(n : Int)),1)) (edge (Or.inr ?_) ?_ (by rfl)) ih
    · simp [torusOmega]; ring
    · dsimp; omega

def reps : Finset (Int × Int) := {(1,0), (0,1), (1,1)}

theorem small (x y : Int) (hs : y.natAbs ≤ 1) {b : Int × Int}
    (h : torusOmega (x,y) b = 1) :
    ∃ c ∈ reps, ReflTransGen (TorusDehnStep 2) (x,y) c := by
  have hy : y = 0 ∨ y = 1 ∨ y = -1 := by omega
  have normalize (z : Int) : ∃ c ∈ reps, ReflTransGen (TorusDehnStep 2) (z,1) c := by
    have hz : z = z%2 + 2*(z/2) := by omega
    refine ⟨(z%2,1), ?_, ?_⟩
    · have hr : z%2 = 0 ∨ z%2 = 1 := by omega
      rcases hr with hr | hr <;> simp [reps, hr]
    · convert horizontal (z%2) (z/2) using 1
      exact Prod.ext hz rfl
  rcases hy with rfl | rfl | rfl
  · have hh : x*b.2 = 1 := by simpa [torusOmega] using h
    have hx : x = 1 ∨ x = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hh |>.elim
      (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    rcases hx with rfl | rfl
    · exact ⟨_, by simp [reps], .refl⟩
    · exact ⟨(1,0), by simp [reps], flip h⟩
  · exact normalize x
  · obtain ⟨c, hc, hpath⟩ := normalize (-x)
    exact ⟨c, hc, (flip h).trans hpath⟩

theorem reduce (x y : Int) (b : Int × Int) (h : torusOmega (x,y) b = 1) :
    ∃ c ∈ reps, ReflTransGen (TorusDehnStep 2) (x,y) c := by
  by_cases hs : y.natAbs ≤ 1
  · exact small x y hs h
  let q := b.2 / y + if 0 < y then 1 else 0
  let d : Int × Int := (b.1-q*x, b.2-q*y)
  have hd : torusOmega (x,y) d = 1 := by
    unfold torusOmega d at *; dsimp; linear_combination h
  have he := Int.emod_add_mul_ediv b.2 y
  have hn := Int.emod_nonneg b.2 (show y ≠ 0 by omega)
  have hl := Int.emod_lt_abs b.2 (show y ≠ 0 by omega)
  have hr : b.2 % y ≠ 0 := by
    intro hz
    have hb : b.2 = y * (b.2/y) := by omega
    have hm : y * (x*(b.2/y)-b.1) = 1 := by
      simp only [torusOmega, Prod.fst, Prod.snd] at h
      rw [hb] at h
      linear_combination h
    have hdvd : y ∣ (1 : Int) := ⟨_, hm.symm⟩
    have hnabs : y.natAbs = 1 := by simpa using Int.natAbs_dvd_natAbs.mpr hdvd
    exact hs hnabs.le
  have hlt : (y+2*d.2).natAbs < y.natAbs := by
    have hbnd : b.2 % y < |y| := by simpa only [Int.abs_eq_natAbs] using hl
    apply Int.ofNat_lt.mp
    rw [← Int.abs_eq_natAbs, ← Int.abs_eq_natAbs, abs_lt]
    dsimp [d, q]
    rw [mul_comm y (b.2/y)] at he
    by_cases hpos : 0 < y
    · rw [abs_of_pos hpos] at hbnd ⊢
      simp only [if_pos hpos, add_mul, one_mul]
      omega
    · rw [abs_of_nonpos (le_of_not_gt hpos)] at hbnd ⊢
      simp only [if_neg hpos, add_mul, zero_mul, add_zero]
      omega
  obtain ⟨c, hc, hp⟩ := reduce (x+2*d.1) (y+2*d.2) d ((moved 2 (x,y) d).trans hd)
  exact ⟨c, hc, (ReflTransGen.single (step 2 hd)).trans hp⟩
termination_by y.natAbs

theorem torusTwo (a : Int × Int) (h : Int.gcd a.1 a.2 = 1) :
    ∃ c ∈ reps, ReflTransGen (TorusDehnStep 2) a c := by
  obtain ⟨x,y⟩ := a
  have hz := Int.gcd_eq_gcd_ab x y
  change Int.gcd x y = 1 at h
  rw [h] at hz
  refine reduce x y (-Int.gcdB x y, Int.gcdA x y) ?_
  simp only [torusOmega, Prod.fst, Prod.snd, mul_neg, sub_neg_eq_add]
  exact hz.symm

theorem splitStep {a c : Int × Int} (h : TorusDehnStep 2 a c) :
    ReflTransGen (TorusDehnStep 1) a c := by
  obtain ⟨b, hb, rfl⟩ := h
  suffices ∀ d : Int × Int, torusOmega a d = 1 →
      ReflTransGen (TorusDehnStep 1) a (move 2 a d) by
    rcases hb with hb | hb
    · simpa [move, hb] using this b hb
    · have hh : torusOmega a (minus b) = 1 := by simp [torusOmega, minus] at *; omega
      simpa [move, minus, hb, mul_neg] using this (minus b) hh
  intro d hd
  have hp := (ReflTransGen.single (step 1 hd)).tail (step 1 ((moved 1 a d).trans hd))
  convert hp using 1
  unfold move
  ext <;> dsimp <;> ring

def parity (a : Int × Int) : ZMod 2 × ZMod 2 := (a.1, a.2)

theorem torusParity {a c : Int × Int} (h : ReflTransGen (TorusDehnStep 2) a c) :
    parity a = parity c := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨b, _, rfl⟩ := hs
    exact ih.trans (by simp [parity, show (2 : ZMod 2) = 0 by decide])

theorem torusThree (S : Finset (Int × Int))
    (h : ∀ a : Int × Int, Int.gcd a.1 a.2 = 1 →
      ∃ c ∈ S, ReflTransGen (TorusDehnStep 2) a c) : 3 ≤ S.card := by
  have hsub : reps.image parity ⊆ S.image parity := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    have hg : Int.gcd a.1 a.2 = 1 := by
      simp only [reps, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> decide
    obtain ⟨c, hc, hr⟩ := h a hg
    exact Finset.mem_image.mpr ⟨c, hc, (torusParity hr).symm⟩
  exact (show 3 ≤ (reps.image parity).card by decide).trans
    ((Finset.card_le_card hsub).trans Finset.card_image_le)

theorem genusBound (g : Nat) (S : Finset (Fin g → Int × Int))
    (h : ∀ a, IsPrimitiveH1 g a → ∃ c ∈ S, ReflTransGen (GenusDehnSqStep g) a c) :
    2 ^ (2*g) - 1 ≤ S.card := by
  classical
  let zero : Fin g → ZMod 2 × ZMod 2 := fun _ => (0,0)
  let p : (Fin g → Int × Int) → Fin g → ZMod 2 × ZMod 2 := fun a i => parity (a i)
  have hs : Finset.univ.erase zero ⊆ S.image p := by
    intro z hz
    have hn : z ≠ zero := (Finset.mem_erase.mp hz).1
    have he : ∃ i, z i ≠ (0,0) := by
      by_contra! hc
      exact hn (funext hc)
    obtain ⟨i, hi⟩ := he
    let a : Fin g → Int × Int := fun j => ((z j).1.val, (z j).2.val)
    have ha : IsPrimitiveH1 g a := by
      have hcases : ((z i).1.val : Int) = 1 ∨ ((z i).2.val : Int) = 1 := by
        have h₁ := ZMod.val_lt (z i).1
        have h₂ := ZMod.val_lt (z i).2
        by_contra! hc
        apply hi
        apply Prod.ext
        · have hh : (z i).1.val = 0 := by omega
          simpa [hh] using (ZMod.natCast_zmod_val (z i).1).symm
        · have hh : (z i).2.val = 0 := by omega
          simpa [hh] using (ZMod.natCast_zmod_val (z i).2).symm
      let v : Int × Int := if (a i).1 = 1 then (0,1) else (-1,0)
      refine ⟨fun j => if j = i then v else (0,0), ?_⟩
      unfold genusOmega
      rw [Finset.sum_eq_single i]
      · simp only [if_pos rfl, v]
        change (a i).1 * (if (a i).1 = 1 then (0,1) else (-1,0)).2 -
          (a i).2 * (if (a i).1 = 1 then (0,1) else (-1,0)).1 = 1
        by_cases hv : (a i).1 = 1
        · simp [hv]
        · have hv' : (a i).2 = 1 := hcases.resolve_left hv
          simp [hv, hv']
      · intro j _ hj
        simp [hj]
      · simp
    obtain ⟨c, hc, hr⟩ := h a ha
    have hp : p a = p c := by
      clear hc
      induction hr with
      | refl => rfl
      | tail _ hj ih =>
        refine ih.trans (funext fun i => ?_)
        obtain ⟨b, _, hb⟩ := hj
        simp [p, parity, hb i, show (2 : ZMod 2) = 0 by decide]
    have hz' : p a = z := by
      funext i
      apply Prod.ext <;> simp [p, parity, a, ZMod.natCast_zmod_val]
    exact Finset.mem_image.mpr ⟨c, hc, hp.symm.trans hz'⟩
  have hc := (Finset.card_le_card hs).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_pi_const, Fintype.card_prod, ZMod.card] at hc
  simpa [pow_mul] using hc

end OMA.P_mo_325529

open OMA.P_mo_325529

theorem OMA.solution : type_of% @OMA.S_mo_325529.main := by
  refine ⟨?_, torusTwo, torusThree, genusBound⟩
  intro a ha
  obtain ⟨c, hc, hp⟩ := torusTwo a ha
  have hp' : Relation.ReflTransGen (TorusDehnStep 1) a c := by
    clear hc
    induction hp with
    | refl => exact .refl
    | tail _ hs ih => exact ih.trans (splitStep hs)
  refine hp'.trans ?_
  simp only [reps, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · exact .refl
  · exact Relation.ReflTransGen.single (step 1 (b := (-1,-2)) (by decide)) |>.trans
      (Relation.ReflTransGen.single (step 1 (b := (2,1)) (by decide)))
  · exact Relation.ReflTransGen.single (step 1 (b := (-3,-2)) (by decide)) |>.trans
      (Relation.ReflTransGen.single (step 1 (b := (3,1)) (by decide)))
