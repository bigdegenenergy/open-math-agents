import OMAStatements.S_mo_288054
import Mathlib.Tactic

open OMA.S_mo_288054

namespace OMA.P_mo_288054

theorem stasheff_vanish (A : AbGroup) (m : List A.carrier → A.carrier)
    (xs : List A.carrier)
    (h : ∀ r s : Nat, 0 < s → r + s ≤ xs.length →
      m (xs.take r ++ [m ((xs.drop r).take s)] ++ xs.drop (r+s)) = A.zero) :
    stasheffSum A m xs = A.zero := by
  have hi (r s : Nat) (hrs : r + s ≤ xs.length) :
      stasheffInner A m xs r s = A.zero := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [stasheffInner, ih (by omega), h r (s+1) (by omega) hrs, A.zero_add]
      have hn : A.neg A.zero = A.zero := by
        simpa only [A.add_zero] using A.neg_add_cancel A.zero
      simp [signMul, hn]
  have ho (r : Nat) (hr : r ≤ xs.length) : stasheffOuter A m xs r = A.zero := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [stasheffOuter, ih (by omega), hi r _ (by omega), A.zero_add]
  exact ho _ (Nat.le_refl _)

theorem dg_zero (D : DgAlg) (xs : List D.G.A.carrier)
    (h : D.G.A.zero ∈ xs) : dgOp D xs = D.G.A.zero := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
  · simp at h
  · simpa [dgOp, (List.mem_singleton.mp h).symm] using D.d_zero
  · simp at h
    rcases h with h | h
    · simpa [dgOp, ← h] using D.mul_zero_left y
    · simpa [dgOp, ← h] using D.mul_zero_right x
  · rfl

theorem dg_cut (D : DgAlg) (xs : List D.G.A.carrier)
    (h : 2 < xs.length) : dgOp D xs = D.G.A.zero := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> first | rfl | simp at h

theorem dg_degree (D : DgAlg) (ds : List Int) (xs : List D.G.A.carrier)
    (h : HasDegrees D.G ds xs) :
    D.G.inDeg (listSum ds + 2 - (xs.length : Int)) (dgOp D xs) := by
  by_cases hc : 2 < xs.length
  · rw [dg_cut D xs hc]
    exact D.G.zero_inDeg _
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
  · exact D.G.zero_inDeg _
  · rcases ds with _ | ⟨d, _ | ⟨e, es⟩⟩ <;> simp [HasDegrees] at h
    convert D.d_deg d x h using 1 <;> simp [listSum, dgOp] <;> omega
  · rcases ds with _ | ⟨d, _ | ⟨e, _ | ⟨f, fs⟩⟩⟩ <;> simp [HasDegrees] at h
    simpa [listSum, dgOp] using D.mul_deg d e x y h.1 h.2
  · simp at hc

theorem dg_stasheff (D : DgAlg) (xs : List D.G.A.carrier) (h : 1 ≤ xs.length) :
    stasheffSum D.G.A (dgOp D) xs = D.G.A.zero := by
  by_cases hc : 3 < xs.length
  · apply stasheff_vanish
    intro r s hs hrs
    by_cases hs2 : 2 < s
    · have hlen : ((xs.drop r).take s).length = s := by
        simp [List.length_take, List.length_drop, min_eq_left (by omega : s ≤ xs.length - r)]
      have hinner : dgOp D ((xs.drop r).take s) = D.G.A.zero :=
        dg_cut D _ (by rw [hlen]; exact hs2)
      rw [hinner]
      apply dg_zero
      simp
    · apply dg_cut
      simp only [List.length_append, List.length_take, List.length_cons, List.length_nil,
        List.length_drop]
      rw [min_eq_left (by omega : r ≤ xs.length)]
      omega
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, ws⟩⟩⟩⟩
  · simp at h
  · simp [stasheffSum, stasheffOuter, stasheffInner, signMul, dgOp, D.G.A.zero_add, D.d_sq]
  · simp [stasheffSum, stasheffOuter, stasheffInner, signMul, dgOp, D.G.A.zero_add,
      D.leibniz, ← D.G.A.add_assoc, D.G.A.neg_add_cancel]
    rw [D.G.A.add_comm, D.G.A.neg_add_cancel]
  · have hn : D.G.A.neg D.G.A.zero = D.G.A.zero := by
      simpa only [D.G.A.add_zero] using D.G.A.neg_add_cancel D.G.A.zero
    simp [stasheffSum, stasheffOuter, stasheffInner, signMul, dgOp, D.G.A.zero_add,
      D.G.A.add_zero, D.d_zero, hn, D.mul_assoc, D.G.A.neg_add_cancel]
  · simp at hc

theorem degree_estimate (G : GradedAb) (P : Int → Prop) (ds : List Int)
    (xs : List G.A.carrier) (h : HasDegrees G ds xs) (hz : G.A.zero ∉ xs)
    (hp : ∀ d x, G.inDeg d x → x ≠ G.A.zero → P d) :
    ds.length = xs.length ∧ ∀ d ∈ ds, P d := by
  induction ds generalizing xs with
  | nil => cases xs <;> simp_all [HasDegrees]
  | cons d ds ih =>
    cases xs with
    | nil => simp [HasDegrees] at h
    | cons x xs =>
      simp only [HasDegrees, List.mem_cons, not_or] at h hz
      obtain ⟨hl, hp'⟩ := ih xs h.2 hz.2
      exact ⟨by simp [hl], fun e he => (List.mem_cons.mp he).elim
        (fun he' => he'.symm ▸ hp d x h.1 (Ne.symm hz.1)) (hp' e)⟩

theorem sum_lower (ds : List Int) (a : Int) (h : ∀ d ∈ ds, a ≤ d) :
    (ds.length : Int) * a ≤ listSum ds := by
  induction ds with
  | nil => simp [listSum]
  | cons d ds ih =>
    have hd := h d (by simp)
    have ht := ih (fun e he => h e (by simp [he]))
    simp only [List.length_cons, Nat.cast_succ, add_mul, one_mul, listSum]
    omega

theorem sum_upper (ds : List Int) (b : Int) (h : ∀ d ∈ ds, d ≤ b) :
    listSum ds ≤ (ds.length : Int) * b := by
  induction ds with
  | nil => simp [listSum]
  | cons d ds ih =>
    have hd := h d (by simp)
    have ht := ih (fun e he => h e (by simp [he]))
    simp only [List.length_cons, Nat.cast_succ, add_mul, one_mul, listSum]
    omega

theorem prod_zero (xs : List (Int × Int)) (p : Int × Int)
    (h : p ∈ xs) (hp : p.1 = 0) : prodFst xs = 0 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [prodFst, hp]
    · simp [prodFst, ih h]

theorem massey_zero (xs : List (Int × Int)) (p : Int × Int)
    (h : p ∈ xs) (hp : p.1 = 0) : infMasseyOp xs = (0, 0) := by
  simp [infMasseyOp, prod_zero xs p h hp]

theorem massey_fst (xs : List (Int × Int)) : (infMasseyOp xs).1 = 0 := by
  simp [infMasseyOp, apply_ite Prod.fst]

theorem massey_degree_sum (ds : List Int) (xs : List (Int × Int))
    (h : HasDegrees deg12Graded ds xs) (hp : prodFst xs ≠ 0) :
    listSum ds = (xs.length : Int) := by
  induction ds generalizing xs with
  | nil => cases xs <;> simp_all [HasDegrees, listSum]
  | cons d ds ih =>
    cases xs with
    | nil => simp [HasDegrees] at h
    | cons x xs =>
      obtain ⟨hd, ht⟩ := h
      have hx : x.1 ≠ 0 := fun hh => hp (by simp [prodFst, hh])
      have hh : d = 1 := by
        rcases hd with ⟨hd, _⟩ | ⟨_, hh⟩ | ⟨hh, _⟩
        · exact hd
        · exact (hx hh).elim
        · exact (hx hh).elim
      have htail := ih xs ht (fun hz => hp (by simp [prodFst, hz]))
      simp [listSum, hh, htail, add_comm]

theorem massey_rep (n : Nat) : prodFst (List.replicate n ((1 : Int), (0 : Int))) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, prodFst, ih]

theorem rep_degrees (n : Nat) :
    HasDegrees deg12Graded (List.replicate n 1) (List.replicate n ((1 : Int), (0 : Int))) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    simp only [List.replicate_succ, HasDegrees]
    exact ⟨Or.inl ⟨rfl, rfl⟩, ih⟩

end OMA.P_mo_288054

open OMA.P_mo_288054

theorem OMA.solution : type_of% @OMA.S_mo_288054.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D
    refine ⟨dg_degree D, dg_stasheff D, ?_⟩
    intro a b hab
    let B : AInfAlg D.G := ⟨dgOp D, dg_zero D, dg_degree D, dg_stasheff D⟩
    have hcut : IsAFinCutoff B 2 := fun _ xs _ hx => dg_cut D xs hx
    exact ⟨B, rfl, hcut, ⟨⟨a,b,hab⟩, ⟨2,hcut⟩⟩⟩
  · intro G B a b ha hb
    have hcut (ds xs) (h : HasDegrees G ds xs)
        (hlen : b < (xs.length : Int) * (a - 1) + 2) : B.m xs = G.A.zero := by
      by_cases hz : G.A.zero ∈ xs
      · exact B.m_zero_arg xs hz
      obtain ⟨hl, hs⟩ := degree_estimate G (fun d => a ≤ d) ds xs h hz
        (fun d x hd hx => le_of_not_gt (fun hd' => hx (hb d x (Or.inl hd') hd)))
      have hh := sum_lower ds a hs
      rw [hl] at hh
      apply hb _ _ (Or.inr _) (B.m_deg ds xs h)
      rw [mul_sub, mul_one] at hlen
      omega
    refine ⟨hcut, ⟨⟨a,b,hb⟩, b.toNat, ?_⟩⟩
    intro ds xs hd hx
    apply hcut ds xs hd
    have hn : b < (xs.length : Int) := by omega
    have hm : (xs.length : Int) * 1 ≤ (xs.length : Int) * (a - 1) :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    simp only [mul_one] at hm
    omega
  · intro G B a b hb hab
    have hcut (ds xs) (h : HasDegrees G ds xs)
        (hlen : 2 - (xs.length : Int) * (1 - b) < a) : B.m xs = G.A.zero := by
      by_cases hz : G.A.zero ∈ xs
      · exact B.m_zero_arg xs hz
      obtain ⟨hl, hs⟩ := degree_estimate G (fun d => d ≤ b) ds xs h hz
        (fun d x hd hx => le_of_not_gt (fun hd' => hx (hab d x (Or.inr hd') hd)))
      have hh := sum_upper ds b hs
      rw [hl] at hh
      apply hab _ _ (Or.inl _) (B.m_deg ds xs h)
      rw [mul_sub, mul_one] at hlen
      omega
    refine ⟨hcut, ⟨⟨a,b,hab⟩, (2-a).toNat, ?_⟩⟩
    intro ds xs hd hx
    apply hcut ds xs hd
    have hn : 2 - a < (xs.length : Int) := by omega
    have hm : (xs.length : Int) * 1 ≤ (xs.length : Int) * (1 - b) :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    simp only [mul_one] at hm
    omega
  · let B : AInfAlg deg12Graded := {
      m := infMasseyOp
      m_zero_arg := fun xs h => massey_zero xs (0,0) h rfl
      m_deg := by
        intro ds xs
        change List (Int × Int) at xs
        intro h
        by_cases hs : xs.length < 2
        · rw [infMasseyOp, if_pos hs]
          exact deg12Graded.zero_inDeg _
        by_cases hz : prodFst xs = 0
        · rw [infMasseyOp, if_neg hs, hz]
          exact deg12Graded.zero_inDeg _
        refine Or.inr (Or.inl ⟨?_, massey_fst xs⟩)
        change listSum ds + 2 - Int.ofNat xs.length = 2
        rw [massey_degree_sum ds xs h hz]
        change Int.ofNat xs.length + 2 - Int.ofNat xs.length = 2
        exact add_sub_cancel_left _ _
      stasheff := by
        intro xs _
        apply stasheff_vanish
        intro r s _ _
        apply massey_zero _ (infMasseyOp ((xs.drop r).take s))
        · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))))
        · exact massey_fst _ }
    refine ⟨B, rfl, fun x => rfl, ?_, ?_⟩
    · intro d x hd hx
      rcases hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, h'⟩
      · omega
      · omega
      · exact Prod.ext h h'
    · rintro ⟨_, N, hN⟩
      let xs : List (Int × Int) := List.replicate (N+2) (1,0)
      have hlength : N < xs.length := by simp [xs]
      have h := hN (List.replicate (N+2) 1) xs (rep_degrees (N+2)) hlength
      change infMasseyOp xs = (0,0) at h
      have hl : ¬ xs.length < 2 := by simp [xs]
      rw [infMasseyOp, if_neg hl, show prodFst xs = 1 from massey_rep _] at h
      exact Int.one_ne_zero (congrArg Prod.snd h)
