import OMAStatements.S_mo_63626

open OMA.S_mo_63626
open Filter
open scoped Topology

namespace OMA.P_mo_63626

open Equiv Equiv.Perm Nat

lemma prod_bound (s : Multiset ℕ) : s.prod ≤ 2 ^ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.sum_cons, pow_add]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self.le) ih

lemma class_bound {n : ℕ} (hn : 1000000 ≤ n) (p : Perm (Fin n))
    (hp : n ≤ 10 * p.support.card) :
    let C := Nat.card {z : Perm (Fin n) | IsConj p z}
    n.factorial ≤ C ^ 100 ∧ n ^ 2 ≤ C := by
  classical
  let m := p.cycleType.sum
  let r := m / 2
  let q := r / 8
  let C := Nat.card {z : Perm (Fin n) | IsConj p z}
  have hms : m = p.support.card := p.sum_cycleType
  have hm : m ≤ n := by rw [hms]; simpa using p.support.card_le_univ
  have hnm : n ≤ 10 * m := hms ▸ hp
  have hr : r ≤ m := Nat.div_le_self _ _
  have hq : 8 * q ≤ r := by omega
  have hq1 : 320 ≤ q := by omega
  have hq2 : n ≤ q ^ 2 := by
    have hh : n ≤ 320 * q := by omega
    nlinarith
  have aux (s : Multiset ℕ) (hs : ∀ x ∈ s, 2 ≤ x) : 2 * s.card ≤ s.sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha := hs a (by simp)
      have hi := ih (fun x hx => hs x (by simp [hx]))
      simp only [Multiset.card_cons, Multiset.sum_cons]
      omega
  have hc : p.cycleType.card ≤ r := by
    have hh := aux p.cycleType (fun x hx => p.two_le_of_mem_cycleType hx)
    omega
  have hfac : (∏ k ∈ p.cycleType.toFinset, (p.cycleType.count k).factorial) ≤ r.factorial := by
    apply le_trans (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum _ _))
    rw [Multiset.toFinset_sum_count_eq]
    exact Nat.factorial_le hc
  have he := p.card_isConj_mul_eq
  simp only [Fintype.card_fin] at he
  change C * ((n - m).factorial * p.cycleType.prod *
    ∏ k ∈ p.cycleType.toFinset, (p.cycleType.count k).factorial) = n.factorial at he
  have hupper : n.factorial ≤ C * ((n - m).factorial * 2 ^ m * r.factorial) := by
    rw [← he]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (prod_bound _)) hfac)
  have hlow : r.factorial * r ^ r ≤ m.factorial := by
    have hh := Nat.factorial_mul_pow_sub_le_factorial hr
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))) hh
  have hlow' : (n - m).factorial * (r.factorial * r ^ r) ≤ n.factorial := by
    refine le_trans (Nat.mul_le_mul_left _ hlow) ?_
    rw [mul_comm]
    exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial hm)
  have hcancel : r ^ r ≤ C * 2 ^ m := by
    have hh := hlow'.trans hupper
    have hpos : 0 < (n-m).factorial * r.factorial := by positivity
    apply Nat.le_of_mul_le_mul_left (c := (n-m).factorial * r.factorial) _ hpos
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hh
  have htwo : 2 ^ m ≤ 8 ^ r := by
    calc
      2 ^ m ≤ 2 ^ (3*r) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 8 ^ r := by rw [pow_mul]; norm_num
  have hqr : q ^ r ≤ C := by
    apply Nat.le_of_mul_le_mul_left (c := 8 ^ r) _ (by positivity)
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left hq _).trans (hcancel.trans (by simpa [mul_comm] using Nat.mul_le_mul_left C htwo))
  change n.factorial ≤ C ^ 100 ∧ n ^ 2 ≤ C
  constructor
  · calc
      n.factorial ≤ n ^ n := Nat.factorial_le_pow _
      _ ≤ n ^ (50*r) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ (q^2) ^ (50*r) := Nat.pow_le_pow_left hq2 _
      _ = (q^r)^100 := by rw [← pow_mul, ← pow_mul]; congr 1; omega
      _ ≤ C^100 := Nat.pow_le_pow_left hqr _
  · calc
      n^2 ≤ (q^2)^2 := Nat.pow_le_pow_left hq2 _
      _ = q^4 := by rw [← pow_mul]
      _ ≤ q^r := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ C := hqr


lemma commute_of_conj {G : Type*} [Group G] (u v p : G)
    (h : u * p * u⁻¹ = v * p * v⁻¹) :
    (v⁻¹ * u) * p = p * (v⁻¹ * u) := by
  calc
    _ = v⁻¹ * (u * p * u⁻¹) * u := by group
    _ = _ := by rw [h]; group

lemma count_bound {n l : ℕ} {H : Subgroup (Perm (Fin n))}
    (hn : 1000000 ≤ n) (hH : Nat.card H ^ (400*(l+1)) ≤ n.factorial) :
    (Bad (l := l+1) H).ncard * n ≤ n.factorial ^ (l+1) := by
  classical
  let B := ↥(Bad (l := l+1) H)
  letI : Fintype B := Fintype.ofFinite B
  let A := Fin (l+1) → H
  let T := A × A × (Fin l → Perm (Fin n))
  letI : Fintype T := Fintype.ofFinite T
  have hex (x : B) : ∃ a b : A, a ≠ b ∧ conjugatedProduct x.val a = conjugatedProduct x.val b ∧
    ∀ i, n ≤ 10 * ((a i).val * (b i).val⁻¹).support.card := x.prop
  choose a b hab he hs using hex
  let f : B → T := fun x => (a x, b x, fun i => x.val i.castSucc)
  let D := Nat.card H ^ (2*(l+1)) * n
  let F := fun t : T => {x : B // f x = t}
  letI (t : T) : Fintype (F t) := Fintype.ofFinite (F t)
  have hfib (t : T) : Fintype.card (F t) * D ≤ n.factorial := by
    by_cases h : Nonempty (F t)
    · let x₀ : F t := Classical.choice h
      let p := (t.1 (Fin.last l)).val * (t.2.1 (Fin.last l)).val⁻¹
      have hsupport : n ≤ 10*p.support.card := by
        have e := x₀.prop
        change (a x₀.val, b x₀.val, _) = t at e
        dsimp [p]
        rw [← e]
        exact hs x₀.val _
      let C := Nat.card {z : Perm (Fin n) | IsConj p z}
      have hc : n.factorial ≤ C^100 ∧ n^2 ≤ C := class_bound hn p hsupport
      have hHD : (Nat.card H ^ (2*(l+1)))^2 ≤ C := by
        apply (Nat.pow_le_pow_iff_left (by decide : 100 ≠ 0)).mp
        rw [← pow_mul, ← pow_mul]
        rw [show 2*(l+1)*(2*100) = 400*(l+1) by omega]
        exact hH.trans hc.1
      have hDC : D ≤ C := by
        apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
        change (Nat.card H ^ (2*(l+1)) * n)^2 ≤ C^2
        rw [mul_pow]
        simpa only [pow_two] using Nat.mul_le_mul hHD hc.2
      let u (x : F t) : Perm (Fin n) := x.val.val (Fin.last l)
      have hh (x : F t) : u x * p * (u x)⁻¹ =
          (conjugatedProduct t.2.2 (fun i => t.1 i.castSucc))⁻¹ *
            conjugatedProduct t.2.2 (fun i => t.2.1 i.castSucc) := by
        have e := x.prop
        change (a x.val, b x.val, fun i => x.val.val i.castSucc) = t at e
        dsimp [p, u]
        have ea := congrArg (fun v : T => v.1) e
        have eb := congrArg (fun v : T => v.2.1) e
        have et := congrArg (fun v : T => v.2.2) e
        change a x.val = t.1 at ea
        change b x.val = t.2.1 at eb
        change (fun i => x.val.val i.castSucc) = t.2.2 at et
        rw [← ea, ← eb, ← et]
        let L := conjugatedProduct (fun i : Fin l => x.val.val i.castSucc) (fun i => a x.val i.castSucc)
        let R := conjugatedProduct (fun i : Fin l => x.val.val i.castSucc) (fun i => b x.val i.castSucc)
        let v := x.val.val (Fin.last l)
        let aa := (a x.val (Fin.last l)).val
        let bb := (b x.val (Fin.last l)).val
        change v * (aa * bb⁻¹) * v⁻¹ = L⁻¹ * R
        have hx := he x.val
        unfold conjugatedProduct at hx
        rw [List.ofFn_succ', List.ofFn_succ', List.prod_concat, List.prod_concat] at hx
        change L * (v * aa * v⁻¹) = R * (v * bb * v⁻¹) at hx
        calc
          v * (aa * bb⁻¹) * v⁻¹ =
              L⁻¹ * (L * (v * aa * v⁻¹)) * (v * bb * v⁻¹)⁻¹ := by group
          _ = L⁻¹ * R := by rw [hx]; group
      let K := Subgroup.centralizer ({p} : Set (Perm (Fin n)))
      let j (x : F t) : K := ⟨(u x₀)⁻¹ * u x, by
        rw [Subgroup.mem_centralizer_singleton_iff]
        exact commute_of_conj (u x) (u x₀) p ((hh x).trans (hh x₀).symm)⟩
      have hj : Function.Injective j := by
        intro x y e
        have eu : u x = u y := mul_left_cancel (congrArg Subtype.val e)
        apply Subtype.ext
        apply Subtype.ext
        funext i
        refine Fin.lastCases eu (fun k => ?_) i
        exact (congr_fun (congrArg (fun v : T => v.2.2) x.prop) k).trans
          (congr_fun (congrArg (fun v : T => v.2.2) y.prop) k).symm
      have hcard : Fintype.card (F t) ≤ Nat.card K := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_le_of_injective j hj
      have hck : C * Nat.card K = n.factorial := by
        rw [Equiv.Perm.nat_card_centralizer]
        simpa [C, Fintype.card_fin] using p.card_isConj_mul_eq
      exact (Nat.mul_le_mul hcard hDC).trans_eq (by rw [mul_comm]; exact hck)
    · haveI : IsEmpty (F t) := not_nonempty_iff.mp h
      simp
  have hsum : Fintype.card B = ∑ t : T, Fintype.card (F t) := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
  have hall : Fintype.card B * D ≤ Fintype.card T * n.factorial := by
    rw [hsum, Finset.sum_mul]
    simpa using Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => hfib t)
  have hT : Fintype.card T = Nat.card H ^ (2*(l+1)) * n.factorial ^ l := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (A × A × (Fin l → Perm (Fin n))) = _
    rw [Nat.card_prod, Nat.card_prod]
    simp only [Nat.card_prod, Nat.card_eq_fintype_card, A, Fintype.card_pi_const, Fintype.card_perm, Fintype.card_fin, pow_mul, pow_two]
    ring
  rw [hT] at hall
  have hpos : 0 < Nat.card H ^ (2*(l+1)) := Nat.pow_pos Nat.card_pos
  have hfin : Fintype.card B * n ≤ n.factorial ^ (l+1) := by
    apply Nat.le_of_mul_le_mul_left (c := Nat.card H ^ (2*(l+1))) _ hpos
    simpa [D, pow_succ, mul_comm, mul_left_comm, mul_assoc] using hall
  simpa [B, Set.ncard, Nat.card_eq_fintype_card] using hfin

end OMA.P_mo_63626

open OMA.P_mo_63626

theorem OMA.solution : type_of% @OMA.S_mo_63626.main := by
  classical
  intro l H hH
  cases l with
  | zero =>
    have h (n : ℕ) : Bad (l := 0) (H n) = ∅ := by
      ext g
      simp only [Bad, Set.mem_setOf_eq, Set.mem_empty_iff_false]
      constructor
      · rintro ⟨a,b,hab,_⟩
        exact hab (Subsingleton.elim _ _)
      · exact False.elim
    simp [h]
  | succ l =>
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    · exact Eventually.of_forall fun _ => by positivity
    · filter_upwards [hH (400*(l+1)), eventually_ge_atTop (1000000 : ℕ)] with n h hn
      have hh := count_bound hn h
      have hx : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      change _ ≤ (n : ℝ)⁻¹
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hx]
      exact_mod_cast (by simpa using hh)
