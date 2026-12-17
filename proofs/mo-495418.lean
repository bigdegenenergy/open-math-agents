import OMAStatements.S_mo_495418
import Mathlib

open OMA.S_mo_495418

namespace OMA.P_mo_495418

lemma intDot_eq : ∀ {r : Nat} (u v : Fin r → Int), intDot u v = ∑ i, u i * v i
  | 0, u, v => by simp [intDot]
  | r + 1, u, v => by rw [intDot, intDot_eq, Fin.sum_univ_castSucc]

lemma le_finMaxNat : ∀ {m : Nat} (f : Fin m → Nat) (i : Fin m), f i ≤ finMaxNat f
  | 0, _, i => i.elim0
  | m + 1, f, i => by
    simp only [finMaxNat]
    cases i using Fin.lastCases with
    | last => exact le_max_right _ _
    | cast j => exact le_trans (le_finMaxNat (fun i => f i.castSucc) j) (le_max_left _ _)

lemma finMaxNat_le : ∀ {m : Nat} (f : Fin m → Nat) (B : Nat), (∀ i, f i ≤ B) → finMaxNat f ≤ B
  | 0, _, B, _ => by simp [finMaxNat]
  | m + 1, f, B, h => by
    simp only [finMaxNat]
    exact max_le (finMaxNat_le _ B (fun i => h _)) (h _)

lemma finMaxNat_mul : ∀ {m : Nat} (f : Fin m → Nat) (c : Nat),
    finMaxNat (fun i => c * f i) = c * finMaxNat f
  | 0, _, c => by simp [finMaxNat]
  | m + 1, f, c => by
    simp only [finMaxNat]
    rw [finMaxNat_mul (fun i => f i.castSucc) c, Nat.mul_max_mul_left]

lemma sq_bound (x : Int) : x ≤ x * x ∧ -x ≤ x * x := by
  rcases le_or_gt x 0 with h | h
  · constructor <;> nlinarith
  · constructor <;> nlinarith

def toGroup {G : Type} (grp : Grp G) : Group G :=
  @Group.ofLeftAxioms G ⟨grp.mul⟩ ⟨grp.inv⟩ ⟨grp.one⟩ grp.mul_assoc grp.one_mul grp.mul_left_inv

lemma hypIso_Q (u v : Int × Int × Int) : Qindef (hypIso u) (hypIso v) = Qindef u v := by
  obtain ⟨a, b, c⟩ := u
  obtain ⟨d, e, f⟩ := v
  simp only [Qindef, hypIso]
  ring

lemma iter_pos (v0 : Int × Int × Int) (h1 : 0 ≤ v0.1) (h2 : 0 ≤ v0.2.1) (h3 : 0 < v0.2.2) :
    ∀ k : Nat, 0 ≤ (iterHyp k v0).1 ∧ 0 ≤ (iterHyp k v0).2.1 ∧ 0 < (iterHyp k v0).2.2
  | 0 => ⟨h1, h2, h3⟩
  | k + 1 => by
    obtain ⟨a, b, c⟩ := iter_pos v0 h1 h2 h3 k
    simp only [iterHyp, hypIso]
    refine ⟨by omega, by omega, by omega⟩

end OMA.P_mo_495418

open OMA.P_mo_495418

theorem OMA.solution : type_of% @OMA.S_mo_495418.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro m r L c v
    unfold thurstonNorm
    have : ∀ i, (intDot (L i) (fun j => c * v j)).natAbs = c.natAbs * (intDot (L i) v).natAbs := by
      intro i
      rw [intDot_eq, intDot_eq, ← Int.natAbs_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => by ring)
    simp only [this]
    exact finMaxNat_mul _ _
  · intro m r L u v
    unfold thurstonNorm
    apply finMaxNat_le
    intro i
    have h : intDot (L i) (fun j => u j + v j) = intDot (L i) u + intDot (L i) v := by
      rw [intDot_eq, intDot_eq, intDot_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [h]
    refine le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ?_ ?_)
    · exact le_finMaxNat (fun i => (intDot (L i) u).natAbs) i
    · exact le_finMaxNat (fun i => (intDot (L i) v).natAbs) i
  · intro m r L C hnd ⟨f, hinj, hb⟩
    let F : Nat → (Fin m → Int) := fun k i => intDot (L i) (f k)
    have hFinj : Function.Injective F := by
      intro a b hab
      apply hinj
      have h0 : thurstonNorm L (fun i => f a i - f b i) = 0 := by
        apply Nat.eq_zero_of_le_zero
        apply finMaxNat_le
        intro i
        have hi := congrFun hab i
        simp only [F] at hi
        have : intDot (L i) (fun j => f a j - f b j) = intDot (L i) (f a) - intDot (L i) (f b) := by
          rw [intDot_eq, intDot_eq, intDot_eq, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [this, hi, sub_self]
        rfl
      have := hnd _ h0
      funext j
      have := congrFun this j
      linarith
    have hsub : Set.range F ⊆ Set.Icc (fun _ => -(C : Int)) (fun _ => (C : Int)) := by
      rintro _ ⟨k, rfl⟩
      have hk := hb k
      constructor <;> intro i
      · have h1 := le_trans (le_finMaxNat (fun i => (intDot (L i) (f k)).natAbs) i) hk
        have h2 : ((intDot (L i) (f k)).natAbs : Int) ≤ C := by exact_mod_cast h1
        rw [Int.natCast_natAbs] at h2
        simp only [F]
        linarith [neg_abs_le (intDot (L i) (f k))]
      · have h1 := le_trans (le_finMaxNat (fun i => (intDot (L i) (f k)).natAbs) i) hk
        have h2 : ((intDot (L i) (f k)).natAbs : Int) ≤ C := by exact_mod_cast h1
        rw [Int.natCast_natAbs] at h2
        simp only [F]
        linarith [le_abs_self (intDot (L i) (f k))]
    exact Set.infinite_range_of_injective hFinj ((Set.finite_Icc _ _).subset hsub)
  · intro u v
    simp only [Qindef]
    ring
  · intro v
    obtain ⟨a, b, c⟩ := v
    simp only [hypIso, hypIsoInv, Prod.mk.injEq]
    refine ⟨⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩⟩
  · exact hypIso_Q
  · intro v0 h1 h2 h3
    constructor
    · intro k
      induction k with
      | zero => rfl
      | succ k ih => simp only [iterHyp]; rw [hypIso_Q]; exact ih
    · have hmono : StrictMono (fun k => (iterHyp k v0).2.2) := by
        apply strictMono_nat_of_lt_succ
        intro k
        obtain ⟨a, b, c⟩ := iter_pos v0 h1 h2 h3 k
        simp only [iterHyp, hypIso]
        omega
      intro i j hij
      exact hmono.injective (congrArg (fun w => w.2.2) hij)
  · intro C ⟨f, hinj, hb⟩
    have hsub : Set.range f ⊆ Set.Icc (-(C : Int), -(C : Int), -(C : Int)) ((C : Int), (C : Int), (C : Int)) := by
      rintro _ ⟨k, rfl⟩
      have hk := hb k
      simp only [Qpos] at hk
      have hx := sq_bound (f k).1
      have hy := sq_bound (f k).2.1
      have hz := sq_bound (f k).2.2
      have px := mul_self_nonneg (f k).1
      have py := mul_self_nonneg (f k).2.1
      have pz := mul_self_nonneg (f k).2.2
      simp only [Set.mem_Icc, Prod.le_def]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> linarith
    exact Set.infinite_range_of_injective (fun i j h => hinj i j h) ((Set.finite_Icc _ _).subset hsub)
  · intro G grp psi g0 hadd hcyc hinj
    letI := toGroup grp
    have hnat : ∀ n : Nat, gPowNat grp g0 n = g0 ^ n := by
      intro n
      induction n with
      | zero => rw [pow_zero]; rfl
      | succ n ih => rw [pow_succ, ← ih]; rfl
    have hpow : ∀ k : Int, gPow grp g0 k = g0 ^ k := by
      intro k
      cases k with
      | ofNat n =>
        show gPowNat grp g0 n = g0 ^ (Int.ofNat n)
        rw [Int.ofNat_eq_coe, zpow_natCast, hnat]
      | negSucc n =>
        show grp.inv (gPowNat grp g0 (n + 1)) = g0 ^ (Int.negSucc n)
        rw [zpow_negSucc, hnat]
        rfl
    choose φ hφ using hcyc
    have hφadd : ∀ x y, φ (x + y) = φ x + φ y := by
      rintro ⟨a, b⟩ ⟨c, d⟩
      apply hinj
      rw [Prod.mk_add_mk, ← hφ, hadd, hφ, hφ, hpow, hpow, hpow, zpow_add]
      rfl
    let Φ : Int × Int →+ Int := AddMonoidHom.mk' φ hφadd
    by_cases h : φ (1, 0) = 0 ∧ φ (0, 1) = 0
    · refine ⟨(1, 0), by simp, ?_⟩
      rw [hφ, h.1, hpow, zpow_zero]
      rfl
    · refine ⟨(φ (0, 1), -φ (1, 0)), ?_, ?_⟩
      · intro he
        simp only [Prod.mk.injEq, neg_eq_zero] at he
        exact h ⟨he.2, he.1⟩
      · have hw : (φ (0, 1), -φ (1, 0)) = φ (0, 1) • ((1 : Int), (0 : Int)) + (-φ (1, 0)) • ((0 : Int), (1 : Int)) := by
          ext <;> simp
        have h0 : φ (φ (0, 1), -φ (1, 0)) = 0 := by
          show Φ (φ (0, 1), -φ (1, 0)) = 0
          rw [hw, map_add, map_zsmul, map_zsmul]
          show φ (0, 1) • φ (1, 0) + (-φ (1, 0)) • φ (0, 1) = 0
          simp only [smul_eq_mul]
          ring
        rw [hφ, h0, hpow, zpow_zero]
        rfl
