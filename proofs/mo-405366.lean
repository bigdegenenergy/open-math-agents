import OMAStatements.S_mo_405366

open OMA.S_mo_405366
open TrivSqZeroExt

namespace OMA.P_mo_405366

abbrev K := ZMod 2
abbrev D := DualNumber K
abbrev A := ↥(Matrix.blockTriangularSubalgebra K D (id : Fin 2 → Fin 2))

instance : Finite D := Finite.of_injective (fun x : D => (x.fst, x.snd)) (fun _ _ h => TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

def ent (a : A) (i j : Fin 2) : D := a.val i j

lemma low (a : A) : ent a 1 0 = 0 := a.property (by decide)

def single (i j : Fin 2) (h : i ≤ j) (d : D) : A :=
  ⟨Matrix.single i j d, Matrix.blockTriangular_single h d⟩

lemma mul_ent (a b : A) (i j : Fin 2) :
    ent (a*b) i j = ent a i 0 * ent b 0 j + ent a i 1 * ent b 1 j := by
  simp [ent, Matrix.mul_apply, Fin.sum_univ_two]

def diag (j : Fin 2) : A →ₐ[K] D where
  toFun a := ent a j j
  map_one' := by simp [ent, Matrix.one_apply]
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' a b := by fin_cases j <;> simp [mul_ent, low]
  commutes' r := by simp [ent, Matrix.algebraMap_matrix_apply]

def phi (j : Fin 2) : A →ₐ[K] K := (TrivSqZeroExt.fstHom K K K).comp (diag j)

lemma idemD (x : D) (h : x*x=x) : x=0 ∨ x=1 := by
  have hs := congrArg TrivSqZeroExt.snd h
  have hf : x.fst = 0 ∨ x.fst = 1 := by
    generalize x.fst = y
    fin_cases y <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases hf with hf | hf
  · left
    apply TrivSqZeroExt.ext hf
    simpa [DualNumber.snd_mul, hf] using hs.symm
  · right
    apply TrivSqZeroExt.ext hf
    have hh : x.snd + x.snd = 0 := by
      generalize x.snd = y
      fin_cases y <;> rfl
    simpa [DualNumber.snd_mul, hf, hh] using hs.symm

lemma conn : IsConnectedAlgebra A := by
  constructor
  · infer_instance
  intro e he hc
  have h01 := congrArg (fun a : A => ent a 0 1) (hc (single 0 0 (by decide) 1))
  have hz : ent e 0 1 = 0 := by
    simpa [mul_ent, ent, single, Matrix.single_apply] using h01.symm
  have hd := congrArg (fun a : A => ent a 0 1) (hc (single 0 1 (by decide) 1))
  have hd' : ent e 0 0 = ent e 1 1 := by
    simpa [mul_ent, ent, single, Matrix.single_apply] using hd
  have hi := idemD (ent e 0 0) (by
    have := congrArg (fun a : A => ent a 0 0) he
    simpa [mul_ent, low] using this)
  rcases hi with hi | hi
  · left
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change ent e i j = 0
    fin_cases i <;> fin_cases j <;> first | exact hi | exact hz | exact low e | exact hd'.symm.trans hi
  · right
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change ent e i j = (1 : Matrix (Fin 2) (Fin 2) D) i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, hi, hz, low, ← hd']

def V (j : Fin 2) := K

def valV (j : Fin 2) (x : V j) : K := x
def mkV (j : Fin 2) (x : K) : V j := x

instance (j : Fin 2) : AddCommGroup (V j) := inferInstanceAs (AddCommGroup K)
instance (j : Fin 2) : Module K (V j) := inferInstanceAs (Module K K)
instance (j : Fin 2) : Module A (V j) := Module.compHom K (phi j).toRingHom
instance (j : Fin 2) : Finite (V j) := inferInstanceAs (Finite K)
instance (j : Fin 2) : Nontrivial (V j) := inferInstanceAs (Nontrivial K)
instance (j : Fin 2) : IsScalarTower K A (V j) where
  smul_assoc r a x := by
    change (phi j (r • a)) * valV j x = r * (phi j a * valV j x)
    rw [map_smul]
    exact mul_assoc _ _ _

lemma indec (j : Fin 2) : IsIndecomposable A (V j) := by
  refine ⟨inferInstance, ?_⟩
  intro P Q _ h
  by_contra! hn
  obtain ⟨x, hx, hx0⟩ := P.ne_bot_iff.mp hn.1
  obtain ⟨y, hy, hy0⟩ := Q.ne_bot_iff.mp hn.2
  have eq : x = y := by
    change valV j x = valV j y
    have hh (z : K) (hz : z ≠ 0) : z = 1 := by fin_cases z <;> first | rfl | exact (hz rfl).elim
    exact (hh _ hx0).trans (hh _ hy0).symm
  have hm : x ∈ P ⊓ Q := ⟨hx, eq ▸ hy⟩
  rw [h, Submodule.mem_bot] at hm
  exact hx0 hm

lemma selfExt (j : Fin 2) : HasNonSplitExt A (V j) (V j) := by
  letI : Module A D := Module.compHom D (diag j).toRingHom
  let i : V j →ₗ[A] D :=
    { toFun := fun x => TrivSqZeroExt.inr x
      map_add' := by intro x y; rfl
      map_smul' := by
        intro a x
        change TrivSqZeroExt.inr (phi j a * valV j x) = diag j a * TrivSqZeroExt.inr (valV j x)
        apply TrivSqZeroExt.ext
        · change (0 : K) = (diag j a).fst * 0
          simp
        · change phi j a * valV j x = (diag j a).fst * valV j x + (diag j a).snd * 0
          simp [phi] }
  let p : D →ₗ[A] V j :=
    { toFun := TrivSqZeroExt.fst
      map_add' := by intro x y; rfl
      map_smul' := by intro a x; rfl }
  refine ⟨D, inferInstance, inferInstance, i, p, ?_, ?_, ?_, ?_⟩
  · intro x y h
    exact congrArg TrivSqZeroExt.snd h
  · intro x
    exact ⟨TrivSqZeroExt.inl x, rfl⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      rfl
    · intro h
      have h' : p x = 0 := h
      change x.fst = (0 : K) at h'
      exact ⟨mkV j x.snd, TrivSqZeroExt.ext h'.symm rfl⟩
  · rintro ⟨s, hs⟩
    let a := single j j le_rfl DualNumber.eps
    have ha : diag j a = DualNumber.eps := by simp [diag, ent, a, single, Matrix.single_apply]
    have hp : (s (mkV j 1)).fst = 1 := LinearMap.congr_fun hs (mkV j 1)
    have hh := s.map_smul a (mkV j 1)
    change s (mkV j (phi j a * 1)) = diag j a * s (mkV j 1) at hh
    have hf : phi j a = 0 := by simp [phi, ha]
    rw [ha, hf, zero_mul, show mkV j 0 = 0 from rfl, map_zero] at hh
    have := congrArg TrivSqZeroExt.snd hh
    simp [DualNumber.snd_mul, hp] at this

lemma cross : ¬ HasNonSplitExt A (V 0) (V 1) := by
  rintro ⟨E, _, _, i, p, _, hp, hex, hn⟩
  let e := single 0 0 (by decide) 1
  have he0 : phi 0 e = 1 := by simp [e, phi, diag, ent, single, Matrix.single_apply]
  have he1 : phi 1 e = 0 := by simp [e, phi, diag, ent, single, Matrix.single_apply]
  obtain ⟨v, hv⟩ := hp (1 : K)
  let w := e • v
  have hw : p w = (1 : K) := by rw [show w = e • v from rfl, map_smul, hv]; change phi 0 e * 1 = 1; simp [he0]
  have kerkill (x : E) (hx : p x = 0) : e • x = 0 := by
    have hm : x ∈ LinearMap.range i := by rw [hex]; exact hx
    obtain ⟨y, rfl⟩ := hm
    rw [← map_smul]
    change i (mkV 1 (phi 1 e * valV 1 y)) = 0
    rw [he1, zero_mul, show mkV 1 0 = 0 from rfl, map_zero]
  have comm (a : A) : e * (a * e) = a * e := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change ent (e * (a * e)) i j = ent (a * e) i j
    fin_cases i <;> fin_cases j <;> simp only [mul_ent, low] <;> simp [e, ent, single, Matrix.single_apply, show a.val 1 0 = 0 from low a]
  have fixed (a : A) : e • (a • w) = a • w := by
    change e • (a • (e • v)) = a • (e • v)
    simp only [← mul_smul, comm]
  let s : V 0 →ₗ[A] E :=
    { toFun := fun x => algebraMap K A (valV 0 x) • w
      map_add' := by
        intro x y
        change algebraMap K A (valV 0 x + valV 0 y) • w = _
        rw [map_add, add_smul]
      map_smul' := by
        intro a x
        have hx : p (a • w - algebraMap K A (phi 0 a) • w) = 0 := by
          simp only [map_sub, map_smul, hw]
          change phi 0 a * 1 - phi 0 (algebraMap K A (phi 0 a)) * 1 = 0
          rw [(phi 0).commutes]
          change phi 0 a * 1 - phi 0 a * 1 = 0
          exact sub_self _
        have hk := kerkill _ hx
        rw [smul_sub, fixed a, fixed (algebraMap K A (phi 0 a)), sub_eq_zero] at hk
        change algebraMap K A (phi 0 a * valV 0 x) • w = a • (algebraMap K A (valV 0 x) • w)
        calc
          _ = algebraMap K A (valV 0 x) • (algebraMap K A (phi 0 a) • w) := by
            rw [mul_comm (phi 0 a) (valV 0 x), map_mul, mul_smul]
          _ = algebraMap K A (valV 0 x) • (a • w) := by rw [hk]
          _ = a • (algebraMap K A (valV 0 x) • w) := by
            rw [← mul_smul, Algebra.commutes, mul_smul] }
  apply hn
  refine ⟨s, ?_⟩
  ext x
  change p (algebraMap K A (valV 0 x) • w) = x
  rw [map_smul, hw]
  change phi 0 (algebraMap K A (valV 0 x)) * 1 = valV 0 x
  rw [mul_one, (phi 0).commutes]
  rfl

end OMA.P_mo_405366

open OMA.P_mo_405366

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405366.main) := by
  intro h
  exact cross (h K A conn (V 0) (V 1) (indec 0) (indec 1) (selfExt 0) (selfExt 1))
