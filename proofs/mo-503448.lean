import OMAStatements.S_mo_503448
import Mathlib

open OMA.S_mo_503448

namespace OMA.P_mo_503448

def W (p : ℕ) (k : ℤ) (x : ZP) (B : ℤ) : Prop :=
  ∃ r : ℕ, B ≤ k * ((r : ℤ) - x.2) ∧ (p : ℤ)^r ∣ x.1

lemma W.mono {p k x a b} (h : W p k x b) (hab : a ≤ b) : W p k x a :=
  let ⟨r, hr, hd⟩ := h; ⟨r, hab.trans hr, hd⟩

lemma W.zero {p : ℕ} {k B : ℤ} (hk : 1 ≤ k) {x : ZP} (hx : x.1 = 0) : W p k x B := by
  refine ⟨(max B 0 + x.2 : ℤ).toNat, ?_, by rw [hx]; exact dvd_zero _⟩
  rw [Int.toNat_of_nonneg (by positivity)]
  simpa using (le_max_left B 0).trans
    (show max B 0 ≤ k * max B 0 by nlinarith [le_max_right B (0 : ℤ)])

lemma W.val {p : ℕ} {x : ZP} {k : ℤ} (hk : 1 ≤ k) (v n : ℤ) (h : PadicValGe p x v) :
    W p k x (k * v + n - n) := by
  rcases h with hz | ⟨r, hr, hd⟩
  · exact W.zero hk hz
  · exact ⟨r, by linarith [mul_le_mul_of_nonneg_left (show v ≤ (r : ℤ) - x.2 by omega) (by omega : 0 ≤ k)], by exact_mod_cast hd⟩

lemma W.unpack {p k x b} (h : W p k x b) :
    ∃ v : ℤ, PadicValGe p x v ∧ b ≤ k * v := by
  obtain ⟨r, hr, hd⟩ := h
  exact ⟨(r : ℤ) - x.2, Or.inr ⟨r, by omega, by exact_mod_cast hd⟩, hr⟩

lemma W.add {p k x y b} (hx : W p k x b) (hy : W p k y b) : W p k (zpAdd p x y) b := by
  obtain ⟨r, hr, hd⟩ := hx
  obtain ⟨s, hs, he⟩ := hy
  simp only [W, zpAdd, Nat.cast_add, Nat.cast_pow]
  refine ⟨min (r + y.2) (s + x.2), ?_, dvd_add ?_ ?_⟩
  · rcases le_total (r + y.2) (s + x.2) with h | h
    · rw [min_eq_left h, Nat.cast_add]; convert hr using 2 <;> ring
    · rw [min_eq_right h, Nat.cast_add]; convert hs using 2 <;> ring
  · refine (pow_dvd_pow (p : ℤ) (min_le_left ..)).trans ?_
    rw [pow_add]; exact mul_dvd_mul hd (dvd_refl _)
  · refine (pow_dvd_pow (p : ℤ) (min_le_right ..)).trans ?_
    rw [pow_add]; exact mul_dvd_mul he (dvd_refl _)

lemma W.neg {p k x b} (h : W p k x b) : W p k (zpNeg x) b := by
  obtain ⟨r, hr, hd⟩ := h
  exact ⟨r, hr, dvd_neg.mpr hd⟩

lemma W.mul {p k x y a b} (hx : W p k x a) (hy : W p k y b) : W p k (zpMul x y) (a + b) := by
  obtain ⟨r, hr, hd⟩ := hx
  obtain ⟨s, hs, he⟩ := hy
  refine ⟨r + s, ?_, by simpa only [zpMul, pow_add] using mul_dvd_mul hd he⟩
  simp only [zpMul, Nat.cast_add]
  linarith only [hr, hs, show k * ((r : ℤ) + s - (x.2 + y.2 : ℤ)) =
    k * (r - x.2) + k * (s - y.2) by ring]

def At (p : ℕ) (k d : ℤ) (F : FSeries) (n : ℕ) (B : ℤ) :=
  W p k (F n) (B - d * n)

def Tail (p : ℕ) (k d : ℤ) (F : FSeries) :=
  ∀ B : ℤ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → At p k d F n B

lemma tate (p : ℕ) (F : FSeries) : IsTate p F ↔ Tail p 1 0 F := by
  simp only [IsTate, Tail, At, zero_mul, sub_zero]
  apply forall_congr'; intro B
  apply exists_congr; intro N
  apply forall_congr'; intro n
  apply imp_congr_right; intro _
  exact ⟨fun h => by simpa using W.val (p := p) (k := 1) le_rfl B 0 h,
    fun h => let ⟨v, hv, hb⟩ := h.unpack
             match hv with
             | Or.inl hz => Or.inl hz
             | Or.inr ⟨r, hr, hd⟩ => Or.inr ⟨r, by omega, hd⟩⟩

lemma disk (p : ℕ) (F : FSeries) :
    IsOpenDisk p F ↔ ∀ k : ℕ, 1 ≤ k → Tail p k 1 F := by
  simp only [IsOpenDisk, Tail, At, one_mul]
  constructor <;> intro h k hk B <;> obtain ⟨N, hN⟩ := h k hk B <;> refine ⟨N, fun n hn => ?_⟩
  · obtain ⟨v, hv, hb⟩ := hN n hn
    exact (W.val (by exact_mod_cast hk) v 0 hv).mono (by linarith)
  · obtain ⟨v, hv, hb⟩ := (hN n hn).unpack
    exact ⟨v, hv, by linarith⟩

lemma lower (p : ℕ) (k d : ℤ) (F : FSeries) (h : Tail p k d F) :
    ∃ B : ℤ, ∀ n, At p k d F n B := by
  obtain ⟨N, hN⟩ := h 0
  suffices ∃ B : ℤ, B ≤ 0 ∧ ∀ n < N, At p k d F n B by
    obtain ⟨B, hB, hh⟩ := this
    exact ⟨B, fun n => if hn : n < N then hh n hn else (hN n (by omega)).mono (by linarith)⟩
  clear h hN
  induction N with
  | zero => exact ⟨0, le_rfl, fun _ hn => by omega⟩
  | succ N ih =>
    obtain ⟨B, hB, hh⟩ := ih
    let C := d * (N : ℤ) + k * (0 - (F N).2)
    refine ⟨min B C, (min_le_left ..).trans hB, fun n hn => ?_⟩
    rcases lt_or_ge n N with hn' | hn'
    · exact (hh n hn').mono (by linarith [min_le_left B C])
    · have : n = N := by omega
      subst n
      exact ⟨0, by dsimp [C] at *; linarith [min_le_right B C], by simp⟩

lemma sumW {p : ℕ} {k B : ℤ} {g : ℕ → ZP} (hk : 1 ≤ k) (j : ℕ)
    (h : ∀ i < j, W p k (g i) B) : W p k (zpSum p g j) B := by
  induction j with
  | zero => exact W.zero hk rfl
  | succ j ih => exact (ih fun i hi => h i (by omega)).add (h j (by omega))

lemma closure {p : ℕ} {k d : ℤ} (hk : 1 ≤ k) {F G : FSeries}
    (hf : Tail p k d F) (hg : Tail p k d G) :
    Tail p k d (fsAdd p F G) ∧ Tail p k d (fsNeg F) ∧ Tail p k d (fsMul p F G) := by
  refine ⟨fun B => ?_, fun B => ?_, fun B => ?_⟩
  · obtain ⟨N, hN⟩ := hf B
    obtain ⟨M, hM⟩ := hg B
    exact ⟨max N M, fun n hn => (hN n (le_max_left .. |>.trans hn)).add (hM n (le_max_right .. |>.trans hn))⟩
  · obtain ⟨N, hN⟩ := hf B
    exact ⟨N, fun n hn => (hN n hn).neg⟩
  · obtain ⟨A, hA⟩ := lower p k d F hf
    obtain ⟨C, hC⟩ := lower p k d G hg
    obtain ⟨N, hN⟩ := hf (B - C)
    obtain ⟨M, hM⟩ := hg (B - A)
    refine ⟨N + M, fun n hn => sumW hk (n + 1) fun i hi => ?_⟩
    have he : (i : ℤ) + ((n - i : ℕ) : ℤ) = n := by omega
    rcases le_or_gt N i with h | h
    · exact ((hN i h).mul (hC (n-i))).mono (by rw [← he]; ring_nf; rfl)
    · exact ((hA i).mul (hM (n-i) (by omega))).mono (by rw [← he]; ring_nf; rfl)

def sol (p : ℕ) (z : ℕ → FSeries) : ℕ → FSeries
  | n, 0 => z n 0
  | n, m+1 => zpAdd p (z n (m+1)) (sol p z (n+1) m)

lemma cancel (p : ℕ) (x y : ZP) : zpEq p (zpSub p (zpAdd p x y) y) x := by
  simp [zpEq, zpSub, zpAdd, zpNeg, pow_add, Nat.cast_pow]
  ring

lemma sol_eq (p : ℕ) (z : ℕ → FSeries) (n : ℕ) : fsEq p (shiftOp p (sol p z) n) (z n) := by
  intro m
  cases m with
  | zero => simp [shiftOp, sol, fsShift, zpZero, zpEq, zpSub, zpAdd, zpNeg]
  | succ m => exact cancel p _ _

lemma sol_bound {p : ℕ} {k B : ℤ} {z : ℕ → FSeries}
    (h : ∀ n m, At p k 1 (z n) m B) (m n : ℕ) :
    At p k 1 (sol p z n) m B := by
  induction m generalizing n with
  | zero => exact h n 0
  | succ m ih => exact (h n (m+1)).add ((ih (n+1)).mono (by push_cast; linarith))

lemma weight_half {p : ℕ} {k B : ℤ} {x : ZP} {m : ℕ}
    (h : W p (2*k) x (B - m)) (T : ℤ) (hm : 2*T ≤ B + m) : W p k x (T - m) := by
  obtain ⟨r, hr, hd⟩ := h
  exact ⟨r, by linarith, hd⟩

lemma no_unit_div {p : ℕ} (hp : 2 ≤ p) {r : ℕ} (hr : 0 < r) :
    ¬ (p : ℤ)^r ∣ (1 : ℤ) := by
  intro h
  have hd : (p : ℤ) ∣ 1 := (pow_one (p : ℤ) ▸ pow_dvd_pow (p : ℤ) (show 1 ≤ r by omega)).trans h
  have := Int.le_of_dvd (by decide : 0 < (1 : ℤ)) hd
  omega

end OMA.P_mo_503448

open OMA.P_mo_503448

theorem OMA.solution : type_of% @OMA.S_mo_503448.main := by
  intro p hp
  have hp0 : (p : ℤ) ≠ 0 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F G hF hG
    obtain ⟨a,b,c⟩ := closure (k := 1) (d := 0) le_rfl ((tate p F).mp hF) ((tate p G).mp hG)
    exact ⟨(tate ..).mpr a, (tate ..).mpr b, (tate ..).mpr c⟩
  · intro F G hF hG
    have h k (hk : 1 ≤ k) := closure (d := 1) (by exact_mod_cast hk)
      ((disk p F).mp hF k hk) ((disk p G).mp hG k hk)
    exact ⟨(disk ..).mpr (fun k hk => (h k hk).1), (disk ..).mpr (fun k hk => (h k hk).2.1),
      (disk ..).mpr (fun k hk => (h k hk).2.2)⟩
  · intro F ⟨N, hN⟩ B
    exact ⟨N, fun n hn => Or.inl (by simpa [zpEq, zpZero] using hN n hn)⟩
  · intro F hF k hk B
    obtain ⟨N, hN⟩ := hF 0
    refine ⟨max N B.toNat, fun n hn => ⟨0, hN n ((le_max_left ..).trans hn), ?_⟩⟩
    simp
    have := (le_max_right N B.toNat).trans hn
    omega
  · refine ⟨fun n => ((p : ℤ)^n, 0), ?_, ?_⟩
    · intro B
      exact ⟨B.toNat, fun n hn => Or.inr ⟨n, by change B + (0 : ℤ) ≤ n; omega, by simp⟩⟩
    · rintro ⟨N, hN⟩
      exact (pow_ne_zero N hp0) (by simpa [zpEq, zpZero] using hN N le_rfl)
  · refine ⟨fun _ => (1, 0), ?_, ?_⟩
    · intro k hk B
      exact ⟨B.toNat, fun n hn => ⟨0, Or.inr ⟨0, by simp, by simp⟩, by simp; omega⟩⟩
    · intro h
      obtain ⟨N, hN⟩ := h 1
      rcases hN N le_rfl with hz | ⟨r, hr, hd⟩
      · simp at hz
      · exact no_unit_div hp (r := r) (by change 1 + (0 : ℤ) ≤ r at hr; omega) (by simpa only [Nat.cast_pow] using hd)
  · refine ⟨fun n => (1, n), fun h => ?_⟩
    obtain ⟨N, hN⟩ := h 1 le_rfl 1
    obtain ⟨v, hv, hb⟩ := hN N le_rfl
    rcases hv with hz | ⟨r, hr, hd⟩
    · simp at hz
    · exact no_unit_div hp (r := r) (by change v + (N : ℤ) ≤ r at hr; simp at hb; omega) (by simpa only [Nat.cast_pow] using hd)
  · intro y hy n m
    induction m generalizing n with
    | zero => simpa [shiftOp, fsShift, zpSub, zpAdd, zpNeg, zpEq, zpZero] using hy n 0
    | succ m ih =>
      have hz : (y (n+1) m).1 = 0 := by simpa [zpEq, zpZero] using ih (n+1)
      have hh := hy n (m+1)
      simp [shiftOp, fsShift, zpSub, zpAdd, zpNeg, zpEq, zpZero, hz,
        mul_eq_zero, pow_ne_zero _ hp0] at hh ⊢
      exact hh
  · exact fun z => ⟨sol p z, sol_eq p z⟩
  · intro z hz
    refine ⟨sol p z, fun k hk => ?_, sol_eq p z⟩
    obtain ⟨M, hM⟩ := (hz (2*k) (by omega)).1
    have hb n m : At p (2*k) 1 (sol p z n) m M := by
      apply sol_bound (z := z)
      intro n m
      obtain ⟨v, hv, hh⟩ := hM n m
      exact (W.val (by exact_mod_cast (show 1 ≤ 2*k by omega)) v 0 hv).mono (by push_cast at hh; simp [At]; linarith)
    have hw T (n m : ℕ) (ht : 2*T ≤ M + m) :
        ∃ v : ℤ, PadicValGe p (sol p z n m) v ∧ T ≤ (k : ℤ)*v + m := by
      have h : W p (2*(k : ℤ)) (sol p z n m) (M-m) := by simpa [At] using hb n m
      obtain ⟨v, hv, he⟩ := (weight_half h T ht).unpack
      exact ⟨v, hv, by linarith⟩
    exact ⟨⟨min M 0, fun n m => hw (min M 0) n m (by linarith [min_le_left M 0, min_le_right M 0])⟩,
      fun B => ⟨(2*B-M).toNat, fun n m hm => hw B n m (by omega)⟩⟩
  · let y : ℕ → LSeries := fun n i => (if i + n = 0 then 1 else 0, 0)
    refine ⟨y, fun n i => Or.inr ⟨0, by simp [y], by simp⟩, fun n i => ?_, by simp [y, zpEq, zpZero]⟩
    have he : i - 1 + ((n+1 : ℕ) : ℤ) = i + n := by push_cast; ring
    simp [y, he, laurentShiftOp, lsShift, zpEq, zpZero, zpSub, zpAdd, zpNeg]
