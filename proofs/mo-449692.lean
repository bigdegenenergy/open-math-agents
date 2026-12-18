import OMAStatements.S_mo_449692
import Mathlib.Tactic

open OMA.S_mo_449692

namespace OMA.P_mo_449692
variable {I : Type} {A : DiffGradedAlg} {S : ScalarDGA}
variable (G : TransitionCocycle I A) (T : GradedTrace A S)
local instance : Ring A.Carrier := A.instRing
local instance : Ring S.Carrier := S.instRing
local instance : CommRing S.R := S.instCommRing

def sd : S.Carrier →+ S.Carrier := AddMonoidHom.mk' S.d S.d_add
def tr : A.Carrier →+ S.Carrier := AddMonoidHom.mk' T.tr T.tr_add
def sm (r : S.R) : S.Carrier →+ S.Carrier := AddMonoidHom.mk' (S.smul r) (S.smul_add r)

lemma ao : A.d 1 = 0 := by
  have h := A.d_mul (y := (1 : A.Carrier)) A.homog_one
  change A.d (1 * 1) = A.d 1 * 1 + altSign 0 (1 * A.d 1) at h
  simp only [one_mul, mul_one, altSign, Nat.zero_mod, if_true] at h
  linear_combination (norm := abel) -h

lemma inv (a b : I) : G.g a b * G.g b a = 1 := (G.g_cocycle a b a).trans (G.g_diag a)

lemma d0 {x y : A.Carrier} (h : A.IsHomog 0 x) : A.d (x*y) = A.d x*y+x*A.d y := by
  simpa [altSign] using A.d_mul (y := y) h

lemma d1 {x y : A.Carrier} (h : A.IsHomog 1 x) : A.d (x*y) = A.d x*y-x*A.d y := by
  simpa [altSign, sub_eq_add_neg] using A.d_mul (y := y) h

lemma d2 {x y : A.Carrier} (h : A.IsHomog 2 x) : A.d (x*y) = A.d x*y+x*A.d y := by
  simpa [altSign] using A.d_mul (y := y) h

lemma th (a b : I) : A.IsHomog 1 (theta G a b) :=
  A.homog_mul (A.d_homog (G.g_homog a b)) (G.g_homog b a)

lemma tc0 {q : Nat} {x y : A.Carrier} (hx : A.IsHomog 0 x) (hy : A.IsHomog q y) :
    tr T (x*y) = tr T (y*x) := by
  simpa [tr, altSign] using T.tr_cyclic hx hy

lemma tc11 {x y : A.Carrier} (hx : A.IsHomog 1 x) (hy : A.IsHomog 1 y) :
    tr T (x*y) = -tr T (y*x) := by
  simpa [tr, altSign] using T.tr_cyclic hx hy

lemma tc12 {x y : A.Carrier} (hx : A.IsHomog 1 x) (hy : A.IsHomog 2 y) :
    tr T (x*y) = tr T (y*x) := by
  simpa [tr, altSign] using T.tr_cyclic hx hy

lemma two_zero {v : S.Carrier} (h : v = -v) : v = 0 := by
  have e := congrArg (fun w => S.smul S.inv2 w) (eq_neg_iff_add_eq_zero.mp h)
  have h2 : S.smul S.inv2 (v + v) = v := by
    calc
      _ = S.smul ((1+1) * S.inv2) v := by rw [add_mul, one_mul, S.add_smul, S.smul_add]
      _ = v := by rw [S.two_mul_inv2, S.one_smul]
  exact h2.symm.trans (e.trans ((sm S.inv2).map_zero))

lemma sqzero {x : A.Carrier} (hx : A.IsHomog 1 x) : tr T (x*x) = 0 :=
  two_zero (S := S) (tc11 T hx hx)

lemma dinv (a b : I) : A.d (G.g b a) = -(G.g b a * A.d (G.g a b) * G.g b a) := by
  have h := d0 (y := G.g b a) (G.g_homog a b)
  rw [inv G, ao] at h
  have e := congrArg (fun x => G.g b a * x) h
  simp only [mul_zero, mul_add, ← mul_assoc, inv G, one_mul] at e
  exact eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact e.symm)

lemma dt (a b : I) : A.d (theta G a b) = theta G a b * theta G a b := by
  unfold theta
  rw [d1 (A.d_homog (G.g_homog a b)), A.d_d, dinv G a b]
  noncomm_ring

lemma dw (a b : I) : A.d (omega G a b) = -(omega G a b * omega G a b) := by
  unfold omega
  rw [d0 (G.g_homog b a), A.d_d, dinv G a b]
  noncomm_ring

lemma law (a b c : I) :
    theta G a c = theta G a b + G.g a b * theta G b c * G.g b a := by
  unfold theta
  rw [← G.g_cocycle a b c, d0 (G.g_homog a b), add_mul]
  simp only [mul_assoc, G.g_cocycle]

def cv (a b : I) (x : A.Carrier) : A.Carrier := G.g a b * x * G.g b a

lemma cvmul (a b : I) (x y : A.Carrier) : cv G a b x * cv G a b y = cv G a b (x*y) := by
  unfold cv
  simp only [mul_assoc]
  rw [← mul_assoc (G.g b a) (G.g a b), inv G, one_mul]

lemma cvh (a b : I) {x : A.Carrier} {k : Nat} (hx : A.IsHomog k x) :
    A.IsHomog k (cv G a b x) := by
  simpa [cv] using A.homog_mul (A.homog_mul (G.g_homog a b) hx) (G.g_homog b a)

lemma cvtr (a b : I) {x : A.Carrier} {k : Nat} (hx : A.IsHomog k x) :
    tr T (cv G a b x) = tr T x := by
  unfold cv
  rw [mul_assoc, tc0 T (G.g_homog a b) (A.homog_mul hx (G.g_homog b a))]
  rw [mul_assoc, inv G, mul_one]

lemma cvt (a b c : I) : cv G a b (theta G b c) = theta G a c - theta G a b := by
  rw [law G a b c]
  simp [cv]

lemma f11 (a b c : I) : c11 T G a c = c11 T G a b + c11 T G b c := by
  change tr T (theta G a c) = _
  rw [law G a b c, map_add]
  change tr T (theta G a b) + tr T (cv G a b (theta G b c)) = _
  rw [cvtr G T a b (th G b c)]
  rfl

lemma dc11 (a b : I) : S.d (c11 T G a b) = 0 := by
  rw [c11, ← T.tr_d, dt G]
  exact sqzero T (th G a b)

lemma f22 (a b c : I) :
    c22 T G a b c = tr T (theta G a b * theta G a c) := by
  change tr T (theta G a b * (theta G a c - theta G a b)) = _
  rw [mul_sub, map_sub, sqzero T (th G a b), sub_zero]

lemma f22right (a b c : I) :
    c22 T G a b c = tr T (omega G a b * theta G b c) := by
  change tr T (theta G a b * (theta G a c - theta G a b)) = _
  rw [← cvt G]
  unfold cv
  rw [← mul_assoc (theta G a b)]
  have he : theta G a b * G.g a b = A.d (G.g a b) := by
    unfold theta
    rw [mul_assoc, inv G, mul_one]
  rw [← mul_assoc (theta G a b), he]
  simpa only [omega, mul_assoc] using
    (tc0 T (G.g_homog b a) (A.homog_mul (A.d_homog (G.g_homog a b)) (th G b c))).symm

lemma ce22 (a b c e : I) : cech2 S (c22 T G) a b c e = 0 := by
  have h := cvtr G T a b (A.homog_mul (th G b c) (th G b e))
  rw [← cvmul, cvt, cvt] at h
  unfold cech2
  simp only [f22 G T, ← h, sub_mul, mul_sub, map_sub, sqzero T (th G a b)]
  rw [tc11 T (th G a c) (th G a b)]
  abel

lemma dc13 (a b : I) : S.d (c13 T G a b) = 0 := by
  let x := theta G a b
  have hx := th G a b
  have he : A.d (x*x*x) = x*x*x*x := by
    rw [d2 (A.homog_mul hx hx), d1 hx, show A.d x = x*x from dt G a b]
    noncomm_ring
  have h := T.tr_cyclic hx (A.homog_mul (A.homog_mul hx hx) hx)
  change tr T (x*(x*x*x)) = -tr T (x*x*x*x) at h
  have h' : tr T (x*x*x*x) = -tr T (x*x*x*x) := by simpa only [mul_assoc] using h
  have e := two_zero (S := S) h'
  change S.d (S.smul S.inv3 (T.tr (x*x*x))) = 0
  rw [S.d_smul, ← T.tr_d, he]
  change S.smul S.inv3 (tr T (x*x*x*x)) = 0
  rw [e]
  exact (sm S.inv3).map_zero

lemma dc22 (a b c : I) : S.d (c22 T G a b c) = cech1 S (c13 T G) a b c := by
  let x := theta G a b
  let y := cv G a b (theta G b c)
  have hx := th G a b
  have hy : A.IsHomog 1 y := cvh G a b (th G b c)
  have hz : theta G a c = x+y := law G a b c
  have dx : A.d x = x*x := dt G a b
  have dy : A.d y = x*y + y*x + y*y := by
    have h := dt G a c
    rw [hz, A.d_add, dx, mul_add, add_mul, add_mul] at h
    exact add_left_cancel (show x*x + A.d y = x*x + (x*y + y*x + y*y) by rw [h]; abel)
  have der : A.d (x*y) = -(x*y*x + x*y*y) := by
    rw [d1 hx, dx, dy]
    noncomm_ring
  have hc : c22 T G a b c = T.tr (x*y) := by
    unfold c22
    rw [← cvt G]
  have cub : tr T ((x+y)*(x+y)*(x+y)) =
      tr T (x*x*x) + tr T (y*y*y) +
        S.smul (1+1+1 : S.R) (tr T (x*y*x) + tr T (x*y*y)) := by
    simp only [add_mul, mul_add, map_add, S.add_smul, S.one_smul]
    have hxx : tr T (x*x*y) = tr T (x*y*x) := by
      simpa only [mul_assoc] using tc12 T hx (A.homog_mul hx hy)
    rw [hxx,
        show tr T (y*x*x) = tr T (x*y*x) by
          exact (by simpa only [mul_assoc] using tc12 T hy (A.homog_mul hx hx) :
            tr T (y*x*x) = tr T (x*x*y)) |>.trans hxx,
        show tr T (y*x*y) = tr T (x*y*y) by
          simpa only [mul_assoc] using tc12 T hy (A.homog_mul hx hy),
        show tr T (y*y*x) = tr T (x*y*y) by
          simpa only [mul_assoc] using (tc12 T hx (A.homog_mul hy hy)).symm]
    abel
  have cy : tr T (y*y*y) = tr T (theta G b c * theta G b c * theta G b c) := by
    dsimp [y]
    rw [cvmul, cvmul, cvtr G T a b (A.homog_mul (A.homog_mul (th G b c) (th G b c)) (th G b c))]
  rw [hc, ← T.tr_d, der]
  change tr T (-(x*y*x + x*y*y)) =
    sm S.inv3 (tr T (theta G b c * theta G b c * theta G b c)) -
    sm S.inv3 (tr T (theta G a c * theta G a c * theta G a c)) +
    sm S.inv3 (tr T (x*x*x))
  rw [hz, cub, ← cy, map_neg, map_add, map_add]
  change _ = _ - (_ + S.smul S.inv3 (S.smul (1+1+1) _)) + _
  rw [← S.mul_smul, mul_comm S.inv3, S.three_mul_inv3, S.one_smul]
  simp only [map_add]
  abel

lemma chern (a b c e : I) :
    cech2 S (fun i j k => c11 T G i j * c11 T G j k) a b c e = 0 := by
  dsimp only [cech2]
  rw [f11 G T a b c, f11 G T b c e]
  noncomm_ring

lemma cupd (a b c : I) : S.d (c11 T G a b * c11 T G b c) = 0 := by
  have h := S.d_mul (y := c11 T G b c) (T.tr_homog (th G a b))
  change S.d (c11 T G a b * c11 T G b c) =
    S.d (c11 T G a b) * c11 T G b c + altSign 1 (c11 T G a b * S.d (c11 T G b c)) at h
  rw [h]
  simp [dc11 G T, altSign]

def chern2 : HodgeF2Cocycle4 I S where
  b22 := c2_22 T G
  b13 := c2_13 T G
  b22_homog a b c := by
    have hh : A.IsHomog 1 (theta G a c - theta G a b) := by
      rw [sub_eq_add_neg]
      exact A.homog_add (th G a c) (A.homog_neg (th G a b))
    unfold c2_22
    rw [sub_eq_add_neg]
    exact S.smul_homog _ (S.homog_add
      (S.homog_mul (T.tr_homog (th G a b)) (T.tr_homog (th G b c)))
      (S.homog_neg (T.tr_homog (A.homog_mul (th G a b) hh))))
  b13_homog a b := S.homog_neg (S.smul_homog _ (S.smul_homog _ (T.tr_homog
    (A.homog_mul (A.homog_mul (th G a b) (th G a b)) (th G a b)))))
  cech_b22 a b c e := by
    unfold cech2 c2_22
    change sm S.inv2 _ - sm S.inv2 _ + sm S.inv2 _ - sm S.inv2 _ = _
    rw [← map_sub, ← map_add, ← map_sub]
    refine (congrArg (sm S.inv2) (show _ = (0 : S.Carrier) from ?_)).trans
      ((sm S.inv2).map_zero)
    have h := chern G T a b c e
    have k := ce22 G T a b c e
    unfold cech2 at h k
    linear_combination (norm := abel) h - k
  d_b22_eq a b c := by
    unfold c2_22 c2_13 cech1
    rw [S.d_smul]
    change sm S.inv2 (sd (_ - _)) = -(sm S.inv2 _) - -(sm S.inv2 _) + -(sm S.inv2 _)
    rw [map_sub, show sd (c11 T G a b * c11 T G b c) = 0 from cupd G T a b c,
      show sd (c22 T G a b c) = _ from dc22 G T a b c, zero_sub]
    simp only [cech1, map_neg, map_add, map_sub]
    abel
  d_b13_zero a b := by
    change sd (-(sm S.inv2 (c13 T G a b))) = 0
    rw [map_neg]
    change -(S.d (S.smul S.inv2 (c13 T G a b))) = 0
    rw [S.d_smul, dc13 G T]
    exact neg_eq_zero.mpr ((sm S.inv2).map_zero)

lemma hsub {k : Nat} {x y : S.Carrier} (hx : S.IsHomog k x) (hy : S.IsHomog k y) :
    S.IsHomog k (x-y) := by
  rw [sub_eq_add_neg]
  exact S.homog_add hx (S.homog_neg hy)

lemma hf1 {k : Nat} {f : I → I → S.Carrier} (h : ∀ i j, S.IsHomog k (f i j)) (a b c : I) :
    S.IsHomog k (cech1 S f a b c) := S.homog_add (hsub (h b c) (h a c)) (h a b)

lemma hf2 {k : Nat} {f : I → I → I → S.Carrier}
    (h : ∀ i j l, S.IsHomog k (f i j l)) (a b c e : I) :
    S.IsHomog k (cech2 S f a b c e) :=
  hsub (S.homog_add (hsub (h b c e) (h a c e)) (h a b e)) (h a b c)

lemma hf3 {k : Nat} {f : I → I → I → I → S.Carrier}
    (h : ∀ i j l m, S.IsHomog k (f i j l m)) (a b c e f' : I) :
    S.IsHomog k (cech3 S f a b c e f') :=
  S.homog_add
    (hsub (S.homog_add (hsub (h b c e f') (h a c e f')) (h a b e f')) (h a b c f'))
    (h a b c e)

lemma lift (P : HasPoincareLemma S) (B : HodgeF2Cocycle4 I S) :
    Nonempty (DeligneCone4Cocycle2 B) := by
  classical
  have h12 (a b : I) : ∃ x, S.IsHomog 2 x ∧ S.d x = -B.b13 a b := by
    apply P 2 _ (S.homog_neg (B.b13_homog a b))
    change sd (-B.b13 a b) = 0
    rw [map_neg]
    exact neg_eq_zero.mpr (B.d_b13_zero a b)
  choose f hf df using h12
  have h21 (a b c : I) : ∃ x, S.IsHomog 1 x ∧ S.d x = B.b22 a b c + cech1 S f a b c := by
    apply P 1 _ (S.homog_add (B.b22_homog a b c) (hf1 hf a b c))
    change sd (_ + _) = 0
    rw [map_add, show sd (B.b22 a b c) = _ from B.d_b22_eq a b c]
    unfold cech1
    simp only [map_add, map_sub, show ∀ i j, sd (f i j) = _ from df]
    abel
  choose g hg dg using h21
  have h30 (a b c e : I) : ∃ x, S.IsHomog 0 x ∧ S.d x = cech2 S g a b c e := by
    apply P 0 _ (hf2 hg a b c e)
    change sd (cech2 S g a b c e) = 0
    have h := B.cech_b22 a b c e
    unfold cech2 at h ⊢
    simp only [map_add, map_sub, show ∀ i j k, sd (g i j k) = _ from dg]
    unfold cech1
    linear_combination (norm := abel) h
  choose k hk dk using h30
  refine ⟨⟨cech3 S k, k, g, f, hf3 hk, hk, hg, hf, ?_, ?_, ?_, ?_, dg, df⟩⟩
  · intro a b c e f'
    change sd (cech3 S k a b c e f') = 0
    unfold cech3
    simp only [map_add, map_sub, show ∀ i j l m, sd (k i j l m) = _ from dk]
    unfold cech2
    abel
  · intros
    unfold cech4 cech3
    abel
  · intros
    rfl
  · intro a b c e
    exact (dk a b c e).symm

lemma independent (P : HasPoincareLemma S) {B : HodgeF2Cocycle4 I S}
    (K L : DeligneCone4Cocycle2 B) :
    Deligne4Cohomologous2 (coneToDeligne2 K) (coneToDeligne2 L) := by
  classical
  have h11 (a b : I) : ∃ x, S.IsHomog 1 x ∧ S.d x = K.a12 a b - L.a12 a b := by
    apply P 1 _ (hsub (K.a12_homog a b) (L.a12_homog a b))
    change sd (_ - _) = 0
    rw [map_sub, show sd (K.a12 a b) = _ from K.d_a12 a b,
      show sd (L.a12 a b) = _ from L.d_a12 a b, sub_self]
  choose f hf df using h11
  have h20 (a b c : I) : ∃ x, S.IsHomog 0 x ∧
      S.d x = L.a21 a b c - K.a21 a b c + cech1 S f a b c := by
    apply P 0 _ (S.homog_add (hsub (L.a21_homog a b c) (K.a21_homog a b c)) (hf1 hf a b c))
    change sd (_ + _) = 0
    unfold cech1
    simp only [map_add, map_sub, show ∀ i j, sd (f i j) = _ from df,
      show sd (K.a21 a b c) = _ from K.d_a21 a b c,
      show sd (L.a21 a b c) = _ from L.d_a21 a b c]
    unfold cech1
    abel
  choose g hg dg using h20
  refine ⟨fun a b c e => L.a30 a b c e - K.a30 a b c e - cech2 S g a b c e,
    g, f, fun a b c e => hsub (hsub (L.a30_homog a b c e) (K.a30_homog a b c e))
      (hf2 hg a b c e), ?_, hg, hf, ?_, ?_, ?_⟩
  · intro a b c e
    change sd (_ - _ - _) = 0
    unfold cech2
    simp only [map_add, map_sub, show sd (K.a30 a b c e) = _ from (K.cech_a21 a b c e).symm,
      show sd (L.a30 a b c e) = _ from (L.cech_a21 a b c e).symm,
      show ∀ i j k, sd (g i j k) = _ from dg]
    change cech2 S L.a21 _ _ _ _ - cech2 S K.a21 _ _ _ _ - _ = _
    unfold cech2 cech1
    abel
  · intro a b c e j
    change L.z40 _ _ _ _ _ - K.z40 _ _ _ _ _ = _
    rw [← L.cech_a30, ← K.cech_a30]
    simp only [cech3, cech2]
    abel
  · intros
    dsimp [coneToDeligne2]
    abel
  · intro a b c
    dsimp [coneToDeligne2]
    rw [dg]
    abel

end OMA.P_mo_449692

open OMA.P_mo_449692

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_449692.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I A S T G a b c
    exact ⟨dt G a b, dw G a b, law G a b c,
      tc0 T (G.g_homog b a) (A.d_homog (G.g_homog a b))⟩
  · intro I A S T G a b c
    letI := S.instRing
    refine ⟨?_, dc11 G T a b⟩
    change c11 T G b c - c11 T G a c + c11 T G a b = 0
    rw [f11 G T a b c]
    abel
  · intro I A S T G a b c e
    exact ⟨f22 G T a b c, f22right G T a b c, ce22 G T a b c e, dc22 G T a b c, dc13 G T a b⟩
  · intro I A S T G
    exact ⟨chern2 G T, rfl, rfl⟩
  · intro I S C D h
    obtain ⟨w, e, f, _, h1, h2, h3, h4, _, h5, h6, h7, _, _⟩ := h
    exact ⟨w, e, f, h1, h2, h3, h4, h5, h6, h7⟩
  · intro I S
    exact lift
  · intro I S P B
    exact independent P
