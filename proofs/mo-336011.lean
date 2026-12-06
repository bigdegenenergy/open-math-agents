import OMAStatements.S_mo_336011

open Set OMA.S_mo_336011

namespace OMA.P_mo_336011

lemma hm (h : ℝ → ℝ) (hc : Continuous h) {u v : ℝ} (hu : u ≤ v) :
    (∃ x ∈ Icc u v, h x = heightMin h u v) ∧
    ∀ x ∈ Icc u v, heightMin h u v ≤ h x := by
  have H := (isCompact_Icc.image hc).isLeast_sInf ((nonempty_Icc.mpr hu).image h)
  exact ⟨H.1, fun x hx => H.2 (mem_image_of_mem h hx)⟩

lemma hm_of (h : ℝ → ℝ) (u v r : ℝ) (ha : ∃ x ∈ Icc u v, h x = r)
    (hb : ∀ x ∈ Icc u v, r ≤ h x) : heightMin h u v = r := by
  apply IsLeast.csInf_eq
  exact ⟨ha, fun y ⟨x,hx,he⟩ => he ▸ hb x hx⟩

lemma reverse_min (h q : ℝ → ℝ) (d u v : ℝ)
    (H : ∀ x ∈ Icc u v, q x = h (1-x) + d)
    (hc : Continuous h) (hu : u ≤ v) :
    heightMin q u v = heightMin h (1-v) (1-u) + d := by
  obtain ⟨⟨x,hx,he⟩, hl⟩ := hm h hc (show 1-v ≤ 1-u by linarith)
  apply hm_of
  · refine ⟨1-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
    rw [H _ ⟨by linarith [hx.2], by linarith [hx.1]⟩, show 1-(1-x)=x by ring, he]
  · intro y hy
    rw [H y hy]
    have K := hl (1-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    linarith

lemma minlower (h q : ℝ → ℝ) (hc : Continuous h) (k : ℝ) (hk : 0 ≤ k)
    (m : ℝ) (hm0 : ∀ x ∈ Icc (0:ℝ) 1, m ≤ h x) (hend : m+k ≤ h 1)
    (H : ∀ x ∈ Icc (0:ℝ) 1, q x = h x - 2 * min k (heightMin h x 1 - m))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    IsLeast (q '' Icc t 1) (max (m-k) (heightMin h t 1 - 2*k)) := by
  obtain ⟨⟨x,hx,he⟩, hl⟩ := hm h hc ht.2
  have low (y : ℝ) (hy : y ∈ Icc t 1) : max (m-k) (heightMin h t 1 - 2*k) ≤ q y := by
    have hy0 : y ∈ Icc (0:ℝ) 1 := ⟨ht.1.trans hy.1, hy.2⟩
    obtain ⟨⟨w,hw,hew⟩, hwl⟩ := hm h hc hy.2
    have H1 := hwl y (left_mem_Icc.mpr hy.2)
    rw [H y hy0]
    apply max_le
    · rcases le_total k (heightMin h y 1 - m) with h₁|h₁
      · rw [min_eq_left h₁]; linarith
      · rw [min_eq_right h₁]; linarith
    · linarith [hl y hy, min_le_left k (heightMin h y 1 - m)]
  constructor
  · by_cases hcros : m+k ≤ heightMin h t 1
    · refine ⟨x,hx,?_⟩
      have hxm : heightMin h x 1 = heightMin h t 1 := by
        obtain ⟨⟨y,hy,hey⟩, hyl⟩ := hm h hc hx.2
        apply le_antisymm
        · simpa [he] using hyl x (left_mem_Icc.mpr hx.2)
        · rw [← hey]; exact hl y ⟨hx.1.trans hy.1,hy.2⟩
      rw [H x ⟨ht.1.trans hx.1,hx.2⟩, hxm, he, min_eq_left (by linarith : k ≤ heightMin h t 1-m),
        max_eq_right (by linarith : m-k ≤ heightMin h t 1-2*k)]
    · let S := Icc t 1 ∩ h ⁻¹' {m+k}
      have sn : S.Nonempty := by
        obtain ⟨y,hy,hey⟩ := intermediate_value_Icc hx.2 hc.continuousOn
          (show m+k ∈ Icc (h x) (h 1) from ⟨by rw [he]; linarith, hend⟩)
        exact ⟨y, ⟨hx.1.trans hy.1,hy.2⟩, hey⟩
      obtain ⟨y,hy,hymax⟩ := (isCompact_Icc.inter_right (isClosed_singleton.preimage hc)).exists_isGreatest sn
      have hey : h y = m+k := hy.2
      have hyb : y ∈ Icc t 1 := hy.1
      have hyl (w : ℝ) (hw : w ∈ Icc y 1) : m+k ≤ h w := by
        by_contra! hb
        obtain ⟨v,hv,hev⟩ := intermediate_value_Icc hw.2 hc.continuousOn
          (show m+k ∈ Icc (h w) (h 1) from ⟨hb.le,hend⟩)
        have hwy : y < w := lt_of_le_of_ne hw.1 (by rintro rfl; linarith)
        exact (not_lt_of_ge (hymax (show v ∈ S from ⟨⟨hyb.1.trans (hw.1.trans hv.1),hv.2⟩,hev⟩))) (hwy.trans_le hv.1)
      have hym : heightMin h y 1 = m+k := hm_of h y 1 _ ⟨y,left_mem_Icc.mpr hyb.2,hey⟩ hyl
      refine ⟨y,hyb,?_⟩
      rw [H y ⟨ht.1.trans hyb.1,hyb.2⟩, hey,hym, max_eq_left (by linarith : heightMin h t 1-2*k ≤ m-k)]
      have : min k (m+k-m) = k := by rw [show m+k-m=k by ring, min_self]
      rw [this]; ring
  · rintro _ ⟨y,hy,rfl⟩
    exact low y hy

lemma minraise (h q : ℝ → ℝ) (hc : Continuous h) (k : ℝ) (hk : 0 ≤ k)
    (m : ℝ) (hm0 : ∀ x ∈ Icc (0:ℝ) 1, m ≤ h x) (hend : m+k ≤ h 0)
    (H : ∀ x ∈ Icc (0:ℝ) 1, q x = h x + 2 * max 0 (k+m-heightMin h 0 x))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    heightMin q 0 t = max (m+k) (heightMin h 0 t) := by
  let hr := fun x : ℝ => h (1-x)
  let qr := fun x : ℝ => q (1-x) - 2*k
  have hrc : Continuous hr := hc.comp (continuous_const.sub continuous_id)
  have hr0 (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : m ≤ hr x :=
    hm0 _ ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hrend : m+k ≤ hr 1 := by simpa [hr] using hend
  have heq (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      heightMin hr x 1 = heightMin h 0 (1-x) := by
    simpa [zero_add] using reverse_min h hr 0 x 1 (by simp [hr]) hc hx.2
  have hqr (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      qr x = hr x - 2 * min k (heightMin hr x 1-m) := by
    dsimp [qr,hr]
    rw [H _ ⟨by linarith [hx.2],by linarith [hx.1]⟩]
    change _ = h (1-x) - 2 * min k (heightMin hr x 1-m)
    rw [heq x hx]
    rcases le_total k (heightMin h 0 (1-x)-m) with hh|hh
    · rw [min_eq_left hh,max_eq_left (by linarith : k+m-heightMin h 0 (1-x) ≤ 0)]; ring
    · rw [min_eq_right hh,max_eq_right (by linarith : 0 ≤ k+m-heightMin h 0 (1-x))]; ring
  have E := minlower hr qr hrc k hk m hr0 hrend hqr (1-t)
    ⟨by linarith [ht.2],by linarith [ht.1]⟩
  rw [heq _ ⟨by linarith [ht.2],by linarith [ht.1]⟩,show 1-(1-t)=t by ring] at E
  have A : max (m-k) (heightMin h 0 t-2*k) + 2*k = max (m+k) (heightMin h 0 t) := by
    rcases le_total (m+k) (heightMin h 0 t) with hh|hh
    · rw [max_eq_right hh,max_eq_right (by linarith : m-k ≤ heightMin h 0 t-2*k)]; ring
    · rw [max_eq_left hh,max_eq_left (by linarith : heightMin h 0 t-2*k ≤ m-k)]; ring
  apply hm_of
  · obtain ⟨x,hx,he⟩ := E.1
    refine ⟨1-x,⟨by linarith [hx.2],by linarith [hx.1]⟩,?_⟩
    dsimp [qr] at he
    linarith
  · intro y hy
    have L := E.2 (mem_image_of_mem qr (show 1-y ∈ Icc (1-t) 1 from
      ⟨by linarith [hy.2],by linarith [hy.1]⟩))
    change max (m-k) (heightMin h 0 t-2*k) ≤ q (1-(1-y))-2*k at L
    rw [show 1-(1-y)=y by ring] at L
    linarith


variable {V : Type*} [AddCommGroup V] [Module ℝ V]

lemma lower_iter (c : V →ₗ[ℝ] ℝ) (a : V) (p : ℝ → V) (hc : c a = 2)
    (hp : Continuous (c ∘ p)) (n : ℕ)
    (hn : heightMin (c ∘ p) 0 1 + n ≤ c (p 1)) :
    ∀ t ∈ Icc (0:ℝ) 1,
      (lower c a)^[n] p t = p t - min (n:ℝ) (heightMin (c ∘ p) t 1-heightMin (c ∘ p) 0 1) • a := by
  let h := c ∘ p
  let m := heightMin h 0 1
  have hm0 := (hm h hp (by norm_num : (0:ℝ) ≤ 1)).2
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ heightMin h t 1-m := by
    obtain ⟨⟨x,hx,he⟩,_⟩ := hm h hp ht.2
    rw [← he]; exact sub_nonneg.mpr (hm0 x ⟨ht.1.trans hx.1,hx.2⟩)
  induction n with
  | zero =>
    intro t ht
    simp [min_eq_left (hd t ht), h, m]
  | succ n ih =>
    have hn' : m+(n:ℝ) ≤ h 1 := by change m+(n+1:ℕ) ≤ h 1 at hn; push_cast at hn; linarith
    have I := ih hn'
    let q := c ∘ ((lower c a)^[n] p)
    have H (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        q t = h t - 2*min (n:ℝ) (heightMin h t 1-m) := by
      simp [q, h, m, I t ht, map_sub, map_smul, hc, mul_comm]
    have E (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        heightMin q t 1 = max (m-(n:ℝ)) (heightMin h t 1-2*n) :=
      (minlower h q hp n (by positivity) m hm0 hn' H t ht).csInf_eq
    have E0 : heightMin q 0 1 = m-n := by
      have K := E 0 (by norm_num)
      change heightMin q 0 1 = max (m-(n:ℝ)) (m-2*n) at K
      have K0 : (0:ℝ) ≤ n := by positivity
      rw [K,max_eq_left (by linarith)]
    intro t ht
    rw [Function.iterate_succ_apply', lower, I t ht]
    change p t - min (n:ℝ) (heightMin h t 1-m) • a -
      min 1 (heightMin q t 1-heightMin q 0 1) • a = _
    rw [E t ht,E0,sub_sub,← add_smul]
    congr 1
    apply congrArg (fun x : ℝ => x • a)
    push_cast
    change min (n:ℝ) (heightMin h t 1-m) +
      min 1 (max (m-n) (heightMin h t 1-2*n)-(m-n)) =
      min ((n:ℝ)+1) (heightMin h t 1-m)
    grind

lemma raise_iter (c : V →ₗ[ℝ] ℝ) (a : V) (p : ℝ → V) (hc : c a = 2)
    (hp : Continuous (c ∘ p)) (n : ℕ)
    (hn : heightMin (c ∘ p) 0 1 + n ≤ c (p 0)) :
    ∀ t ∈ Icc (0:ℝ) 1,
      (raise c a)^[n] p t = p t + max 0 ((n:ℝ)+heightMin (c ∘ p) 0 1-heightMin (c ∘ p) 0 t) • a := by
  let h := c ∘ p
  let m := heightMin h 0 1
  have hm0 := (hm h hp (by norm_num : (0:ℝ) ≤ 1)).2
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : m ≤ heightMin h 0 t := by
    obtain ⟨⟨x,hx,he⟩,_⟩ := hm h hp ht.1
    rw [← he]; exact hm0 x ⟨hx.1,hx.2.trans ht.2⟩
  induction n with
  | zero =>
    intro t ht
    simp [max_eq_left (sub_nonpos.mpr (hd t ht)), h,m]
  | succ n ih =>
    have hn' : m+(n:ℝ) ≤ h 0 := by change m+(n+1:ℕ) ≤ h 0 at hn; push_cast at hn; linarith
    have I := ih hn'
    let q := c ∘ ((raise c a)^[n] p)
    have H (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        q t = h t + 2*max 0 ((n:ℝ)+m-heightMin h 0 t) := by
      simp [q, h, m, I t ht, map_add, map_smul, hc, mul_comm]
    have E (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
      minraise h q hp n (by positivity) m hm0 hn' H t ht
    have E1 : heightMin q 0 1 = m+n := by
      have K := E 1 (by norm_num)
      change heightMin q 0 1 = max (m+(n:ℝ)) m at K
      have K0 : (0:ℝ) ≤ n := by positivity
      rw [K,max_eq_left (by linarith)]
    intro t ht
    rw [Function.iterate_succ_apply', raise, I t ht]
    change p t + max 0 ((n:ℝ)+m-heightMin h 0 t) • a +
      max 0 (1+heightMin q 0 1-heightMin q 0 t) • a = _
    rw [E t ht,E1,add_assoc,← add_smul]
    congr 1
    apply congrArg (fun x : ℝ => x • a)
    push_cast
    change max 0 ((n:ℝ)+m-heightMin h 0 t) +
      max 0 (1+(m+n)-max (m+n) (heightMin h 0 t)) =
      max 0 ((n:ℝ)+1+m-heightMin h 0 t)
    grind

lemma general (c : V →ₗ[ℝ] ℝ) (a : V) (p : ℝ → V) (z : ℤ)
    (hc : c a = 2) (hp0 : p 0 = 0) (hp : Continuous (c ∘ p)) (hp1 : c (p 1) = (z:ℝ)) :
    (∀ j : ℕ, j < z.natAbs →
        if 0 ≤ z then
          1 ≤ c (((lower c a)^[j] p) 1) - heightMin (c ∘ ((lower c a)^[j] p)) 0 1
        else heightMin (c ∘ ((raise c a)^[j] p)) 0 1 ≤ -1) ∧
    ∀ t ∈ Icc (0:ℝ) 1, reflect c a z p t =
      p t + correction z (heightMin (c ∘ p) 0 1)
        (heightMin (c ∘ p) t 1) (heightMin (c ∘ p) 0 t) • a := by
  let h := c ∘ p
  let m := heightMin h 0 1
  have hm0 := (hm h hp (by norm_num : (0:ℝ) ≤ 1)).2
  have hz0 : h 0 = 0 := by simp [h,hp0]
  have hz1 : h 1 = (z:ℝ) := hp1
  have m0 : m ≤ 0 := by simpa [m,hz0] using hm0 0 (by norm_num)
  have m1 : m ≤ (z:ℝ) := by simpa [m,hz1] using hm0 1 (by norm_num)
  by_cases hz : 0 ≤ z
  · have zn : (z.natAbs:ℝ) = (z:ℝ) := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg hz]
    have B (j : ℕ) (hj : j ≤ z.natAbs) : m+j ≤ h 1 := by
      have J : (j:ℝ) ≤ z.natAbs := by exact_mod_cast hj
      linarith
    constructor
    · intro j hj
      rw [if_pos hz]
      have I := lower_iter c a p hc hp j (B j hj.le)
      let q := c ∘ ((lower c a)^[j] p)
      have H (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
          q t = h t - 2*min (j:ℝ) (heightMin h t 1-m) := by
        simp [q,h,m,I t ht,map_sub,map_smul,hc,mul_comm]
      have E := (minlower h q hp j (by positivity) m hm0 (B j hj.le) H 0 (by norm_num)).csInf_eq
      change heightMin q 0 1 = max (m-(j:ℝ)) (m-2*j) at E
      have J : (j:ℝ)+1 ≤ z.natAbs := by exact_mod_cast hj
      have j0 : (0:ℝ) ≤ j := by positivity
      rw [max_eq_left (by linarith)] at E
      have H1 := H 1 (by norm_num)
      have M : heightMin h 1 1 = h 1 := by simp [heightMin]
      rw [M,min_eq_left (by linarith)] at H1
      change 1 ≤ q 1-heightMin q 0 1
      linarith
    · intro t ht
      rw [reflect,if_pos hz,correction,if_pos hz,lower_iter c a p hc hp _ (B _ le_rfl) t ht,zn,neg_smul,sub_eq_add_neg]
  · have zn : (z.natAbs:ℝ) = -(z:ℝ) := by rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (le_of_not_ge hz), Int.cast_neg]
    have B (j : ℕ) (hj : j ≤ z.natAbs) : m+j ≤ h 0 := by
      have J : (j:ℝ) ≤ z.natAbs := by exact_mod_cast hj
      linarith
    constructor
    · intro j hj
      rw [if_neg hz]
      have I := raise_iter c a p hc hp j (B j hj.le)
      let q := c ∘ ((raise c a)^[j] p)
      have H (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
          q t = h t + 2*max 0 ((j:ℝ)+m-heightMin h 0 t) := by
        simp [q,h,m,I t ht,map_add,map_smul,hc,mul_comm]
      have E := minraise h q hp j (by positivity) m hm0 (B j hj.le) H 1 (by norm_num)
      change heightMin q 0 1 = max (m+(j:ℝ)) m at E
      have J : (j:ℝ)+1 ≤ z.natAbs := by exact_mod_cast hj
      have j0 : (0:ℝ) ≤ j := by positivity
      rw [max_eq_left (by linarith)] at E
      change heightMin q 0 1 ≤ -1
      linarith
    · intro t ht
      rw [reflect,if_neg hz,correction,if_neg hz,raise_iter c a p hc hp _ (B _ le_rfl) t ht,zn]

lemma dog_min (a b u v : ℝ) (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u ≤ v) :
    heightMin (dogHeight a b) u v = dogMin a b u v := by
  have L (t : ℝ) (ht : t ≤ 1/2) : dogHeight a b t = (2*t)*a := by
    simp [dogHeight,min_eq_right (by linarith : 2*t ≤ 1),max_eq_left (by linarith : 2*t-1 ≤ 0)]
  have R (t : ℝ) (ht : 1/2 ≤ t) : dogHeight a b t = a + (2*t-1)*b := by
    simp [dogHeight,min_eq_left (by linarith : 1 ≤ 2*t),max_eq_right (by linarith : 0 ≤ 2*t-1)]
  have M : dogHeight a b (1/2) = a := by rw [L _ le_rfl]; ring
  unfold dogMin
  split
  · rename_i H
    apply hm_of
    · have hu' := left_mem_Icc.mpr huv
      have hv' := right_mem_Icc.mpr huv
      rcases min_cases (dogHeight a b v) a with ⟨e,_⟩|⟨e,_⟩ <;>
        rw [e] <;> rcases min_cases (dogHeight a b u) _ with ⟨f,_⟩|⟨f,_⟩ <;>
        rw [f] <;> first | exact ⟨u,hu',rfl⟩ | exact ⟨v,hv',rfl⟩ | exact ⟨1/2,H,M⟩
    · intro x hx
      rcases le_total x (1/2) with h|h
      · rw [L _ H.1,L _ h]
        rcases le_total 0 a with ha|ha
        · exact (min_le_left _ _).trans (by gcongr; exact hx.1)
        · have K := mul_nonneg (show 0 ≤ 1-2*x by linarith) (neg_nonneg.mpr ha)
          exact (min_le_right _ _).trans ((min_le_right _ _).trans (by nlinarith))
      · rw [R _ H.2,R _ h]
        rcases le_total 0 b with hb|hb
        · have K := mul_nonneg (show 0 ≤ 2*x-1 by linarith) hb
          exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
        · have K := mul_nonneg (show 0 ≤ 2*(v-x) by linarith [hx.2]) (neg_nonneg.mpr hb)
          exact (min_le_right _ _).trans ((min_le_left _ _).trans (by nlinarith))
  · rename_i H
    rw [min_self]
    apply hm_of
    · rcases min_cases (dogHeight a b u) (dogHeight a b v) with ⟨e,_⟩|⟨e,_⟩
      · exact ⟨u,left_mem_Icc.mpr huv,e.symm⟩
      · exact ⟨v,right_mem_Icc.mpr huv,e.symm⟩
    · intro x hx
      push_neg at H
      rcases le_total u (1/2) with h|h
      · have hv' : v ≤ 1/2 := (H h).le
        rw [L _ h,L _ hv',L _ (hx.2.trans hv')]
        rcases le_total 0 a with ha|ha
        · exact (min_le_left _ _).trans (by gcongr; exact hx.1)
        · have K := mul_nonneg (show 0 ≤ 2*(v-x) by linarith [hx.2]) (neg_nonneg.mpr ha)
          exact (min_le_right _ _).trans (by nlinarith)
      · rw [R _ h,R _ (h.trans huv),R _ (h.trans hx.1)]
        rcases le_total 0 b with hb|hb
        · have K := mul_nonneg (show 0 ≤ 2*(x-u) by linarith [hx.1]) hb
          exact (min_le_left _ _).trans (by nlinarith)
        · have K := mul_nonneg (show 0 ≤ 2*(v-x) by linarith [hx.2]) (neg_nonneg.mpr hb)
          exact (min_le_right _ _).trans (by nlinarith)

end OMA.P_mo_336011

open OMA.P_mo_336011

theorem OMA.solution : type_of% @OMA.S_mo_336011.main := by
  intro V _ _
  constructor
  · exact general
  · intro c a lam mu z hc hz t ht
    have E : c ∘ dogleg lam mu = dogHeight (c lam) (c mu) := by
      ext x
      simp [dogleg,dogHeight,Function.comp_def,map_add,map_smul]
    have H : Continuous (c ∘ dogleg lam mu) := by
      rw [E]; unfold dogHeight; fun_prop
    have G := (general c a (dogleg lam mu) z hc (by simp [dogleg]) H (by simpa [dogleg,show (2:ℝ)-1=1 by norm_num] using hz)).2 t ht
    rw [E,dog_min _ _ 0 1 (by norm_num) (by norm_num) (by norm_num),
      dog_min _ _ t 1 ht.1 le_rfl ht.2,dog_min _ _ 0 t le_rfl ht.2 ht.1] at G
    exact G
