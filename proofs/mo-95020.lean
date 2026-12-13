import OMAStatements.S_mo_95020
import Mathlib.Tactic

namespace OMA.P_mo_95020
variable {K : Type} [Field K]
abbrev V (K : Type) := K × K × K
def add (v w : V K) : V K := (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2)
def smul (t : K) (v : V K) : V K := (t * v.1, t * v.2.1, t * v.2.2)
def neg (v : V K) : V K := (-v.1, -v.2.1, -v.2.2)
def lin (l : V K → K) := (∀ v w, l (add v w) = l v + l w) ∧
  (∀ t v, l (smul t v) = t * l v)
def linMap (L : V K → V K) := (∀ v w, L (add v w) = add (L v) (L w)) ∧
  (∀ t v, L (smul t v) = smul t (L v))
def ce (f F g G : V K → K) := ∃ (L I Q : V K → V K) (u : K) (a : V K → K),
  linMap L ∧ linMap I ∧ (∀ v, L (I v) = v) ∧ (∀ v, I (L v) = v) ∧
  (∀ t v, Q (smul t v) = smul (t * t) (Q v)) ∧ u ≠ 0 ∧ lin a ∧
  (∀ v, f (L v) = u * g v) ∧
  (∀ v, f (add (L v) (Q v)) - f (L v) - f (Q v) + F (L v) = u * G v + a v * g v)

def X (v : V K) := v.1 * v.1
def A (v : V K) := v.1 * v.1 + v.2.1 * v.2.1
def B (v : V K) := v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2
def D (v : V K) := v.2.1 * v.2.1 * v.2.2 + v.2.2 * v.2.2 * v.2.2
def T (v : V K) := v.2.1 * v.2.1 * v.2.2
def E (v : V K) := v.2.1 * v.2.1 * v.2.1
def Z (v : V K) := v.2.2 * v.2.2 * v.2.2
def ade (f F : V K → K) := ce f F B 0 ∨ ce f F A Z ∨ ce f F A 0 ∨
  ce f F X D ∨ ce f F X T ∨ ce f F X E

theorem rank (h2 : (2 : K) ≠ 0) {c : K} {l F g G : V K → K} (hc : c ≠ 0)
    (hl : lin l) (hx : g (1,0,0) = 1) (hy : g (0,1,0) = 1)
    (hxy : g (add (1,0,0) (0,1,0)) = 2) :
    ¬ ce (fun v => c * (l v * l v)) F g G := by
  rintro ⟨L, I, Q, u, a, hL, _, _, _, _, hu, _, hq, _⟩
  have p := hq (1,0,0)
  have q := hq (0,1,0)
  have r := hq (add (1,0,0) (0,1,0))
  dsimp only at p q r
  rw [hx, mul_one] at p
  rw [hy, mul_one] at q
  rw [hxy, hL.1, hl.1] at r
  have np : l (L (1,0,0)) ≠ 0 := by intro hn; simp [hn] at p; exact hu p.symm
  have nq : l (L (0,1,0)) ≠ 0 := by intro hn; simp [hn] at q; exact hu q.symm
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hc) np) nq
  linear_combination r - p - q

theorem nonzero {f F g G : V K → K} (hx : g (1,0,0) = 1) (h : ce f F g G) :
    ¬ ∀ v, f v = 0 := by
  rintro hf
  obtain ⟨L, I, Q, u, a, _, _, _, _, _, hu, _, hq, _⟩ := h
  exact hu (by simpa [hf, hx] using (hq (1,0,0)).symm)

theorem noFactor {c : K} {l H G : V K → K} (hc : c ≠ 0)
    (hl : lin l) (v : V K) (hv : X v = 0) (hg : G v = 1) :
    ¬ ce (fun w => c * (l w * l w)) (fun w => l w * H w) X G := by
  rintro ⟨L, I, Q, u, a, _, _, _, _, _, hu, _, hq, hb⟩
  have p := hq v
  simp only [hv, mul_zero] at p
  have hz : l (L v) = 0 := by
    by_contra hn
    exact mul_ne_zero hc (mul_ne_zero hn hn) p
  apply hu
  simpa [hl.1, hz, hv, hg] using (hb v).symm

theorem necessary (h2 : (2 : K) ≠ 0) (f F : V K → K) (h : ade f F) :
    (¬ ∀ v, f v = 0) ∧ (∀ (c : K) (l : V K → K), c ≠ 0 → lin l →
      (∀ v, f v = c * (l v * l v)) → ¬ ∃ H : V K → K, ∀ v, F v = l v * H v) := by
  constructor
  · rcases h with h | h | h | h | h | h <;> exact nonzero (by norm_num [A,B,X]) h
  · rintro c l hc hl hf ⟨H, hF⟩
    rw [show f = _ from funext hf, show F = _ from funext hF] at h
    rcases h with h | h | h | h | h | h
    · exact rank h2 hc hl (by norm_num [B]) (by norm_num [B]) (by norm_num [B,add]) h
    · exact rank h2 hc hl (by norm_num [A]) (by norm_num [A]) (by norm_num [A,add]) h
    · exact rank h2 hc hl (by norm_num [A]) (by norm_num [A]) (by norm_num [A,add]) h
    · exact noFactor hc hl (0,0,1) (by simp [X]) (by simp [D]) h
    · exact noFactor hc hl (0,1,1) (by simp [X]) (by simp [T]) h
    · exact noFactor hc hl (0,1,0) (by simp [X]) (by simp [E]) h

def mult (G : V K → K) (v : V K) := ∀ w : V K, w.1 = 0 →
  G (add v w) - G (add v (neg w)) - 2 * G w = 0
def hasMult (G : V K → K) := ∃ v : V K, v.1 = 0 ∧ v ≠ (0,0,0) ∧ G v = 0 ∧ mult G v
def hasSimple (G : V K → K) := ∃ v : V K, v.1 = 0 ∧ v ≠ (0,0,0) ∧ G v = 0 ∧ ¬ mult G v

theorem invariants {F G : V K → K} (h : ce X F X G) :
    (hasMult G ↔ hasMult F) ∧ (hasSimple G ↔ hasSimple F) := by
  obtain ⟨L, I, Q, u, a, hL, _, hLI, hIL, _, hu, _, hq, hb⟩ := h
  have plane (v : V K) : (L v).1 = 0 ↔ v.1 = 0 := by
    constructor <;> intro hz
    · have p := (hq v).symm
      simp only [X, hz, mul_zero] at p
      by_contra hn
      exact mul_ne_zero hu (mul_ne_zero hn hn) p
    · have p := hq v
      simp only [X, hz, mul_zero] at p
      by_contra hn
      exact mul_ne_zero hn hn p
  have cub (v : V K) (hv : v.1 = 0) : F (L v) = u * G v := by
    simpa [X, add, hv, (plane v).2 hv] using hb v
  have hn (w : V K) : L (neg w) = neg (L w) := by
    have p := hL.2 (-1) w
    simpa [smul, neg] using p
  have hm (v : V K) (hv : v.1 = 0) : mult F (L v) ↔ mult G v := by
    have atw (w : V K) (hw : w.1 = 0) :
        F (add (L v) (L w)) - F (add (L v) (neg (L w))) - 2 * F (L w) =
        u * (G (add v w) - G (add v (neg w)) - 2 * G w) := by
      rw [← hL.1, ← hn, ← hL.1, cub _ (by simp [add,hv,hw]),
        cub _ (by simp [add,neg,hv,hw]), cub _ hw]
      ring
    constructor
    · intro H w hw
      have p := H (L w) ((plane w).2 hw)
      rw [atw w hw] at p
      exact (mul_eq_zero.mp p).resolve_left hu
    · intro H w hw
      have hi : (I w).1 = 0 := (plane (I w)).1 (by rwa [hLI])
      have p := atw (I w) hi
      rw [hLI, H _ hi, mul_zero] at p
      exact p
  have hzero : L (0,0,0) = (0,0,0) := by simpa [smul] using hL.2 0 (0,0,0)
  have hz (v : V K) : L v = (0,0,0) ↔ v = (0,0,0) := by
    exact ⟨fun e => by simpa only [hIL] using congrArg I (e.trans hzero.symm),
      fun e => by rw [e, hzero]⟩
  have hr (v : V K) (hv : v.1 = 0) : F (L v) = 0 ↔ G v = 0 := by
    rw [cub v hv, mul_eq_zero]
    simp [hu]
  constructor
  · constructor
    · rintro ⟨v, hv, hnz, hp, hs⟩
      exact ⟨L v, (plane v).2 hv, hnz ∘ (hz v).1, (hr v hv).2 hp, (hm v hv).2 hs⟩
    · rintro ⟨v, hv, hnz, hp, hs⟩
      have hi : (I v).1 = 0 := (plane (I v)).1 (by rwa [hLI])
      refine ⟨I v, hi, ?_, (hr _ hi).1 (by rwa [hLI]), (hm _ hi).1 (by rwa [hLI])⟩
      intro e
      exact hnz (by simpa [hLI, hzero] using congrArg L e)
  · constructor
    · rintro ⟨v, hv, hnz, hp, hs⟩
      exact ⟨L v, (plane v).2 hv, hnz ∘ (hz v).1, (hr v hv).2 hp, hs ∘ (hm v hv).1⟩
    · rintro ⟨v, hv, hnz, hp, hs⟩
      have hi : (I v).1 = 0 := (plane (I v)).1 (by rwa [hLI])
      refine ⟨I v, hi, ?_, (hr _ hi).1 (by rwa [hLI]), ?_⟩
      · intro e
        exact hnz (by simpa [hLI, hzero] using congrArg L e)
      · intro e
        exact hs (by simpa [hLI] using (hm _ hi).2 e)

theorem dNoMult (h2 : (2 : K) ≠ 0) : ¬ hasMult (D : V K → K) := by
  rintro ⟨⟨x,y,z⟩, hx, hn, hr, hm⟩
  have p : 2 * 2 * y * z = 0 := by
    have q := hm (0,1,0) rfl
    dsimp [D, add, neg] at q
    linear_combination q
  have q : 2 * (y*y + 3*z*z) = 0 := by
    have q := hm (0,0,1) rfl
    dsimp [D, add, neg] at q
    linear_combination q
  rw [mul_assoc (2 * 2) y z] at p
  have hprod := mul_eq_zero.mp ((mul_eq_zero.mp p).resolve_left (mul_ne_zero h2 h2))
  change x = 0 at hx
  have hz : z = 0 := by
    rcases hprod with hy | hz
    · have hcube : z*z*z = 0 := by simpa [D,hy] using hr
      by_contra h; exact mul_ne_zero (mul_ne_zero h h) h hcube
    · exact hz
  have hy : y = 0 := by
    by_contra h
    exact mul_ne_zero h h (by simpa [hz] using (mul_eq_zero.mp q).resolve_left h2)
  exact hn (by simp [hx,hy,hz])

theorem tMult : hasMult (T : V K → K) := by
  refine ⟨(0,0,1), rfl, by simp, by simp [T], ?_⟩
  intro w _
  dsimp [T,add,neg]
  ring

theorem tSimple (h2 : (2 : K) ≠ 0) : hasSimple (T : V K → K) := by
  refine ⟨(0,1,0), rfl, by simp, by simp [T], ?_⟩
  intro hm
  apply h2
  have p := hm (0,0,1) rfl
  dsimp [T,add,neg] at p
  linear_combination p

theorem eMult : hasMult (E : V K → K) := by
  refine ⟨(0,0,1), rfl, by simp, by simp [E], ?_⟩
  intro w _
  dsimp [E,add,neg]
  ring

theorem eNoSimple : ¬ hasSimple (E : V K → K) := by
  rintro ⟨v, hv, hn, hr, hm⟩
  have hy : v.2.1 = 0 := by
    by_contra h
    exact mul_ne_zero (mul_ne_zero h h) h hr
  apply hm
  intro w _
  dsimp [E,add,neg]
  rw [hy]
  ring

theorem completeSq (G : V K → K) :
    ce X (fun v => 2 * v.1 * (v.2.1 * v.2.1) + G v) X G := by
  refine ⟨id, id, fun v => (-(v.2.1 * v.2.1),0,0), 1, 0,
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    fun _ => rfl, fun _ => rfl, ?_, one_ne_zero, ?_, ?_, ?_⟩
  · intro t v
    dsimp [smul]
    congr 1 <;> ring
  · constructor <;> intros <;> simp
  · intro v
    simp
  · intro v
    dsimp [X,add]
    ring

end OMA.P_mo_95020

open OMA.P_mo_95020

theorem OMA.solution : type_of% @OMA.S_mo_95020.main := by
  intro K _ h2
  dsimp only
  refine ⟨necessary h2, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro c l F hc hl
    refine ⟨rank h2 hc hl (g := B) ?_ ?_ ?_,
      rank h2 hc hl (g := A) ?_ ?_ ?_, rank h2 hc hl (g := A) ?_ ?_ ?_⟩ <;>
      norm_num [A,B,add] <;> ring
  · intro h; exact dNoMult h2 ((invariants (F := D) (G := T) h).1.mp tMult)
  · intro h; exact dNoMult h2 ((invariants (F := T) (G := D) h).1.mpr tMult)
  · intro h; exact dNoMult h2 ((invariants (F := D) (G := E) h).1.mp eMult)
  · intro h; exact dNoMult h2 ((invariants (F := E) (G := D) h).1.mpr eMult)
  · intro h; exact eNoSimple ((invariants (F := T) (G := E) h).2.mpr (tSimple h2))
  · intro h; exact eNoSimple ((invariants (F := E) (G := T) h).2.mp (tSimple h2))
  · refine ⟨by norm_num, fun t v => by ring, ?_⟩
    intro h
    have p := (necessary h2 X 0 h).2 1 Prod.fst one_ne_zero
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (by intro v; simp [X])
    exact p ⟨0, by intro v; simp⟩
  · constructor
    · simpa only [ce, linMap, lin, add, smul, X, D, add_assoc] using (completeSq (K := K) D)
    · exact completeSq E
