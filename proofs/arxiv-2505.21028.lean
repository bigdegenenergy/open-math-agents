import OMAStatements.S_arxiv_2505_21028

open OMA.S_arxiv_2505_21028

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_21028.main := by
  intro a b x y hb hu hv h
  let u := (x + a)^2 + y^2
  let v := (x - a)^2 + y^2
  let r := Real.sqrt u
  let s := Real.sqrt v
  change 0 < u at hu
  change 0 < v at hv
  change 1 / r + 1 / s = 2 / b at h
  have hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hu)
  have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hv)
  have hrr : r^2 = u := Real.sq_sqrt hu.le
  have hss : s^2 = v := Real.sq_sqrt hv.le
  field_simp [hr, hs, hb.ne'] at h
  have hmul : 2*r*s = b*(r+s) := by nlinarith only [h]
  have hsq : 4*u*v - b^2*(u+v) = 2*b^2*r*s := by
    rw [← hrr, ← hss]
    calc
      4*r^2*s^2 - b^2*(r^2+s^2) = (2*r*s)^2 - b^2*(r^2+s^2) := by ring
      _ = 2*b^2*r*s := by rw [hmul]; ring
  calc
    octic a b x y = (4*u*v - b^2*(u+v))^2 - 4*b^4*u*v := by
      dsimp [octic, u, v]
      ring
    _ = 0 := by
      rw [hsq, ← hrr, ← hss]
      ring
