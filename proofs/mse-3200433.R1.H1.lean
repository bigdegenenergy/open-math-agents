import OMAReductions.R_mse_3200433_R1

/- Credit: @bigdegenenergy. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkSmallRows :
    ∀ (n m : Fin 23) (k l : Fin 12),
      2 ≤ k.val → 2 * k.val ≤ n.val → 2 ≤ l.val → 2 * l.val ≤ m.val →
      m.val < n.val → n.val.choose k.val = m.val.choose l.val →
      ((n.val, k.val, m.val, l.val) = (16, 2, 10, 3) ∨
       (n.val, k.val, m.val, l.val) = (21, 2, 10, 4) ∨
       (n.val, k.val, m.val, l.val) = (15, 5, 14, 6)) := by
  decide

theorem OMA.solution : OMA.R_mse_3200433_R1.H1 := by
  intro n k m l hn hk hnk hl hml hmn heq
  exact checkSmallRows ⟨n, by omega⟩ ⟨m, by omega⟩
    ⟨k, by omega⟩ ⟨l, by omega⟩ hk hnk hl hml hmn heq
