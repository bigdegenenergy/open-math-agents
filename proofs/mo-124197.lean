import OMAStatements.S_mo_124197
import Mathlib

open OMA.S_mo_124197

theorem OMA.solution : type_of% @OMA.S_mo_124197.main := by
  intro C Q1 Q2 P A B
  let U1 : C.D ya := C.mul (C.up a ya rfl A) Q1
  let X1 : C.D y := C.down y ya rfl U1
  let U2 : C.D yb := C.mul (C.up b yb rfl B) Q2
  let X2 : C.D y := C.down y yb rfl U2
  let W : C.D yab :=
    C.mul (C.up yb yab rfl U2) (C.up ya yab rfl U1)

  have hbase2 :
      C.up y ya rfl X2 =
        C.down ya yab rfl (C.up yb yab rfl U2) := by
    exact C.base (i := y) (j := yb) (k := ya) (l := yab)
      (ij := rfl) (ik := rfl) rfl rfl rfl rfl U2

  have hV : C.mul X1 X2 = C.down y yab rfl W := by
    calc
      C.mul X1 X2
          = C.down y ya rfl (C.mul U1 (C.up y ya rfl X2)) := by
              exact C.proj (i := y) (j := ya) (ij := rfl) U1 X2
      _ = C.down y ya rfl
            (C.mul U1
              (C.down ya yab rfl (C.up yb yab rfl U2))) := by
              rw [hbase2]
      _ = C.down y ya rfl (C.down ya yab rfl W) := by
              rw [C.comm U1
                (C.down ya yab rfl (C.up yb yab rfl U2))]
              rw [C.proj (i := ya) (j := yab) (ij := rfl)
                (C.up yb yab rfl U2) U1]
      _ = C.down y yab rfl W := by
              exact C.push (i := y) (j := ya) (k := yab)
                (ij := rfl) (jk := rfl) (ik := rfl) W

  have hbaseFull :
      C.up y yc rfl (C.down y yab rfl W) =
        C.down yc full rfl (C.up yab full rfl W) := by
    exact C.base (i := y) (j := yab) (k := yc) (l := full)
      (ij := rfl) (ik := rfl) rfl rfl rfl rfl W

  have hL :
      C.down c yc rfl (C.mul (C.up y yc rfl (C.mul X1 X2)) P) =
        C.down c full rfl
          (C.mul (C.up yab full rfl W) (C.up yc full rfl P)) := by
    calc
      C.down c yc rfl (C.mul (C.up y yc rfl (C.mul X1 X2)) P)
          = C.down c yc rfl
              (C.mul (C.up y yc rfl (C.down y yab rfl W)) P) := by
              rw [hV]
      _ = C.down c yc rfl
            (C.mul (C.down yc full rfl (C.up yab full rfl W)) P) := by
              rw [hbaseFull]
      _ = C.down c yc rfl
            (C.down yc full rfl
              (C.mul (C.up yab full rfl W)
                (C.up yc full rfl P))) := by
              rw [C.proj (i := yc) (j := full) (ij := rfl)
                (C.up yab full rfl W) P]
      _ = C.down c full rfl
            (C.mul (C.up yab full rfl W) (C.up yc full rfl P)) := by
              exact C.push (i := c) (j := yc) (k := full)
                (ij := rfl) (jk := rfl) (ik := rfl)
                (C.mul (C.up yab full rfl W) (C.up yc full rfl P))

  let Af : C.D full := C.up a full rfl A
  let Bf : C.D full := C.up b full rfl B
  let Q1f : C.D full := C.up ya full rfl Q1
  let Q2f : C.D full := C.up yb full rfl Q2
  let Pf : C.D full := C.up yc full rfl P
  let Ufull : C.D full := C.mul (C.mul Q1f Q2f) Pf

  have hPullB :
      C.up yb full rfl (C.up b yb rfl B) = Bf := by
    exact C.pull (i := b) (j := yb) (k := full)
      (ij := rfl) (jk := rfl) (ik := rfl) B

  have hPullA :
      C.up ya full rfl (C.up a ya rfl A) = Af := by
    exact C.pull (i := a) (j := ya) (k := full)
      (ij := rfl) (jk := rfl) (ik := rfl) A

  have hBQ2 : C.up yb full rfl U2 = C.mul Bf Q2f := by
    calc
      C.up yb full rfl U2
          = C.mul (C.up yb full rfl (C.up b yb rfl B))
                  (C.up yb full rfl Q2) := by
              exact C.tensor (i := yb) (j := full) (ij := rfl)
                (C.up b yb rfl B) Q2
      _ = C.mul Bf Q2f := by
              rw [hPullB]

  have hAQ1 : C.up ya full rfl U1 = C.mul Af Q1f := by
    calc
      C.up ya full rfl U1
          = C.mul (C.up ya full rfl (C.up a ya rfl A))
                  (C.up ya full rfl Q1) := by
              exact C.tensor (i := ya) (j := full) (ij := rfl)
                (C.up a ya rfl A) Q1
      _ = C.mul Af Q1f := by
              rw [hPullA]

  have hPullU2 :
      C.up yab full rfl (C.up yb yab rfl U2) =
        C.up yb full rfl U2 := by
    exact C.pull (i := yb) (j := yab) (k := full)
      (ij := rfl) (jk := rfl) (ik := rfl) U2

  have hPullU1 :
      C.up yab full rfl (C.up ya yab rfl U1) =
        C.up ya full rfl U1 := by
    exact C.pull (i := ya) (j := yab) (k := full)
      (ij := rfl) (jk := rfl) (ik := rfl) U1

  have hWfull :
      C.up yab full rfl W =
        C.mul (C.mul Bf Q2f) (C.mul Af Q1f) := by
    calc
      C.up yab full rfl W
          = C.mul (C.up yab full rfl (C.up yb yab rfl U2))
                  (C.up yab full rfl (C.up ya yab rfl U1)) := by
              exact C.tensor (i := yab) (j := full) (ij := rfl)
                (C.up yb yab rfl U2) (C.up ya yab rfl U1)
      _ = C.mul (C.up yb full rfl U2) (C.up ya full rfl U1) := by
              rw [hPullU2, hPullU1]
      _ = C.mul (C.mul Bf Q2f) (C.mul Af Q1f) := by
              rw [hBQ2, hAQ1]

  have hPullAbcA :
      C.up abc full rfl (C.up a abc rfl A) = Af := by
    exact C.pull (i := a) (j := abc) (k := full)
      (ij := rfl) (jk := rfl) (ik := rfl) A

  have hPullAbcB :
      C.up abc full rfl (C.up b abc rfl B) = Bf := by
    exact C.pull (i := b) (j := abc) (k := full)
      (ij := rfl) (jk := rfl) (ik := rfl) B

  have hupAB :
      C.up abc full rfl
          (C.mul (C.up a abc rfl A) (C.up b abc rfl B)) =
        C.mul Af Bf := by
    rw [C.tensor (i := abc) (j := full) (ij := rfl)
      (C.up a abc rfl A) (C.up b abc rfl B)]
    rw [hPullAbcA, hPullAbcB]

  have hR :
      C.down c abc rfl
          (C.mul (C.down abc full rfl Ufull)
            (C.mul (C.up a abc rfl A) (C.up b abc rfl B))) =
        C.down c full rfl (C.mul Ufull (C.mul Af Bf)) := by
    calc
      C.down c abc rfl
          (C.mul (C.down abc full rfl Ufull)
            (C.mul (C.up a abc rfl A) (C.up b abc rfl B)))
          = C.down c abc rfl
              (C.down abc full rfl
                (C.mul Ufull
                  (C.up abc full rfl
                    (C.mul (C.up a abc rfl A)
                      (C.up b abc rfl B))))) := by
              rw [C.proj (i := abc) (j := full) (ij := rfl) Ufull
                (C.mul (C.up a abc rfl A) (C.up b abc rfl B))]
      _ = C.down c abc rfl
            (C.down abc full rfl (C.mul Ufull (C.mul Af Bf))) := by
              rw [hupAB]
      _ = C.down c full rfl (C.mul Ufull (C.mul Af Bf)) := by
              exact C.push (i := c) (j := abc) (k := full)
                (ij := rfl) (jk := rfl) (ik := rfl)
                (C.mul Ufull (C.mul Af Bf))

  have hProd :
      C.mul (C.mul (C.mul Bf Q2f) (C.mul Af Q1f)) Pf =
        C.mul Ufull (C.mul Af Bf) := by
    calc
      C.mul (C.mul (C.mul Bf Q2f) (C.mul Af Q1f)) Pf
          = C.mul (C.mul (C.mul Bf Q2f) (C.mul Q1f Af)) Pf := by
              rw [C.comm Af Q1f]
      _ = C.mul (C.mul (C.mul (C.mul Bf Q2f) Q1f) Af) Pf := by
              rw [← C.assoc (C.mul Bf Q2f) Q1f Af]
      _ = C.mul (C.mul (C.mul (C.mul Bf Q2f) Q1f) Pf) Af := by
              rw [C.assoc (C.mul (C.mul Bf Q2f) Q1f) Af Pf]
              rw [C.comm Af Pf]
              rw [← C.assoc (C.mul (C.mul Bf Q2f) Q1f) Pf Af]
      _ = C.mul (C.mul (C.mul (C.mul Q2f Bf) Q1f) Pf) Af := by
              rw [C.comm Bf Q2f]
      _ = C.mul (C.mul (C.mul (C.mul Q2f Q1f) Bf) Pf) Af := by
              rw [C.assoc Q2f Bf Q1f]
              rw [C.comm Bf Q1f]
              rw [← C.assoc Q2f Q1f Bf]
      _ = C.mul (C.mul (C.mul (C.mul Q2f Q1f) Pf) Bf) Af := by
              rw [C.assoc (C.mul Q2f Q1f) Bf Pf]
              rw [C.comm Bf Pf]
              rw [← C.assoc (C.mul Q2f Q1f) Pf Bf]
      _ = C.mul (C.mul (C.mul Q2f Q1f) Pf) (C.mul Af Bf) := by
              rw [C.assoc (C.mul (C.mul Q2f Q1f) Pf) Bf Af]
              rw [C.comm Bf Af]
      _ = C.mul Ufull (C.mul Af Bf) := by
              rw [C.comm Q2f Q1f]

  calc
    C.down c yc rfl (C.mul (C.up y yc rfl (C.mul X1 X2)) P)
        = C.down c full rfl
            (C.mul (C.up yab full rfl W) (C.up yc full rfl P)) := hL
    _ = C.down c full rfl
          (C.mul (C.mul (C.mul Bf Q2f) (C.mul Af Q1f)) Pf) := by
            rw [hWfull]
    _ = C.down c full rfl (C.mul Ufull (C.mul Af Bf)) := by
            rw [hProd]
    _ = C.down c abc rfl
          (C.mul (C.down abc full rfl Ufull)
            (C.mul (C.up a abc rfl A) (C.up b abc rfl B))) := hR.symm
