import OMAStatements.S_mo_231781

open OMA.S_mo_231781

theorem OMA.solution : type_of% @OMA.S_mo_231781.main := by
  refine ⟨?_, ?_⟩
  · intro T U V shT shU tensor h s hs ht hinj
    obtain ⟨t, ht⟩ := ht
    apply ht
    apply hinj
    show tensor (shT t) s = tensor t s
    rw [h, hs]
  · intro T _ sh t hlt
    apply strictMono_int_of_lt_succ
    intro n
    have e : (sh ^ (n + 1)) t = (sh ^ n) (sh t) := by
      rw [zpow_add_one]
      rfl
    show (sh ^ n) t < (sh ^ (n + 1)) t
    rw [e]
    exact (sh ^ n).strictMono hlt
