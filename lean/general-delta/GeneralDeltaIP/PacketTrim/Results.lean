import GeneralDeltaChallenges.PacketTrim

/-! # Separation within and between copies -/

namespace GroupOptimization.GeneralDeltaIP.Packet

theorem scaled : Scaled := by
  intro P _ k f x y dir space i j ne
  have h := space i j ne
  simp only [Function.comp_apply, max_lt_iff, lt_min_iff] at h ⊢
  rcases dir with inc | dec
  · exact h.imp (fun ⟨⟨a,b⟩,c,d⟩ ↦ ⟨⟨inc a, inc b⟩, inc c, inc d⟩)
      (fun ⟨⟨a,b⟩,c,d⟩ ↦ ⟨⟨inc a, inc b⟩, inc c, inc d⟩)
  exact h.symm.imp (fun ⟨⟨a,b⟩,c,d⟩ ↦ ⟨⟨dec a, dec c⟩, dec b, dec d⟩)
    (fun ⟨⟨a,b⟩,c,d⟩ ↦ ⟨⟨dec a, dec c⟩, dec b, dec d⟩)

private theorem live_down {k d : ℕ} {i : Fin k} (h : live i (d+1)) : live i d := by
  unfold live at *
  omega

theorem trim : Trim := by
  intro t k x y d sep within across
  have strict (u : Fin t) (i j : Fin k) (hi : live i d) (hj : live j d) (lt : i < j) :
      max (x u i) (y u i) < min (x u j) (y u j) := by
    refine (sep u i j lt.ne).resolve_right ?_
    intro rev
    exact rev.not_ge ((min_le_left _ _).trans ((within u i j hi hj lt).trans (le_max_left _ _)))
  refine ⟨strict,?_⟩
  intro u v uv i j hi hj
  have li := live_down hi
  have lj := live_down hj
  unfold live at hi hj
  let a : Fin k := ⟨i.val+1,by omega⟩
  let b : Fin k := ⟨j.val-1,by omega⟩
  have ha : live a d := by simp only [live,a]; omega
  have hb : live b d := by simp only [live,b]; omega
  calc
    max (x u i) (y u i) < min (x u a) (y u a) := strict u i a li ha (Nat.lt_succ_self _)
    _ ≤ x u a := min_le_left _ _
    _ ≤ x v b := across u v uv a b ha hb
    _ ≤ max (x v b) (y v b) := le_max_left _ _
    _ < min (x v j) (y v j) := strict v b j hb lj (by simp only [Fin.lt_def,b]; omega)

theorem depart : Depart := by
  rintro t k x y d ⟨within,across⟩
  constructor
  · intro u i j hi hj lt
    exact (le_max_right _ _).trans_lt
      ((within u i j (live_down hi) (live_down hj) lt).trans_le (min_le_right _ _))
  intro u v uv i j hi hj
  exact (le_max_right _ _).trans_lt ((across u v uv i j hi hj).trans_le (min_le_right _ _))

end GroupOptimization.GeneralDeltaIP.Packet
