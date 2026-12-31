import GeneralDeltaChallenges.SignalAppend

/-! # Composing schedules with a unique intermediate state -/

namespace GroupOptimization.GeneralDeltaIP.Signal

theorem compose_of_append (shift : OffsetTimes) (run : Append) : Compose := by
  rintro R C S T _ _ P o F G r s ⟨I,J,_,_,M,liveM,repM,uniqM⟩
    ⟨E,V,_,_,N,liveN,repN,uniqN⟩ mid
  obtain ⟨l,order⟩ := shift M N
  have split := run P o M N l order
  refine ⟨I ⊕ E,J ⊕ V,inferInstance,inferInstance,append M N l,?_,?_,?_⟩
  · intro live
    rcases Bool.or_eq_true_iff.mp live with left | right
    · exact (liveM left).map Sum.inl
    exact (liveN right).map Sum.inr
  · intro x z a b
    constructor
    · rintro ⟨c,first,last⟩
      obtain ⟨u,hu⟩ := (repM x z a c).mp first
      obtain ⟨v,hv⟩ := (repN x z c b).mp last
      exact ⟨Sum.elim u v,(split _ _ _ _ _).mpr ⟨c,hu,hv⟩⟩
    rintro ⟨w,hw⟩
    obtain ⟨c,hu,hv⟩ := (split _ _ _ _ _).mp hw
    exact ⟨c,(repM x z a c).mpr ⟨_,hu⟩,(repN x z c b).mpr ⟨_,hv⟩⟩
  intro x z a b u v hu hv
  obtain ⟨c,uc,cu⟩ := (split _ _ _ _ _).mp hu
  obtain ⟨d,vd,dv⟩ := (split _ _ _ _ _).mp hv
  have eq := mid x z a b c d ((repM _ _ _ _).mpr ⟨_,uc⟩) ((repN _ _ _ _).mpr ⟨_,cu⟩)
    ((repM _ _ _ _).mpr ⟨_,vd⟩) ((repN _ _ _ _).mpr ⟨_,dv⟩)
  subst d
  funext i
  cases i with
  | inl i => exact congrFun (uniqM _ _ _ _ _ _ uc vd) i
  | inr i => exact congrFun (uniqN _ _ _ _ _ _ cu dv) i

theorem rewriteRule : Rewrite := by
  rintro R C S T _ _ P o F G r s ⟨I,J,_,_,M,live,rep,uniq⟩ flag same
  exact ⟨I,J,inferInstance,inferInstance,M,live ∘ flag,
    fun x z a b ↦ (same x z a b).symm.trans (rep x z a b),uniq⟩

end GroupOptimization.GeneralDeltaIP.Signal
