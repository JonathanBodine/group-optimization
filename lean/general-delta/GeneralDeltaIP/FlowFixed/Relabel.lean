import GeneralDeltaIP.FlowFixed.Branch

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical
open TrimodularIP.Margin Certificates

namespace Fixed

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
    {g n s r : ℕ} (a : Fin g ≃ G) (b : Fin g ≃ H)

def sums (x y : Fin g) : Fin g := a.symm (a x + a y)

def transfer (h : sums a = sums b) : G ≃+ H where
  toEquiv := a.symm.trans b
  map_add' x y := by
    change b (a.symm (x+y)) = b (a.symm x) + b (a.symm y)
    have eq := congrFun (congrFun h (a.symm x)) (a.symm y)
    simpa [sums] using congrArg b eq

variable {a b}
theorem index (h : sums a = sums b) (x : G) :
    Value.groupIndex b (transfer a b h x) = Value.groupIndex a x := by
  simp [Value.groupIndex,transfer]

def replace (e : G ≃+ H) (T : Menu G) : Menu H where
  size := T.size
  q := T.q
  h := e ∘ T.h
  c := T.c
  valid := T.valid
  distinct := by
    intro i j h
    obtain ⟨left,right⟩ := Prod.mk.inj h
    exact T.distinct (Prod.ext left (e.injective right))

theorem encoded (h : sums a = sums b) (T : Fin s → Menu G) :
    menus (replace (transfer a b h) ∘ T) b = menus T a := by
  simp only [menus,Menu.input,Function.comp_apply,replace,index h]

theorem exchanged (e : G ≃+ H) (T : Menu G) (hex : T.Exchange) :
    (replace e T).Exchange := by
  intro i j
  obtain ⟨d,v,a,w,hq,ha,hw,units,all⟩ := hex i j
  refine ⟨d,v,e ∘ a,w,hq,?_,hw,units,?_⟩
  · change (∑ l, e (a l)) = e (T.h j) - e (T.h i)
    simpa [map_sum] using congrArg e ha
  intro S
  obtain ⟨z,⟨k,kq,kh,kc⟩,le⟩ := all S
  refine ⟨z,⟨k,kq,?_,kc⟩,le⟩
  change e (T.h k) = e (T.h i) + ∑ l ∈ S, e (a l)
  simpa [map_sum] using congrArg e kh

variable {A : Fin s → Path n} {T : Fin s → Menu G}
theorem valid (e : G ≃+ H) (ok : Valid A T r) : Valid A (replace e ∘ T) r :=
  ⟨ok.nonempty,fun j ↦ exchanged _ _ (ok.exchange j),ok.separate,ok.missing,ok.packed⟩

theorem read (e : G ≃+ H) (x : Pick T) :
    mark (replace e ∘ T) x = e (mark T x) := by simp [mark,replace,map_sum]

theorem restore (e : G ≃+ H) {d : Fin n → ℤ} {target : G} {yes : Prop} {x : Pick T}
    (ok : answer A (replace e ∘ T) d (e target) yes x) : answer A T d target yes x := by
  constructor
  · intro proof
    exact ⟨(ok.1 proof).1, e.injective ((read e x).symm.trans (ok.1 proof).2)⟩
  exact fun y hy h ↦ ok.2 y hy ((read e y).trans (congrArg e h))

end Fixed

end GroupOptimization.GeneralDeltaIP.Flow.Tables
