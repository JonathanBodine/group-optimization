import GeneralDeltaIP.AstraDisk.ShortArc
import GeneralDeltaIP.AstraDisk.Crosscuts

/-! # Alternating boundary blocks force disjoint crosscuts to opposite sides -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

variable {x y a b c d : Sphere} {P Q R S T U V W A B C D L M : Set Sphere}

structure Alternating (Q : Set Sphere) (a b c d : Sphere) : Prop where
  endpoints : a ∈ Q ∧ b ∈ Q ∧ c ∈ Q ∧ d ∈ Q
  separated : ∀ L R, Arc a b L → Arc a b R → L ∪ R = Q → L ∩ R = {a,b} → c ∈ L → d ∉ L

lemma alternate (left : IsClosed L) (right : IsClosed R) (cover : Q ⊆ L ∪ R)
    (cross : Q ∩ (L ∩ R) ⊆ C ∪ D)
    (aQ : a ∈ Q) (bQ : b ∈ Q) (aR : a ∉ R) (bL : b ∉ L)
    (gc : IsConnected C) (gd : IsConnected D) (hc : c ∈ C) (hd : d ∈ D)
    (sc : C ⊆ Q \ {a,b}) (sd : D ⊆ Q \ {a,b}) : Alternating Q a b c d := by
  refine ⟨⟨aQ,bQ,(sc hc).1,(sd hd).1⟩,?_⟩
  intro A B u v eq hit w z
  have miss {S : Set Sphere} (con : IsConnected S) (sub : S ⊆ Q \ {a,b}) {x : Sphere}
      (m : x ∈ S) (n : x ∈ A) : Disjoint S B := by
    apply Set.disjoint_left.mpr
    intro y h k
    obtain ⟨p,hp,l⟩ := isPreconnected_closed_iff.mp con.2 A B u.closed v.closed
      ((sub.trans sdiff_subset).trans eq.ge) ⟨x,m,n⟩ ⟨y,h,k⟩
    exact (sub hp).2 (hit.le l)
  have sub : B ⊆ Q := subset_union_right.trans eq.le
  have non (T : Set Sphere) (cl : IsClosed T) (no : ¬ B ⊆ T) :
      ∃ x ∈ B \ {a,b}, x ∉ T := by
    apply Set.not_subset.mp
    exact fun k ↦ no (v.remove.2 ▸ closure_minimal k cl)
  obtain ⟨x,hx,nx⟩ := non R right (fun m ↦ aR (m v.left))
  obtain ⟨y,hy,ny⟩ := non L left (fun m ↦ bL (m v.right))
  obtain ⟨p,hp,l⟩ := isPreconnected_closed_iff.mp v.remove.1.2 L R left right
    (sdiff_subset.trans (sub.trans cover))
    ⟨x,hx,(cover (sub hx.1)).resolve_right nx⟩ ⟨y,hy,(cover (sub hy.1)).resolve_left ny⟩
  rcases cross ⟨sub hp.1,l⟩ with h|h
  · exact Set.disjoint_left.mp (miss gc sc hc w) h hp.1
  exact Set.disjoint_left.mp (miss gd sd hd z) h hp.1

lemma Alternating.force (alt : Alternating Q a b c d) (q : Jordan Q)
    (r : Region Qᶜ U) (p : Arc a b P) (t : Arc c d T) (dis : Disjoint P T)
    (sub : P \ {a,b} ⊆ U) (out : T \ {c,d} ⊆ U) : False := by
  obtain ⟨ha,hb,hc,hd⟩ := alt.endpoints
  obtain ⟨L,R,l,k,un,hit⟩ := q.twoArcs ha hb p.ne
  have reg : Region (L ∪ R)ᶜ U := un.symm ▸ r
  obtain ⟨X,Y,s,j,j',u,v,_,_⟩ := jordanCrosscuts.2 p.ne p l k hit reg sub
  have off : T \ {c,d} ⊆ U \ P :=
    fun _ m ↦ ⟨out m,fun e ↦ Set.disjoint_left.mp dis e m.1⟩
  have side {X L : Set Sphere} (s : X ⊆ U \ P) (j : Jordan (P ∪ L))
      (u : DiskSide (P ∪ L) X) (h : T \ {c,d} ⊆ X) : c ∈ L ∧ d ∈ L := by
    have inc := closure_mono h
    rw [t.remove.2,j.closure u.1] at inc
    have aux {x} (m : x ∈ T) (w : x ∈ Q) : x ∈ L :=
      ((inc m).resolve_left (fun n ↦ r.2.1 (s n).1 w)).resolve_left
        (fun n ↦ Set.disjoint_left.mp dis n m)
    exact ⟨aux t.left hc,aux t.right hd⟩
  rcases s.determine t.remove.1.2 off with h|h
  · obtain ⟨a,b⟩ := side s.region.2.1 j u h
    exact alt.separated L R l k un hit a b
  obtain ⟨a,b⟩ := side s.symm.region.2.1 j' v h
  exact alt.separated R L k l ((union_comm ..).trans un) ((inter_comm ..).trans hit) a b

end GroupOptimization.GeneralDeltaIP.Astra.Disk
