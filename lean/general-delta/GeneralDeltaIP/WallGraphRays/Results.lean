import GeneralDeltaChallenges.WallGraphRays
import GeneralDeltaIP.WallGraphRect.Results
import GeneralDeltaIP.WallGraphCloth.Results
import GeneralDeltaIP.WallGraphTest.Results

/-! # Four disjoint exits from the corners of a translated test -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Tracks Wall

variable {h g d x y w i j : ℕ} {M V : Type} {a b : M → V} {X : Set M}
    {W : Drawing a b X h} {R : Drawing a b X g}

private theorem owner_inside {S : Set (Site h)} {z : Tracks.Mark W.d}
    (mem : W.nodes z ∈ cloth W S) : owner W.d z ∈ S := by
  apply ((anchorRead a b X h W z).2 S).1.mp mem
  cases z with
  | inl => rfl
  | inr => exact .inl rfl

private theorem ray_overlap (fit : Fit h x y w i j g d) (k : Fin 4)
    {u : Site h} (hu : u ∈ test h i j g) :
    u ∈ ray h i j g x y w k ↔ col u = i + ![2,2*g,2*g-1,1] k ∧
      row u = j + ![1,1,g,g] k := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := fit
  simp only [test,Set.mem_ofPred_eq] at hu
  fin_cases k <;> simp [ray,rect,Perimeter.box] <;> omega

private theorem ray_end (fit : Fit h x y w i j g d) (align : Aligned W R i j)
    (k : Fin 4) (v : V) (inside : v ∈ Set.range R.nodes) :
    v ∈ cloth W (ray h i j g x y w k) ↔ endPoint R k v := by
  rw [testEnds a b X h g i j W R fit.high fit.odd align]
  rw [testRange a b X h g i j W R fit.high fit.odd align] at inside
  constructor
  · rintro ⟨u|⟨e,t⟩,mem,rfl⟩
    · exact ⟨u,rfl,(ray_overlap fit k (owner_inside inside)).mp mem⟩
    have both := ((anchorRead a b X h W (.inr ⟨e,t⟩)).2 _).1.mp inside
    have low := (ray_overlap fit k (both (lo h e) (.inl rfl))).mp mem.1
    have high := (ray_overlap fit k (both (hi h e) (.inr rfl))).mp mem.2
    have step := (wallSteps h _ _).mp ⟨e,rfl,rfl⟩
    omega
  rintro ⟨u,rfl,c,r⟩
  exact ⟨.inl u,(ray_overlap fit k (owner_inside inside)).mpr ⟨c,r⟩,rfl⟩

private theorem distinct_rays (fit : Fit h x y w i j g d) :
    Pairwise (fun k l ↦ Disjoint (cloth W (ray h i j g x y w k))
      (cloth W (ray h i j g x y w l))) := by
  have large := fit.high
  intro k l ne
  apply Set.disjoint_left.mpr
  rintro v hk hl
  obtain ⟨z,rfl⟩ := Set.image_subset_range _ _ hk
  have one := owner_inside hk
  have two := owner_inside hl
  fin_cases k <;> fin_cases l <;> try exact (ne rfl).elim
  all_goals simp [ray,rect,Perimeter.box] at one two
  all_goals omega

theorem rays : Rays := by
  intro M V a b X h g W R d x y w i j fit align
  refine ⟨?_,distinct_rays fit,ray_end fit align,?_,?_,?_,?_,?_,?_⟩
  all_goals obtain ⟨⟨left,top,right,bottom,wide⟩,sx,sy,bx,by',_,high,_⟩ := fit
  · intro k
    apply (clothTied a b X h W _ _).1
    fin_cases k <;> simp only [ray] <;> apply rectConnected <;> omega
  · rintro z (mem|mem) <;> have own := owner_inside mem <;>
      simp [ray,rect,Perimeter.box] at own <;> unfold laneH <;> omega
  · rintro z (mem|mem) <;> have own := owner_inside mem <;>
      simp [ray,rect,Perimeter.box] at own <;> unfold laneV <;> omega
  · obtain ⟨u,c,r⟩ := atSite h x (j+g) left (by omega) (by omega) (by omega)
    refine ⟨u,c,.inl u,?_,rfl⟩
    change u ∈ ray h i j g x y w 3
    simp [ray,rect,Perimeter.box,c,r]
    omega
  · obtain ⟨u,c,r⟩ := atSite h (x+w) (j+1) (by omega) right (by omega) (by omega)
    refine ⟨u,c,.inl u,?_,rfl⟩
    change u ∈ ray h i j g x y w 1
    simp [ray,rect,Perimeter.box,c,r]
    omega
  · obtain ⟨u,c,r⟩ := atSite h (i+2) y (by omega) (by omega) top (by omega)
    refine ⟨u,r,.inl u,?_,rfl⟩
    change u ∈ ray h i j g x y w 0
    simp [ray,rect,Perimeter.box,c,r]
    omega
  obtain ⟨u,c,r⟩ := atSite h (i+2*g-1) (y+w) (by omega) (by omega) (by omega) bottom
  refine ⟨u,r,.inl u,?_,rfl⟩
  change u ∈ ray h i j g x y w 2
  simp [ray,rect,Perimeter.box,c,r]
  omega

end GroupOptimization.GeneralDeltaIP.WallGraph
