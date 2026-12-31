import GeneralDeltaChallenges.WallGraphSelect

/-! # The output of the first compression -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Compass

def FlatSelection : Prop := Flat (@Spokes)

def RegionSelection : Prop := WallRegion.Search (@Spokes)

def DisplaySelection : Prop := Draw (@Spokes)

def Compressed : Prop := RationalWall.First (@Displayed (@Spokes))

def FirstStep : Prop := Wall.Start (@Displayed (@Spokes))

def Repeated : Prop := Wall.Often (@Displayed (@Spokes))

def ToCrossing : Prop := SecondCompression → Wall.Crossing

def ToDistance : Prop := SecondCompression → BoundedDistance

end GroupOptimization.GeneralDeltaIP.WallGraph
