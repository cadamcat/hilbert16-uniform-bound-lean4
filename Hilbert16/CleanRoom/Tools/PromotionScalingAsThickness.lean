import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.PromotionSelectedLayoutAdmission
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
import Hilbert16.Retest.PrefixSupport
/-! # Represent an actual scaling as a thickness of power one

The scaling equation is the actual thickness equation with the
prescribed corrected width and power one. Its instructions, retained
coordinate positions and charged factors are identical in the two
representations. Source: `05-elimination.tex:295–332,750–766`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace Change
variable {m k : ℕ}

theorem asThickness_shape (c : Change m k) : c.asThickness.shape.isSome = c.shape.isSome := by
  cases c <;> rfl

theorem asThickness_widthCosts (F : FlagSignature m k) (c : Change m k) :
    Factors.widthCosts F c.asThickness = Factors.widthCosts F c :=
  asThickness_costs F c

theorem asThickness_preserves_list (cs : List (Change m k)) (i j : InputPlace) :
    Change.preserves (cs.map asThickness) i j ↔ Change.preserves cs i j :=
  asThickness_preserves cs i j

theorem asThickness_flatMap (cs : List (Change m k)) : (cs.map asThickness).flatMap Change.instructions = cs.flatMap Change.instructions :=
  asThickness_instructions_list cs

theorem asThickness_shapes (cs : List (Change m k)) :
    ((cs.map asThickness).filterMap Change.shape).length = (cs.filterMap Change.shape).length :=
  asThickness_shape_length cs

end Change

namespace Segment
variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J E : Endpoint source} (C : Segment X J E)

theorem asThickness_hits (h : C.Hits) : C.asThickness.Hits :=
  ⟨h.slots,h.analytic,h.inside,h.current,h.explicit,h.values,h.strict,h.exact_hit⟩

end Segment

#print axioms Change.asThickness_preserves_list
#print axioms Change.asThickness_inventory
#print axioms Segment.asThickness_stage
#print axioms Layout.asThickness

end Hilbert16.CleanRoom
