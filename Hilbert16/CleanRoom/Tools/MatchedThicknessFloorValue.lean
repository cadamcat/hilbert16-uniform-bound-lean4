import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.MatchedThicknessFloorCore
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The matched floor of a completed ordinary coordinate

Choose the extension on the exact completed clock. A suffix consisting
of ordinary changes without corrections introduces no new corrected
primitive inputs. The chosen extension therefore uses the same fixed
references as the completed block.
Source: `05-elimination.tex:636–649,710–729,1009–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace FloorPlan

/-- The selected extension retains precisely the same width values. -/
theorem overSelection_value (X : Endpoint source) (u : ℕ → ℕ) (hu : StrictMono u)
    (Q : FloorPlan (X.select u hu)) (a : ℕ) :
    (overSelection X u hu Q).value a = Q.value a := by
  unfold value unit
  rw [overSelection_remainder, overSelection_exponent, overSelection_flag]
  cases Q.remainder <;> rfl

/-- The same added free directions and the same numerical width
are used for the power-sized room on the primitive chart. -/
theorem overSelection_addedRoom (X : Endpoint source) (u : ℕ → ℕ) (hu : StrictMono u)
    (Q : FloorPlan (X.select u hu)) (U : Set (Space Q.extension.freeCount)) (t : ℕ → ℕ) :
    (overSelection X u hu Q).addedRoom U t ↔ Q.addedRoom U t := by
  unfold addedRoom
  simp only [overSelection_value, overSelection_flag]
  constructor <;> rintro ⟨pw,c,hp,hc,ev⟩ <;> refine ⟨pw,c,hp,hc,?_⟩
  · filter_upwards [ev] with a ha x hx keep
    apply ha x hx
    intro j
    exact keep j
  · filter_upwards [ev] with a ha x hx keep
    apply ha x hx
    intro j
    exact keep j

#print axioms overSelection_value
#print axioms overSelection_addedRoom

end FloorPlan
end Hilbert16.CleanRoom
