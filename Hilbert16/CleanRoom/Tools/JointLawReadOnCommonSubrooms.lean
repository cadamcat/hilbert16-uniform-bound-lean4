import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ReadyAngularGrowth
import Hilbert16.CleanRoom.Calculus.UnionLiftedEvaluation
import Hilbert16.CleanRoom.Tools.JointLawRetainedRoomEvaluation
/-! # Read actual formulas and columns on smaller common rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Set
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {T U : PacketTest F n b R}

/-- Smaller angular rooms keep the input and both determination functions.
The original scale and side power continue to measure safe columns.
Source: 03-separation.tex:91–112,142–172; 04-calculus.tex:46–77,95–158. -/
structure RetainedSubroom (T U : PacketTest F n b R) : Prop where
  same : T.SameInputs U
  anchor : T.workingAnchor ≤ U.workingAnchor
  start : T.geometry.commonStart ≤ U.geometry.commonStart
  rooms : ∀ sign j, (U.geometry.room sign j).domain ⊆ (T.geometry.room sign j).domain
  owners : ∀ sign j r, U.ownerRegion sign j r ⊆ T.ownerRegion sign j r
  background : ∀ sign j l z, z ∈ (U.geometry.room sign j).domain →
    (T.geometry.determination sign j).background z l = (U.geometry.determination sign j).background z l
  logarithm : ∀ sign j l z, z ∈ (U.geometry.room sign j).domain →
    (T.geometry.determination sign j).logarithm l z = (U.geometry.determination sign j).logarithm l z
  sidePower : T.geometry.sidePower = U.geometry.sidePower

namespace RetainedSubroom

end RetainedSubroom

end Hilbert16.CleanRoom
