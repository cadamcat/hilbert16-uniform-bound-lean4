import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
/-! # Power domains at every prefix of the finite calculation, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Metric

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

namespace Layout

end Layout

namespace Segment

variable (C : Segment X I E)

open Classical in

/-- Freeze precisely the old free variables. All other coordinates
remain independent, including a trial unknown. -/

def freezeSel (fr : Fin kF → Fin X.k) (Z : Endpoint source) (a : ℕ) (x : Space (Z.n + Z.k)) : Space (Z.n + Z.k) :=
  fun i => if ∃ j, i.val = Z.n + (C.retention.free (fr j)).val then Z.anchors.point a i else x i

/-- A ball at fixed original free variables, with absolute increments
in the added ones. Source: `05-elimination.tex:96–98,495–506`. -/

def boxSel (fr : Fin kF → Fin X.k) (Z : Endpoint source) (a : ℕ) (radius : ℝ) : Set (Space (Z.n + Z.k)) :=
  {x | dist x (Z.anchors.point a) < radius ∧ C.freezeSel fr Z a x = x}

end Segment

end Hilbert16.CleanRoom


