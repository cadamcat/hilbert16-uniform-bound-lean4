import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Data
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Plan
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Responses
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Retype
/-! # Retaining planned estimates on all controlled function families -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- All-family planned estimates of the base give all-family planned
estimates on the same function data. The response retains the finite raw
and background truncations selected before its controlled family.
Source: 04-calculus.tex:46–77,95–158,228–231,623–652. -/
def Input.planned (I : Input n b) (P : RealPacketField Tag F n b)
    (E₀ : PlannedPacketEstimates P.data) : PlannedPacketEstimates (I.data P) where
  response R ι A h E := I.responseOfBase P
    (E₀.response (I.prepare (I.preplan P R).working) ι (retypeFamily A) h
      (fun i => flagToCore (E i)))
  transition := by
    intro R ι A h E t ht
    exact I.responseOfBase_transition P
      (E₀.response (I.prepare (I.preplan P R).working) ι (retypeFamily A) h
        (fun i => flagToCore (E i))) t ht
  background := by
    intro R ι A h E node sign l t ht matchAt
    exact (I.responseOfBase_background P
      (E₀.response (I.prepare (I.preplan P R).working) ι (retypeFamily A) h
        (fun i => flagToCore (E i))) node sign l t ht matchAt).trans
      (E₀.background (I.prepare (I.preplan P R).working) ι (retypeFamily A) h
        (fun i => flagToCore (E i)) node sign l t
          ((I.preplan_refines_base P R).2.2.2.2.2.2.1 t ht) matchAt)

end Hilbert16.OrdinaryPacketPackages.FunctionSource
