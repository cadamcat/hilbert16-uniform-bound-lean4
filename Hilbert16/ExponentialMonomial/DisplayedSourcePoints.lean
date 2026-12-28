import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorSourceGerms
import Hilbert16.PacketCalculus.CurrentMonomial
/-! # One actual Taylor realization at each displayed source point -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Q : PacketRequest m n k b}
  {T : PacketTest F n b Q}

/-- The original representatives at one actual band point. The same room and
valuation serve every literal coefficient of the source expansion.
Source: 04-calculus.tex:95–109,315–367,407–452. -/
structure DisplayedSourcePointData (E : PacketEvaluation C T) (gamma : Space m)
    (sign : Bool) (band : Fin m) (alpha : Space band.val) (z : ℂ) where
  /-- The room uses the exact original displayed term list.
  Source: 04-calculus.tex:315–354,407–452. -/
  room : TaylorRoom C sign band (displayedTerms C gamma sign band alpha)
  /-- The actual input point belongs to this room.
  Source: 04-calculus.tex:95–109,407–452. -/
  input_mem : T.input z ∈ room.domain
  /-- The room retains the original evaluation's lift.
  Source: 04-calculus.tex:95–100,315–354. -/
  same_lift : room.room.lift = E.lift sign band
  /-- Every coefficient is evaluated in this one actual atom realization.
  Source: 04-calculus.tex:356–367,407–452. -/
  realization : TaylorSourceRealization room

end Hilbert16.ExponentialMonomial
