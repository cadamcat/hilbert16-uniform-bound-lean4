import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RealLiftLocalConstancy
import Hilbert16.Blueprint.Systems
/-!
# Reselecting a global lift without changing actual packet functions

The new lift agrees with the original one at every actual real point. The
atlas, primitive determinations, cutoffs, functions, trees and product domain
are retained. Only the labels of the selected real representatives change.
Source: 04-calculus.tex:95–109,280–313; 05-elimination.tex:419–450,649–673.
-/

noncomputable section

namespace Hilbert16.Blueprint

/-- Retain the actual representative and its domain, changing only its lift
certificate along the supplied equality.
Source: 04-calculus.tex:95–109. -/
def RepresentativeAt.withLift {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d}
    {lift lift' : Tag} {x : ComplexSpace d} (r : RepresentativeAt g lift x)
    (h : lift = lift') : RepresentativeAt g lift' x where
  representative := r.representative
  contains := r.contains
  same_lift := r.same_lift.trans h

/-- Keep every actual packet field, with the selected global function L.
All real representatives are the original representatives with equal lift
certificates; their values and domains remain definitionally the same.
Local constancy uses only agreement on the unchanged actual real domain.
Source: 04-calculus.tex:95–109,280–313; 05-elimination.tex:419–450,649–673. -/
def PacketCore.reselectRealLift {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain) :
    PacketCore Tag F n b :=
  { C with
    realLift := L
    realLift_locally_fixed := realLift_locally_fixed_of_eqOn C L hL
    realCentral := fun x hx => (C.realCentral x hx).withLift (hL hx).symm
    realRawRoot := fun sign x hx => (C.realRawRoot sign x hx).map
      (fun r => r.withLift (hL hx).symm)
    realFunction_identity := C.realFunction_identity
    realLogarithm := fun x hx i => (C.realLogarithm x hx i).withLift (hL hx).symm
    realBackground := fun x hx i => (C.realBackground x hx i).withLift (hL hx).symm
    realScale_identity := C.realScale_identity
    realBackground_identity := C.realBackground_identity
    real_logarithm_values := C.real_logarithm_values
    real_background_values := C.real_background_values
    real_background_bounded := C.real_background_bounded }

end Hilbert16.Blueprint
