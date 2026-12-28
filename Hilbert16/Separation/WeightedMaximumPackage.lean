import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.FixedCutEstimate
/-!
The weighted maximum estimate on the full coupled domain.

The repaired safe-column input carries the holomorphic proxy gauge's
regularity on the chosen cut (`CoupledLeftColumns.barrier_regular`); the
finite-area correction and the unbounded maximum principle then give one
common additive constant, independent of every weight. At the root there are
no source mechanisms, so sending the weight to infinity gives exact
vanishing. Source: §3, lines 799–899 and 1396–1407.
-/

namespace Hilbert16.Blueprint.Packages

open Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The repaired left-column regularity discharges the last analytic input of
the fixed-cut assembly, giving the frozen weighted estimate with constants
chosen before every weight. -/
theorem separation_weighted_maximum_proof (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (ratios : CoupledSourceRatios G B) (L : CoupledLeftColumns G B growth)
    (preliminary : PreliminaryCoupledDecay G B) :
    Nonempty (WeightedCoupledEstimate G B L) :=
  nonempty_weightedCoupledEstimate_of_diffContOnCl_barrier Q B growth ratios L preliminary
    (fun i => L.barrier_regular i)

end Hilbert16.Blueprint.Packages

#print axioms Hilbert16.Blueprint.Packages.separation_weighted_maximum_proof
