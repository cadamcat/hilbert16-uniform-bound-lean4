import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Coordinate.Values
/-!
# Forward evaluation of the ordinary coordinate leaf

A request is prepared by cutting its ordinary room to the ball of radius one
about the germ (`ballRoom`), so that the coordinate is bounded on every test of
the prepared request. An evaluation of `P` along a prepared test gives the
coordinate leaf evaluation with the same domains, representatives, lifts,
backgrounds, logarithms, background raws and cutoffs; only the raw jets change
to the jets of the coordinate values.
Source: 04-calculus.tex:93–127,210–285.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Request-level facts of the coordinate preparation: it refines, keeps every
control, is monotone in growth extensions, commutes with raising the side
weight, and its larger ordinary room lies within distance two of the germ.
Source: 04-calculus.tex:46–77,101–109. -/
structure CoordinateRequestFacts (m n k : ℕ) (b : Space n) : Prop where
  refines : ∀ R : PacketRequest m n k b, R.Refines (coordinatePrepare R)
  controlsSame : ∀ R : PacketRequest m n k b, (coordinatePrepare R).ControlsSame R
  growthExtension : ∀ L R : PacketRequest m n k b,
    L.GrowthExtension R → (coordinatePrepare L).GrowthExtension (coordinatePrepare R)
  raiseSideWeight : ∀ (R : PacketRequest m n k b) (W : ℝ),
    coordinatePrepare (R.raiseSideWeight W) = (coordinatePrepare R).raiseSideWeight W
  transition_uses : ∀ (R : PacketRequest m n k b) (t : TransitionRequest m), t ∈ R.transitions →
    (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈ (coordinatePrepare R).labels ∧
    ({ sign := t.sign, label := PacketLabel.child t.band t.prefixValues 0, backgroundNode := none,
        owner := t.band, region := .fringe } : PacketDomainUse m) ∈
        (coordinatePrepare R).domainUses
  larger_near : ∀ (R : PacketRequest m n k b) (z : ComplexSpace n),
    z ∈ (coordinatePrepare R).ordinary.larger → dist z (fun i => (b i : ℂ)) < 2

/-- The coordinate raw evaluation on the representatives of an original raw
evaluation: the same lift, the jets of the coordinate value. -/
def coordinateRawEvaluation (P : RealPacketField Tag F n b) (j : Fin n) {sign : Bool}
    {α : PacketLabel m} {D : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (V : LiftedEvaluation (P.core.raw sign α) D input) :
    LiftedEvaluation (coordinateRaw P j sign α) D input where
  lift := V.lift
  jet := fun word z => complexIndependentJet word (coordinateValue k j α) (input z)
  locally_represented := fun z hz => by
    obtain ⟨W, r, hW, hzW, htag, hrep⟩ := V.locally_represented z hz
    exact ⟨W, r, hW, hzW, htag, fun w hw => ⟨(hrep w hw).1, fun _ => rfl⟩⟩

/-- Evaluation of the coordinate leaf from an evaluation of `P` along a test of
a request refined by `R`: every field of `E` except the raw jets. -/
def coordinateEvaluation (P : RealPacketField Tag F n b) (j : Fin n)
    {R O : PacketRequest m n k b} (h : R.Refines O) {T : PacketTest F n b O} (E : PacketEvaluation P.core T) :
    PacketEvaluation (coordinateCore P j) (T.weaken h) :=
  let E' := E.weaken h
  { domain := E'.domain
    domain_open := E'.domain_open
    raw := fun _ _ => coordinateRawEvaluation P j (E'.raw _ _)
    coverageThreshold := E'.coverageThreshold
    coverage_ready := E'.coverage_ready
    requested_band := E'.requested_band
    lift := E'.lift
    root_lifts := E'.root_lifts
    raw_lift := E'.raw_lift
    background := E'.background
    logarithm := E'.logarithm
    background_lift := E'.background_lift
    logarithm_lift := E'.logarithm_lift
    background_identity := E'.background_identity
    logarithm_identity := E'.logarithm_identity
    backgroundRawDomain := E'.backgroundRawDomain
    backgroundRawDomain_open := E'.backgroundRawDomain_open
    backgroundRaw := E'.backgroundRaw
    backgroundRaw_lift := E'.backgroundRaw_lift
    terminalLift := E'.terminalLift
    raw_terminal_lift := E'.raw_terminal_lift
    backgroundRaw_terminal_lift := E'.backgroundRaw_terminal_lift
    background_zero_prefix := E'.background_zero_prefix
    background_zero_value := E'.background_zero_value
    requested_domains := E'.requested_domains
    cutoffDomain := E'.cutoffDomain
    cutoff := E'.cutoff }

/-- The forward evaluation of the coordinate leaf on prepared tests. -/
def coordinateEvaluate (P : RealPacketField Tag F n b) (j : Fin n)
    (h : ∀ R : PacketRequest m n k b, R.Refines (coordinatePrepare R))
    (R : PacketRequest m n k b) (T : PacketTest F n b (coordinatePrepare R))
    (E : PacketEvaluation P.core T) :
    PacketEvaluation (coordinateCore P j) (T.weaken (h R)) :=
  coordinateEvaluation P j (h R) E

/-- A coordinate uses the old sample on its original domain. The
prepared request includes each demand of the coordinate.
Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109,245–313. -/
theorem coordinateEvaluate_coverage (P : RealPacketField Tag F n b) (j : Fin n)
    (h : ∀ R : PacketRequest m n k b, R.Refines (coordinatePrepare R)) :
    PreparedCoverageTransport (C := P.core) (Q := coordinateCore P j)
      coordinatePrepare h (fun R _ hPO _ E =>
        coordinateEvaluation P j (PacketRequest.overlay_refines_right ((h R).trans hPO)) E) :=
  fun R _ hPO _ _ _ covered =>
    covered.weaken (PacketRequest.overlay_refines_right ((h R).trans hPO))

/-- The growth constant of the coordinate leaf: the coordinate and its jets
have modulus at most `|b j| + 2` on prepared rooms. -/
def coordinateGrowthConst (b : Space n) (j : Fin n) : ℝ :=
  Real.log (|b j| + 3)

end Hilbert16.OrdinaryPacketPackages
