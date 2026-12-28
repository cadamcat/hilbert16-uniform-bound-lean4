import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BoundedWordStrips
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.CertifiedWordData
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.FinitePreparedLeavesCut
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFixedSeedInside
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveJointPoint
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedBoundedJointSource
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalCompanion
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalFit
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalSampler
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.Separation.SuccessorFamilies
/-! # The finite placed comparisons on the original marked tests

Only the packet data used by the terminal comparisons are replaced
by the data of the fitted visits. The word packets, their coefficients,
and their mixed symbols remain unchanged. The largest advance among
the finitely many companions works at the shared physical cut.
Source: `03-separation.tex:91–112,142–172,1335–1354`,
`04-calculus.tex:34–77,223–241,356–402,505–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K}
  {W : PacketRequest m n k b} {reserve : ℝ} {area : Set (ComplexSpace n)}
  {hm : 0 < m} {D : PacketData C} {S : RoomComplexPathSupply C D}

abbrev BoundedWord (d L : ℕ) := {w : List (ComplexDerivativeSlot d) // w.length ≤ L}

def leafExponents {d : ℕ} (leaves : Set (List (ComplexDerivativeSlot d) × Space m × ℝ))
    (w : List (ComplexDerivativeSlot d)) : Set (Space m) :=
  {ell | ∃ t, (w, ell, t) ∈ leaves}

def JointLeafRead (D : PacketData C) (S : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    (base : DerivativeChain C hm) (L : ℕ)
    (leaves : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ)) : Prop :=
  ∃ (data : ∀ w, PacketData (base.packet w))
    (U : Set (ComplexSpace n)) (jets : ℕ) (side : ℝ) (θ : Fin m → ℝ) (lead lag : ℝ),
    IsOpen U ∧ Blueprint.complexify b ∈ U ∧ (∀ j, 0 < θ j) ∧
    ∀ (room : Set (ComplexSpace n)) (words : PacketRequest m n k b) (c : CoreConfiguration D S room words),
      room ⊆ U → c.Marked mark → TerminalStripMode.familyWithin .bounded c.A → wordBound c.request' ≤ L →
      jets ≤ c.request'.jetOrder → jets ≤ c.request'.taylorOrder → side ≤ (D.plan c.Q).working.minimumSideWeight →
      (∀ j, (D.plan c.Q).working.maximumJoinEpsilon j ≤ θ j) →
      PreparedBoundedJointAlong c {base with data := data} leaves lead lag

set_option maxHeartbeats 4700000 in
theorem jointLeafRead_of_fitted (base : DerivativeChain C hm) (L : ℕ)
    (leaves : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ))
    (members : ∀ w : BoundedWord (n + k) L,
      FittedTerminalMember V (base.packet w.val) W reserve (leafExponents leaves w.val) area)
    (within : W.ordinary.larger ⊆ area)
    (real : RealNeighbourhood V.chart area) (bg : WindowBackgroundsIn V.chart area V.order)
    (ten : 10 ≤ W.taylorOrder) (carried : CarriedOn D V.chart V.power) :
    JointLeafRead D S V.mark base L leaves := by
  classical
  let I := BoundedWord (n + k) L
  letI : Fintype I := (List.finite_length_le (ComplexDerivativeSlot (n + k)) L).fintype
  let M := members ⟨[], Nat.zero_le _⟩
  let R := M.scalar.working M.seed
  let Dc : DerivativeChain C hm := { base with data := fun w =>
    if h : w.length ≤ L then (members ⟨w, h⟩).datum else base.data w }
  obtain ⟨lag, upper⟩ := (Set.finite_range (fun w : I => (members w).lag)).bddAbove
  obtain ⟨jets, side, width, θ, θ0, sample⟩ := M.sampler real bg within ten
  refine ⟨Dc.data, R.ordinary.smaller, jets, side, θ, width + 2 * max lag 0, lag,
    R.ordinary.smaller_open, R.ordinary.contains_germ, θ0, ?_⟩
  intro room words c inside marked bounded length jet taylor minSide angles
  have fits : (D.plan c.Q).working.ordinary.larger ⊆ R.ordinary.smaller :=
    subset_closure.trans (c.closed.trans inside)
  obtain ⟨controls, admitted⟩ := bounded
  have onChart : M.datum.carrier.Carries c.A := by
    rw [M.carrier]
    have held : CarriedOn D M.chart.chart M.chart.power := by rw [M.frame, M.power]; exact carried
    obtain ⟨roomEq, bgEq, powerEq⟩ := held
    change CarriedFamily M.chart.chart.realDomain M.chart.chart.realBackgroundFunction M.chart.power c.A
    rw [← roomEq, ← bgEq, ← powerEq]
    exact c.carried
  obtain ⟨Kc, Hc, points⟩ := sample (D.plan c.Q).working (jet.trans c.working.2.2.2.2.2.2.2.2.1)
    (taylor.trans c.working.2.2.2.2.2.2.2.2.2.1) minSide angles fits c.ι c.A
    (fun i => (c.seed i).lift) controls admitted onChart marked
  refine ⟨fun _ => W, Kc.constant, side, Kc.polylogPower, fun sign j i z inRoom heights below lead far => ?_⟩
  obtain ⟨ψ, T, strict, registered, _, strip, controlsT, past, holds⟩ :=
    points lag sign j i z inRoom heights below (Filter.Eventually.of_forall fun q => by
      have h := lead q
      unfold familyLead at h
      linarith) far
  have companions (w : I) :
      ∃ U : ControlledHistoryFamily (Dc.data w.val) W, FamilyFollows U T ∧
        ∀ ell ∈ leafExponents leaves w.val, TerminalLeafPlacementAtWorkingCut U ell lag := by
    have data : Dc.data w.val = (members w).datum := dif_pos w.property
    rw [data]
    have small : (members w).lag ≤ lag := upper (Set.mem_range_self w)
    obtain ⟨A, same, placed⟩ := M.follow (members w) registered
    have out (R' : PacketRequest m n k b) (eq : (members w).scalar.working (members w).seed = R') :
        ∃ U : ControlledHistoryFamily (members w).datum R', FamilyFollows U T ∧
          ∀ ell ∈ leafExponents leaves w.val, TerminalLeafPlacementAtWorkingCut U ell lag := by
      subst R'
      exact ⟨A, same, fun ell mem => (placed ell mem).mono small⟩
    exact out W (members w).common
  choose U follows placed using companions
  refine ⟨ψ, R, fun q => T.family.test q, strict,
    fun w hw => U ⟨w, hw.trans length⟩, ?_, fun x hx hw =>
      placed ⟨x.1, hw.trans length⟩ x.2.1 ⟨x.2.2, hx⟩⟩
  intro w hw
  let index : I := ⟨w, hw.trans length⟩
  have read := follows index
  have back : W.backstep = R.backstep := congrArg PacketRequest.backstep M.common.symm
  have bounds := read.within _ _ _ controlsT
  refine ⟨read.boundedTestStrips back.le strip, ?_, ?_, fun q => read.clauses (holds q), read.same⟩
  · intro q
    rw [(read.same q).2.1, back]
    exact past q
  · intro q
    exact ⟨((U index).family.geometry_bound q).trans bounds.2.1,
      (bounds.2.2.2.2 q).2.2, (bounds.2.2.2.2 q).1⟩

#print axioms jointLeafRead_of_fitted

end Hilbert16.CleanRoom.Route
