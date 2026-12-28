import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.BoundaryLists
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalCounts
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonEnd
import Hilbert16.CleanRoom.CommonEndpointOrder
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FamilyGeneratorBounds
import Hilbert16.CleanRoom.FamilyJacobians
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.GeneratedSteps
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InitialEquations
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.SharedPowers
import Hilbert16.CleanRoom.SharedProfile
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.UniformPrefixPowers
/-! # The common inverse powers and the actual endpoint orders

The shared profile retains the actual endpoint record and exogenous
orders, with the available source exponent strictly below the fixed
inverse source exponent. Source: `05-elimination.tex:383–435,495–526,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E Z U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {B : Segment Y J U} {N : Layout B e r} {S : LiftRequest X I N}
  {V : Segment X I E} {W : Segment X I Z} {M : Layout V e r}
  {fixed : PrefixData J}

set_option maxHeartbeats 2600000 in
theorem orderedThrough.shared_powers_with_orders (calculus : Packages.FormulaPacketClosure source)
    (ref : S.orderedThrough W B.changes.length) (base : fixed.agrees B)
    (order : ℕ) (args : ℕ → List AnalyticProfile) :
    let out := commonPowers fixed order
    ∃ profile : PrefixData I,
      (profile.powers profile.shape.length).availableSource < (profile.powers profile.shape.length).inverseSource ∧
      ∀ {D E : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
      (R : LiftRequest X I L) {V : Segment X I E} (M : Layout V e r),
      R.mode.fresh = 1 → R.mode = S.mode → R.width = S.width → R.retention = S.retention →
      L.Regular → L.Controlled fixed R.centerClockWidth (max order 2 + 1) none →
      R.keeps M → M.records = R.liftSlots L.records → M.exogenous = R.liftSlots L.exogenous →
      (∀ᶠ i in atTop, ∀ j, V.atStart (E.anchors.point i) (Fin.natAdd I.n (V.retention.free j)) =
        X.anchors.point (V.index i) (Fin.natAdd X.n j)) →
      (∀ i c, V.changes[i]? = some c → V.validChange i c) →
      V.StoredStart → R.generated E → R.orderedThrough V C.changes.length → R.hitCharges V →
      (∀ a, V.equations a = thicknessEquations R.mode fixed.equations a) →
      (∀ a, AnalyticSite.signatures (V.sites a) (args a)) →
      RoomIn E.anchors.point (V.hitScale R.ambientReferenceWidth) (R.mode.power * out.availableSource)
        (frozenSlice V.oldFree E.anchors.point) E.field.core.realDomain →
      M.JacobianBound id M.anchor (V.hitScale R.ambientReferenceWidth)
        (R.mode.power * out.inverseJacobian) →
      PrefixInvariant V profile R.ambientReferenceWidth order ∧
        M.Bounds (V.hitScale R.ambientReferenceWidth) order (profile.powers profile.shape.length)
          none ∧ List.ofFn M.records = profile.recordOrder profile.shape.length ∧
        List.ofFn M.exogenous = profile.exogenousOrder profile.shape.length := by
  intro out
  let data := S.endpointOrders fixed (S.replayData fixed W args)
  have size : 0 < data.shape.length := ref.finish.counts.2.2
  obtain ⟨p, available, margin, applyPowers⟩ := Layout.family_profile_of_jacobians data S.retention order
    (S.mode.power * out.availableSource) (S.mode.power * out.inverseJacobian) calculus.2.2.2 size
  let profile := (data.ordered S.retention).withPowers p
  have terminal : profile.powers profile.shape.length = p :=
    (data.ordered S.retention).withPowers_last p size
  refine ⟨profile, ?_, ?_⟩
  · rw [terminal, available]
    exact margin
  intro D E C L R V M thick mode width place regular controlled keep recs extra free valid
    saved made history charges eqs sites room inv
  obtain ⟨agree, generators, first, records, last⟩ := ref.shared_profile calculus base history
    thick mode width place regular controlled recs extra made charges eqs sites
  obtain ⟨lim, units⟩ := keep.common_scale calculus
  obtain ⟨i, _, start, stored, _⟩ := saved
  rw [mode] at room inv
  have controlled := applyPowers M R.ambientReferenceWidth i lim units agree history.finish.counts.2.1
    (history.1.trans place) free generators first records last start stored room inv valid
  exact ⟨controlled.1,controlled.2,records.trans (data.ordered_last S.retention).1.symm,
    last.trans (data.ordered_last S.retention).2.symm⟩

#print axioms orderedThrough.shared_powers_with_orders

end Hilbert16.CleanRoom.LiftRequest
