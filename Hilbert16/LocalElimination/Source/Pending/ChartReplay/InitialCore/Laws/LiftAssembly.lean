import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.OriginalFamilyIdentification
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.OriginalSelectedCertificate
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedAtoms
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedEvaluation
import Hilbert16.TerminalAtlas.InitialChartCore
/-! # Lifting the constant chart on a selected family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.TerminalAtlas
open Hilbert16.InversePackets.DatumEstimates

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}

local notation "Core" => initialChartCore C hm E C.freeDomain C.free_open Set.Subset.rfl

/-- A selected angular family and its retained histories give the full
constant chart lift. The ordinary interpolation certificate pays the
matching of complex inputs, the identifying real jets and all affine
constraints. The fixed atlases retain the original atom determinations.
Source: 03-separation.tex:91–112; 04-calculus.tex:108–122,223–241,663–794. -/
theorem initialChart_liftOfSelectedFamily
    {D : PacketData Core} {R Q : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b (D.plan Q).working ι)
    (old : ∀ i, PacketEvaluation Core (A.test i))
    (atoms : List (PacketAtom Core)) (points : ι → ℂ) (K : ComplexPathLiftControl)
    {I : OrdinaryInterpolationRequest n b} (S : OrdinaryInterpolationScheme I)
    (data : OrdinaryInterpolationFamilyInput S ι) (U : ControlledOrdinaryInterpolants data)
    (certificate : OriginalSelectedCertificate S (fun i => (A.test i).ordinary) data U points)
    (lowerOrder : I.lowerOrder = D.coherenceOrder)
    (order : D.coherenceOrder ≤ (D.plan R).working.jetOrder)
    (family : ControlledPacketTests F b (D.plan R).working ι)
    (covers : family.Covers (D.plan R).comparisons)
    (rooms : ∀ i, ChartTestRooms E (family.test i))
    (chart : (D.plan R).working.ordinary.larger ⊆ E.domain)
    (free : ∀ i, (family.test i).path.freeLog = (A.test i).path.freeLog)
    (values : ∀ i, (family.test i).ordinary.value = (U.completeTest i
      (D.plan R).working.jetOrder).value)
    (references : ∀ i, (family.test i).ordinary.real_reference = (U.family.test i).real_reference)
    (tags : ι → Bool → Fin m → FlagLift F)
    (rootTags : ∀ i, tags i true ⟨0, hm⟩ = tags i false ⟨0, hm⟩)
    (validTags : ∀ i sign j, InitialChartBandTagValid (family.test i) sign j (tags i sign j))
    (atomBandTags : ∀ i a, a ∈ atoms → ∀ sign j, initialChartAtomUsesBand a sign j →
      tags i sign j = (old i).lift sign j)
    (ordinary : ∀ i, points i ∈ (family.test i).ordinary.domain ∧
      (family.test i).ordinary.value (points i) ∈ E.domain)
    (bandSample : ∀ i sign j l, PacketAtom.background sign j l ∈ atoms ∨
      PacketAtom.logarithm sign j l ∈ atoms → points i ∈ ((family.test i).geometry.room sign j).domain)
    (anchor : ∀ i, (family.test i).workingAnchor ≤ (points i).re)
    (ready : ∀ i, family.threshold.Ready (family.test i).path (points i).re)
    (common : family.commonBound ≤ K.constant)
    (jetsBound : ∀ w u, (family.smallJets w).value u ≤ (K.smallJets w).value u)
    (error : ∀ u, family.geometry_error.value u ≤ K.geometryError.value u)
    (polylog : ∀ i, (family.test i).geometry.polylogPower ≤ K.polylogPower)
    (buffer : ∀ i, (family.test i).geometry.bufferPower ≤ K.bufferPower)
    (supply : PacketPathSupply Core D) (history : ι → supply.History)
    (historyRequest : ∀ i, (supply.state (history i)).request = (D.plan R).working)
    (historyTest : ∀ i, HEq ((supply.state (history i)).family.test ()) (family.test i))
    (historyTags : ∀ i, ((supply.state (history i)).evaluation ()).lift = tags i) :
    ∃ L : ComplexPacketLiftFamily A old atoms points K,
      L.supply = supply ∧
      (∀ i, (L.family.test i).geometry.room = (family.test i).geometry.room) ∧
      L.request = R ∧ (∀ i, ChartTestRooms E (L.family.test i)) ∧
      (∀ i a, a ∈ atoms → (a.evaluation (L.evaluation i)).lift =
        (a.evaluation (old i)).lift) ∧
      (∀ i (j : Fin n), (∀ z, (A.test i).ordinary.value z j = 0) →
        (∀ z, (L.family.test i).ordinary.value z j = 0) ∧
          (∀ u, (L.family.test i).ordinary.real_reference u j = 0)) ∧
      ∀ i (p : ℕ) (M : Fin p → Fin n → ℝ),
        (∀ z, OrdinaryConstraint b M ((A.test i).ordinary.value z)) →
          (∀ z, OrdinaryConstraint b M ((L.family.test i).ordinary.value z)) ∧
          (∀ u, OrdinaryConstraint b M
            (fun j => ((L.family.test i).ordinary.real_reference u j : ℂ))) := by
  classical
  obtain ⟨jets, input, zero, affine⟩ :=
    original_selected_packet_identification S A points data U certificate family.test
      free values references
  let seed (i : ι) : PacketFlagEvaluation Core (family.test i) :=
    initialChart_flagEvaluationAt (tags i) (rootTags i) (rooms i) chart (validTags i)
  have evaluation (i : ι) := initialChart_evaluation_retaining_atoms
    (old i) (seed i) chart atoms (atomBandTags i) (points i) (input i) (ordinary i)
    (fun sign j l h => bandSample i sign j l (.inl h))
    (fun sign j l h => bandSample i sign j l (.inr h))
  choose eval band _ domains atomTags germs using evaluation
  let lift : ComplexPacketLiftFamily A old atoms points K :=
    { request := R
      family := family
      evaluation := eval
      covers := covers
      order := order
      supply := supply
      history := history
      history_request := historyRequest
      history_test := historyTest
      history_lifts := fun i => (historyTags i).trans (band i).symm
      freeLog := free
      jets := by simpa only [lowerOrder] using jets
      input := input
      anchor := anchor
      ready := ready
      common_bound := common
      small_jets := jetsBound
      geometry_error := error
      polylog_bound := polylog
      buffer_bound := buffer
      domains := domains
      germs := germs }
  exact ⟨lift, rfl, fun _ => rfl, rfl, rooms, atomTags, zero, affine⟩

#print axioms initialChart_liftOfSelectedFamily

end Hilbert16.LocalElimination
