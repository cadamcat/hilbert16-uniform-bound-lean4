import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.BranchTubes
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.FarReads
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedFirstBandFromWindowReads
import Hilbert16.CleanRoom.Calculus.PreparedRecorded
import Hilbert16.CleanRoom.Calculus.PreparedWindowBandSeams
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.SelectedBoundedPreparedReplies
import Hilbert16.CleanRoom.Calculus.SelectedWindowNativeReply
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Far atlas reads from a bounded prepared scalar reply -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open JointGrowth JointGrowth.ReserveDraft

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {K C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀}
  {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)}
  {D : PacketData K} {supply : RoomComplexPathSupply K D}

/-- The selected scalar reply and the chart class at its working order
give the atlas estimates on a far real region. The same earlier admission
serves the chart's rays and the scalar's literal first-band reading.
Source: `03-separation.tex:91–147`; `04-calculus.tex:42–77,199–241,540–605,663–694,795–869`. -/
theorem atlasFarReads_of_selectedBoundedReply
    (anchors : PacketRegimeWitness C₀) {T : ℝ} (nonneg : 0 ≤ T) (wide : farFree F T ⊆ V.chart.freeDomain)
    (background : K.background = V.chart.background) (logarithm : K.logarithm = V.chart.logarithm)
    (services : PreparedRoomServices V near) (full : FullForwardData D)
    (carrier : ∀ (Q : PacketRequest m n k b) {ι : Type}
      (B : ControlledPacketTests F b
        ((D.plan Q).working.familyAdmission (D.familyReserve Q) (D.familyReserve_nonnegative Q)) ι),
      ChartCarries V.chart V.power B → D.carrier.Carries B)
    (native : SelectedBoundedPreparedRepliesInReservedClasses D supply V.mark) :
    AtlasFarReads V.chart K.toPacketAtlas := by
  apply atlasFarReads_of_preparedFirstBand anchors nonneg wide background logarithm
  intro R _
  let words := R.derivatives.sup List.length
  have ones (j : Fin m) : (0 : ℝ) < (fun _ : Fin m => (1 : ℝ)) j := one_pos
  let initial := windowWordRequest m k b words 0 0 Finset.univ ones
  have germ : OrdinaryRequirementsAtGerm initial := by
    intro U impossible
    change U ∈ ([] : List (Set (ComplexSpace n))) at impossible
    simp at impossible
  have gaps : GapTransitionsAtBands initial := by
    intro sign j
    exact wordRequest_gaps (m := m) (k := k) (c := b) (N := words) (β := 0)
      (held := Finset.univ) ones sign j (Finset.mem_univ j)
  obtain ⟨needed, lead, lead0, chooseWorking⟩ := native initial germ gaps initial.derivatives
  let prototype := windowWordRequest m k b words needed 0 Finset.univ ones
  have keeps : KeepsLabels initial prototype :=
    ⟨rfl, rfl, rfl, fun _ hw => hw, rfl, rfl, Nat.zero_le _, Nat.zero_le _, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨key, bound, replyCap, _, _, replyCap0, select⟩ :=
    chooseWorking prototype keeps (fun _ hw => hw) le_rfl le_rfl
  obtain ⟨frameCap, frameCap0, room, readRays⟩ := services.realRays anchors bound
  let angles j := min (replyCap j) (frameCap j)
  have angles0 j : 0 < angles j := lt_min (replyCap0 j) (frameCap0 j)
  let request := windowWordRequest m k b words needed 0 Finset.univ angles0
  have same : prototype.SameBeforeCeiling request :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, Q, _, _, _, _, held, jet, taylor, classOfReply, _, reply⟩ :=
    select request same (fun j _ => min_le_left _ _)
  let W := (D.plan Q).working
  let reserve := D.familyReserve Q
  have reserve0 : 0 ≤ reserve := D.familyReserve_nonnegative Q
  let total := lead + max key.2 0
  have pad : lead + reserve ≤ total := add_le_add_right classOfReply.2 lead
  have total0 : 0 ≤ total := add_nonneg lead0 (le_max_right _ _)
  have below (j : Fin m) : (W.familyAdmission reserve reserve0).maximumJoinEpsilon j ≤ frameCap j :=
    (held j (Finset.mem_univ j)).trans_le (min_le_right _ _)
  obtain ⟨jets, gap, gap0, rays⟩ := readRays (W.familyAdmission reserve reserve0) jet taylor below
  have window : AngularPreparedWindowReadsLed K V.chart V.power V.mark request W reserve reserve0 total :=
    reply.selectedWindowEquationRead_of_admission full (carrier Q) pad
  have read : PreparedFirstBandReadsAt K V.chart V.mark V.power request W reserve reserve0 :=
    AngularPreparedWindowReadsLed.preparedFirstBand window total0
  have sub : R.derivatives ⊆ request.derivatives := by
    intro word mem
    change word ∈ (wordRequest m k b words 0 Finset.univ angles0).derivatives
    exact mem_wordRequest (Finset.le_sup (f := List.length) mem)
  refine ⟨W, reserve, reserve0, near bound, jets, gap, room.opened, room.contains, gap0, ?_, rays⟩
  intro hard
  obtain ⟨physical, physical0, atFamily⟩ := read hard
  refine ⟨physical, physical0, ?_⟩
  intro ι B
  dsimp only
  intro seed within ordinary carried marks
  obtain ⟨M, M0, final⟩ := atFamily B seed within ordinary carried marks
  refine ⟨M, M0, fun weight ε ε0 => ?_⟩
  obtain ⟨far, common, reads⟩ := final weight ε ε0
  refine ⟨far, common, fun i sign t clear after target => ?_⟩
  obtain ⟨rep, band⟩ := reads i sign t clear after target
  exact ⟨rep, band.ofWords sub⟩

#print axioms atlasFarReads_of_selectedBoundedReply

end Hilbert16.CleanRoom
