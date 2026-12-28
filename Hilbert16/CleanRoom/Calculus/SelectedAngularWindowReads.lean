import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.AngularChartLaw
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
/-! # Angular reads over a selected controlled trial family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint
open Hilbert16.InversePackets.DatumEstimates

variable {Tag Tag' : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The angular estimate at a selected working request for one controlled
family. Bounds and numerical thresholds are common to its members.
Source: `03-separation.tex:91–105`; `04-calculus.tex:46–77,95–109,494–605`. -/
def AngularSelectedWindowReadsLedUsing (K : PacketCore Tag F n b)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (R W : PacketRequest m n k b) (lead : ℝ)
    (admission : ∀ {ι : Type}, ControlledPacketTests F b W ι → Prop) : Prop :=
  ∀ {ι : Type} (A : ControlledPacketTests F b W ι)
    (seed : ∀ i, PacketFlagEvaluation K (A.test i)), A.InAngularRooms →
      Nonempty (OrdinaryTaylorControl A W.taylorOrder) → admission A →
      (∀ i, (seed i).lift = mark (A.test i).path.freeLog) →
      ∃ M p : ℝ, 0 < M ∧ 0 < p ∧
        ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
          ∀ i sign (j : Fin m) z, ClearPoint (A.test i) sign j z →
            (A.test i).workingAnchor - W.backstep + lead < z.re → ForwardTarget A far i z →
            ∃ r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) ((seed i).lift sign j) ((A.test i).input z),
              BandRead K R M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) z.re) r ∧
              (((A.test i).geometry.room sign j).good z.re < signedHeight sign z →
                BandSeam K R (M * Real.exp (-p * (((A.test i).geometry.determination sign j).scale j z).re))
                  (seed i).lift r)

/-- The selected window reads on families carried by the chart. -/
def AngularSelectedWindowReadsLed (K : PacketCore Tag F n b) (D : PacketCore Tag' F n b) (power : ℝ)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (R W : PacketRequest m n k b) (lead : ℝ) : Prop :=
  AngularSelectedWindowReadsLedUsing K mark R W lead (fun A => ChartCarries D power A)

/-- At the working request of the angular answer, the chosen family has
one estimate on its controlled forward range.
Source: `04-calculus.tex:46–77,95–109,494–605`. -/
theorem selectedWindowReads_of_answer {K : PacketCore Tag F n b} {D : PacketData K}
    {continuation : RoomComplexPathSupply K D} (full : FullForwardData D)
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag} {R demand prepared : PacketRequest m n k b}
    {cut : CleanupTruncations K R} (answer : TargetAngularAnswerBody K D continuation R demand prepared cut)
    (joins : ∀ j, j ∈ (D.plan prepared).working.retainedJoins) :
    AngularSelectedWindowReadsLedUsing K mark R (D.plan prepared).working 0 (fun A => D.Admits prepared A) := by
  obtain ⟨_, _, read⟩ := bandReads_of_answer full R answer joins
  intro ι A seed angular taylor admission marks
  obtain ⟨M, p, M0, p0, atFar⟩ := read A seed admission taylor
  refine ⟨M, p, M0, p0, fun weight ε positive => ?_⟩
  obtain ⟨far, common, estimate⟩ := atFar weight ε positive
  exact ⟨far, common, fun i sign j z clear _ ready => estimate i sign j z clear ready⟩

#print axioms selectedWindowReads_of_answer

end Hilbert16.CleanRoom
