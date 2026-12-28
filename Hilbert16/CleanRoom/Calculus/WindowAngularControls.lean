import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.AngularReadLeads
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.RequestRooms.AngularRooms
/-! # Angular reads with anchor-window Taylor control -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint JointGrowth

variable {Tag Tag' : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The uniform controlled-family data used by an angular read. The Taylor
control supplies the small jets on each fixed window about the path anchors.
Source: `02-flags.tex:288–336,581–634`; `04-calculus.tex:40–77,735–786`. -/
structure _root_.Hilbert16.Blueprint.ControlledPacketTests.WithinWindowControls
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) (K : FamilyControls m) : Prop where
  hard : A.WithinHard K
  explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep)
  floor : FloorAfterStarts A
  buffers : ∀ i, (A.test i).geometry.bufferPower ≤ 8
  jets : ∃ T : OrdinaryTaylorControl A R.taylorOrder, T.constant ≤ K.jets ∧
    ∀ L u, (T.smallJets L).value u ≤ (K.smallJets L).value u

/-- An angular family with its Taylor control lies within uniform controls. -/
theorem _root_.Hilbert16.Blueprint.ControlledPacketTests.exists_windowControls
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    (angular : A.InAngularRooms)
    (explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep))
    (floor : FloorAfterStarts A) (buffers : ∀ i, (A.test i).geometry.bufferPower ≤ 8)
    (taylor : Nonempty (OrdinaryTaylorControl A R.taylorOrder)) : ∃ c : FamilyControls m, A.WithinWindowControls c := by
  obtain ⟨c, hard⟩ := Hilbert16.Blueprint.ControlledPacketTests.exists_hard angular
  obtain ⟨T⟩ := taylor
  let c' : FamilyControls m := { c with
    smallJets := fun L => addModulus (c.smallJets L) (T.smallJets L)
    jets := T.constant }
  have hard' : A.WithinHard c' :=
    { hard with
      smallJets := fun L u => (hard.smallJets L u).trans (le_add_of_nonneg_right ((T.smallJets L).nonnegative u)) }
  exact ⟨c', hard', explicit, floor, buffers,
    ⟨T, le_rfl, fun L u => le_add_of_nonneg_left ((c.smallJets L).nonnegative u)⟩⟩

/-- The angular estimate at a selected working request and lead, with
uniform bounds and anchor-window control of the ordinary tests.
Source: `03-separation.tex:91–101,1376–1394`; `04-calculus.tex:46–77,95–109,197–205,494–605`. -/
def AngularWindowBandReadsLed (K : PacketCore Tag F n b) (D : PacketCore Tag' F n b) (power : ℝ)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (R W : PacketRequest m n k b) (lead : ℝ) : Prop :=
  ∀ hard : FamilyControls m, ∃ M p : ℝ, 0 < M ∧ 0 < p ∧
  ∀ {ι : Type} (A : ControlledPacketTests F b W ι)
    (seed : ∀ i, PacketFlagEvaluation K (A.test i)), A.WithinWindowControls hard →
      Nonempty (OrdinaryTaylorControl A W.taylorOrder) → ChartCarries D power A →
      (∀ i, (seed i).lift = mark (A.test i).path.freeLog) →
      ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
        ∀ i sign (j : Fin m) z, ClearPoint (A.test i) sign j z →
          (A.test i).workingAnchor - W.backstep + lead < z.re → ForwardTarget A far i z →
          ∃ r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) ((seed i).lift sign j) ((A.test i).input z),
            BandRead K R M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) z.re) r ∧
            (((A.test i).geometry.room sign j).good z.re < signedHeight sign z →
              BandSeam K R (M * Real.exp (-p * (((A.test i).geometry.determination sign j).scale j z).re))
                (seed i).lift r)

#print axioms Hilbert16.Blueprint.ControlledPacketTests.exists_windowControls

end Hilbert16.CleanRoom
