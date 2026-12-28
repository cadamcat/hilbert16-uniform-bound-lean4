import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.AngularChartLaw
import Hilbert16.CleanRoom.Calculus.AngularOrderBound
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WorkingRequests
/-! # The band reads of an angular law with one lead

The band reads of an angular law hold a lead past the cuts of the members (`AngularBandReadsAt`); the lead there is
chosen with the controls of the family, at each weight and accuracy. In the source the backstep of the coupled growth is
one length fixed by the lower rate constant, the number of levels and the safe length, before the family
(`03-separation.tex:435–500,1376–1394`); the limits and the free decays at an accuracy hold once finitely many rate and
gap inequalities hold, so the thresholds of the family pay them (`04-calculus.tex:46–53,66–72`). So the reads hold past
the cuts by one lead, fixed with the class of the request (its words, orders and rooms) before its angles, side weight
and backstep, for all controls, weights and accuracies (`AngularBandReadsLed`). `ChartReadLeads` and `RoomReadLeads` are
the band reads of `AngularChartLaw.bandReads` and of the laws of one room in this form, the working requests of one class
agreeing before the ceiling.
Source: `03-separation.tex:91–101,191–204,435–500,1376–1394`; `04-calculus.tex:40–77,95–109,197–205,494–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination

variable {Tag Tag' : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The band reads of a scalar at the clear points of every family of one working request within given controls, one
lead beyond the cuts of the members, whose seeds have as lifts the marks of the free logarithms of the members: the
lead is given before the controls and serves every weight and accuracy; the bound and the decay are fixed with the
controls, before the family.
Source: `03-separation.tex:91–101,1376–1394`; `04-calculus.tex:46–77,95–109,197–205,494–605`. -/
def AngularBandReadsLed (K : PacketCore Tag F n b) (D : PacketCore Tag' F n b) (power : ℝ)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (R W : PacketRequest m n k b) (lead : ℝ) : Prop :=
  ∀ hard : FamilyControls m, ∃ M p : ℝ, 0 < M ∧ 0 < p ∧
  ∀ {ι : Type} (A : ControlledPacketTests F b W ι)
    (seed : ∀ i, PacketFlagEvaluation K (A.test i)), A.WithinControls hard →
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

/-- Reads with one lead are reads with a lead at each weight and accuracy. -/
theorem AngularBandReadsLed.toAt {K : PacketCore Tag F n b} {D : PacketCore Tag' F n b} {power : ℝ}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag} {R W : PacketRequest m n k b} {lead : ℝ}
    (h : AngularBandReadsLed K D power mark R W lead) (lead0 : 0 ≤ lead) : AngularBandReadsAt K D power mark R W :=
  fun hard => by
    obtain ⟨M, p, M0, p0, read⟩ := h hard
    exact ⟨M, p, fun _ _ => lead, M0, p0, fun _ _ => lead0, read⟩

/-- The band reads of an angular law over a chart with one lead per class, in the form of `AngularChartLaw.bandReads`:
for each bound of the orders of a request, a bound of the orders of the working requests and a ceiling of the retained
angles are fixed; then every request which keeps the labels and has its orders below the bound fixes one working request
and one lead, and every request which agrees with it before the ceiling of its angles, has its retained angles below the
ceiling and a gap transition at every retained join is read with this lead at one working request which agrees with the
fixed one before the ceiling. The orders, the rooms and the words of a working request depend only on the class of the
request; its angles, side weight and backstep follow those of the request.
Source: `03-separation.tex:91–98,132–141,191–204,1376–1394`; `04-calculus.tex:46–77,95–109,128–134,197–205,494–605`. -/
def ChartReadLeads (K : PacketCore Tag F n b) (chart : PacketCore Tag' F n b) (power : ℝ)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  ∀ R₀ : PacketRequest m n k b, OrdinaryRequirementsAtGerm R₀ → ∀ T : ℕ,
    ∃ bound : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ R : PacketRequest m n k b, KeepsLabels R₀ R → R.OrdersBelow T →
      ∃ (W₀ : PacketRequest m n k b) (lead : ℝ), W₀.jetOrder ≤ bound ∧ W₀.taylorOrder ≤ bound ∧ 0 ≤ lead ∧
        ∀ R' : PacketRequest m n k b, R.SameBeforeCeiling R' →
          (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) → GapTransitionsAtJoins R' →
          ∃ W : PacketRequest m n k b, W₀.SameBeforeCeiling W ∧ W.WorkingBelow R' bound ∧ R'.Refines W ∧
            (∀ j, W.maximumJoinEpsilon j ≤ R'.maximumJoinEpsilon j) ∧
            AngularBandReadsLed K chart power mark R' W lead

/-- The band reads of an angular law of one room over a chart with one lead per class, in the form of
`TargetAngularRoomsUpTo` with the ceiling before the orders: for each request a ceiling of the retained angles is fixed,
since the angles do not depend on the number of derivatives or on the Taylor order; then for each bound of the orders a
room and a bound of the orders of the working requests; then every request which keeps the labels and has its orders
below the bound fixes one working request and one lead, and every request which agrees with it before the ceiling of its
angles, has its retained angles below the ceiling and a gap transition at every retained join is read with this lead
at one working request which agrees with the fixed one before the ceiling and whose larger box holds the room.
Source: `03-separation.tex:91–98,132–141,191–204,1376–1394`;
`04-calculus.tex:34–77,95–109,128–134,197–205,223–231,494–605`. -/
def RoomReadLeads (K : PacketCore Tag F n b) (chart : PacketCore Tag' F n b) (power : ℝ)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  ∀ R₀ : PacketRequest m n k b, OrdinaryRequirementsAtGerm R₀ →
    ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧ ∀ T : ℕ,
    ∃ room : Set (ComplexSpace n), IsOpen room ∧ Blueprint.complexify b ∈ room ∧ ∃ bound : ℕ,
      ∀ R : PacketRequest m n k b, KeepsLabels R₀ R → R.OrdersBelow T →
      ∃ (W₀ : PacketRequest m n k b) (lead : ℝ), W₀.jetOrder ≤ bound ∧ W₀.taylorOrder ≤ bound ∧ 0 ≤ lead ∧
        ∀ R' : PacketRequest m n k b, R.SameBeforeCeiling R' →
          (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) → GapTransitionsAtJoins R' →
          ∃ W : PacketRequest m n k b, room ⊆ W.ordinary.larger ∧ W₀.SameBeforeCeiling W ∧
            W.WorkingBelow R' bound ∧ R'.Refines W ∧ (∀ j, W.maximumJoinEpsilon j ≤ R'.maximumJoinEpsilon j) ∧
            AngularBandReadsLed K chart power mark R' W lead

/-- Reads of one room with one lead per class are reads over the chart with one lead per class: the ceiling fixed
before the orders serves each bound. -/
theorem RoomReadLeads.chartReads {K : PacketCore Tag F n b} {chart : PacketCore Tag' F n b} {power : ℝ}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag} (h : RoomReadLeads K chart power mark) :
    ChartReadLeads K chart power mark := by
  intro R₀ germ T
  obtain ⟨ceiling, positive, answerT⟩ := h R₀ germ
  obtain ⟨_, _, _, bound, answer⟩ := answerT T
  refine ⟨bound, ceiling, positive, fun R keeps below => ?_⟩
  obtain ⟨W₀, lead, jet₀, taylor₀, lead0, reads⟩ := answer R keeps below
  refine ⟨W₀, lead, jet₀, taylor₀, lead0, fun R' same small gaps => ?_⟩
  obtain ⟨W, -, class₀, working, into, held, read⟩ := reads R' same small gaps
  exact ⟨W, class₀, working, into, held, read⟩

#print axioms AngularBandReadsLed.toAt
#print axioms RoomReadLeads.chartReads

end Hilbert16.CleanRoom
