import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.AngularDatumLaw
import Hilbert16.CleanRoom.Calculus.AngularOrderBound
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.AskedAllBands
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # Angular laws over the families of a chart

An angular law over a chart at a side power names this chart: its datum has the real room and the real backgrounds of
the chart and the side power as its bound, so it is asked on the families which the chart carries. A law with one room
keeps one room of the angular estimates for every order. For each bound of the orders of a request the law fixes a
bound of the orders of its working requests and a ceiling of the retained angles; below them it reads its scalar at the
clear points of every family of one working request which the chart carries, with the backstep of the request. A
request read only for its words is read without retained joins, with its angles lowered below any ceiling.
Source: `02-flags.tex:305–336,597–617,659–697`; `03-separation.tex:78–112`; `04-calculus.tex:36–77,95–109,223–241,494–605,663–694`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag Tag' : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}

/-- An angular datum law whose datum carries the families of a chart at a side power.
Source: `03-separation.tex:78–112`; `04-calculus.tex:46–77,110–122,197–205,494–605`. -/
def AngularChartLaw (K : PacketCore Tag F n b) (chart : PacketCore Tag' F n b) (power : ℝ)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  ∃ (D : PacketData K) (continuation : RoomComplexPathSupply K D),
    CarriedOn D chart power ∧ AngularDatumLawWith K D continuation mark

/-- An angular law over a chart is an angular datum law. -/
theorem AngularChartLaw.law {K : PacketCore Tag F n b} {chart : PacketCore Tag' F n b} {power : ℝ}
    (h : AngularChartLaw K chart power mark) : AngularDatumLaw K := by
  obtain ⟨D, continuation, _, law⟩ := h
  exact ⟨D, continuation, mark, law⟩

/-- A law over a chart is a law over every chart with the same real room and real backgrounds. -/
theorem AngularChartLaw.of_chart {K : PacketCore Tag F n b} {chart : PacketCore Tag' F n b}
    {chart' : PacketCore Tag' F n b} {power : ℝ} (h : AngularChartLaw K chart power mark)
    (room : chart'.realDomain = chart.realDomain)
    (background : chart'.realBackgroundFunction = chart.realBackgroundFunction) : AngularChartLaw K chart' power mark := by
  obtain ⟨D, continuation, ⟨hr, hb, hs⟩, law⟩ := h
  exact ⟨D, continuation, ⟨hr.trans room.symm, hb.trans background.symm, hs⟩, law⟩

open Hilbert16.InversePackets.DatumEstimates in
/-- An angular datum law over a chart at a side power whose estimates keep one room for every order: the datum has the
real room and the real backgrounds of the chart, and the power bounds the side powers.
Source: `03-separation.tex:78–98`; `04-calculus.tex:34–77,197–205,223–231,494–605`. -/
def AngularRoomChartLaw {Tag' : Type} (K : PacketCore Tag F n b) (chart : PacketCore Tag' F n b) (power : ℝ)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  ∃ (D : PacketData K) (continuation : RoomComplexPathSupply K D),
    CarriedOn D chart power ∧ AngularDatumLawWith K D continuation mark ∧ TargetAngularRoomsUpTo K D continuation mark

/-- The law with one room over a chart is an angular law over the chart. -/
theorem AngularRoomChartLaw.chartLaw {Tag' : Type} {K : PacketCore Tag F n b} {chart : PacketCore Tag' F n b}
    {power : ℝ} (h : AngularRoomChartLaw K chart power mark) : AngularChartLaw K chart power mark := by
  obtain ⟨D, continuation, carrier, law, _⟩ := h
  exact ⟨D, continuation, carrier, law⟩

/-- An angular datum law over a served chart whose estimates keep one room for every order: the datum has the real
room and the real backgrounds of the chart, and the power of its service bounds the side powers.
Source: `03-separation.tex:78–98`; `04-calculus.tex:34–77,197–205,223–231,494–605`. -/
def AngularRoomLaw {C : PacketCore Tag F n b} (V : ServedChart C) (K : PacketCore Tag F n b) : Prop :=
  AngularRoomChartLaw K V.chart V.power V.mark

/-- The law with one room is an angular law over the chart. -/
theorem AngularRoomLaw.law {C K : PacketCore Tag F n b} {V : ServedChart C} (h : AngularRoomLaw V K) :
    AngularChartLaw K V.chart V.power V.mark :=
  AngularRoomChartLaw.chartLaw h

section Reads

open Set Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination

variable {K : PacketCore Tag F n b}

/-- Clear-point estimates at the selected request, on the literal readings of its earlier admissions. -/
def AdmittedAngularBandReadsAt (K : PacketCore Tag F n b) (D : PacketData K)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (R prepared : PacketRequest m n k b) : Prop :=
  let W := (D.plan prepared).working
  let reference := W.familyAdmission (D.familyReserve prepared) (D.familyReserve_nonnegative prepared)
  let fit := W.refines_familyAdmission (D.familyReserve_nonnegative prepared)
  ∀ hard : FamilyControls m, ∃ (M p : ℝ) (lead : ℝ → ℝ → ℝ), 0 < M ∧ 0 < p ∧ (∀ weight ε, 0 ≤ lead weight ε) ∧
  ∀ {ι : Type} (B : ControlledPacketTests F b reference ι),
    let A := B.weaken fit rfl
    ∀ seed : ∀ i, PacketFlagEvaluation K (A.test i), B.WithinControls hard →
      Nonempty (OrdinaryTaylorControl B reference.taylorOrder) → D.carrier.Carries B →
      (∀ i, (seed i).lift = mark (A.test i).path.freeLog) →
      ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
        ∀ i sign (j : Fin m) z, ClearPoint (A.test i) sign j z →
          (A.test i).workingAnchor - W.backstep + lead weight ε < z.re → ForwardTarget A far i z →
          ∃ r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) ((seed i).lift sign j) ((A.test i).input z),
            BandRead K R M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) z.re) r ∧
            (((A.test i).geometry.room sign j).good z.re < signedHeight sign z →
              BandSeam K R (M * Real.exp (-p * (((A.test i).geometry.determination sign j).scale j z).re))
                (seed i).lift r)

/-- An answer at every band reads the scalar at the clear points of every family of the working request which the chart
of its datum carries, a lead beyond the cuts.
Source: `04-calculus.tex:46–77,95–109,197–205,494–605`. -/
theorem bandReads_of_admittedAnswerAll {D : PacketData K} {continuation : RoomComplexPathSupply K D}
    (full : FullForwardData D) {R demand prepared : PacketRequest m n k b} {cut : CleanupTruncations K R}
    (asked : TargetAngularAnswerAll K D continuation mark R demand prepared cut) :
    R.Refines (D.plan prepared).working ∧
      (∀ j, (D.plan prepared).working.maximumJoinEpsilon j ≤ R.maximumJoinEpsilon j) ∧
      AdmittedAngularBandReadsAt K D mark R prepared := by
  obtain ⟨into, held, reads⟩ := bandReads_of_answerAll_all full R asked
  refine ⟨into, held, fun hard => ?_⟩
  obtain ⟨M, p, lead, M0, p0, lead0, read⟩ := reads hard
  refine ⟨M, p, lead, M0, p0, lead0, ?_⟩
  intro ι B A seed hardB taylor carried marks weight ε hε
  obtain ⟨far, common, at_far⟩ := read B seed hardB taylor carried marks weight ε hε
  refine ⟨far, common, fun i sign j z clear lead target => at_far i sign j z clear (by linarith)
    ⟨by linarith, target.2.1, target.2.2⟩⟩

/-- The angular law of a scalar over a chart, for each bound of the orders of a request, fixes a bound of the orders of
the working requests and a ceiling of the retained angles; every request which keeps the labels, has its orders and
words below the bound, its retained angles below the ceiling and a gap transition at every retained join is read at the
clear points of every family of one working request which the chart carries. The working request has a backstep at
least that of the request, its angles at most those of the request, and at the retained joins of the request at least a
quarter of them (`WorkingBelow`). Source: `03-separation.tex:91–98,132–141`; `04-calculus.tex:46–77,95–109,128–134,197–205,494–605`. -/
theorem AngularChartLaw.bandReads {Tag' : Type} {chart : PacketCore Tag' F n b} {power : ℝ}
    (law : AngularChartLaw K chart power mark) (R : PacketRequest m n k b) (germ : OrdinaryRequirementsAtGerm R) (T : ℕ) :
    ∃ bound : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ R' : PacketRequest m n k b, KeepsLabels R R' → R'.OrdersBelow T →
        (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) → GapTransitionsAtJoins R' →
        ∃ (D : PacketData K) (prepared : PacketRequest m n k b),
          let W := (D.plan prepared).working
          W.WorkingBelow R' bound ∧ R'.Refines W ∧
          (∀ j, W.maximumJoinEpsilon j ≤ R'.maximumJoinEpsilon j) ∧
          CarriedOn D chart power ∧ AdmittedAngularBandReadsAt K D mark R' prepared := by
  obtain ⟨D, continuation, carrier, _, _, _, full, estimates⟩ := law
  obtain ⟨bound, ceiling, positive, answer⟩ := estimates R germ T
  refine ⟨bound, ceiling, positive, fun R' keeps below small gaps => ?_⟩
  obtain ⟨demand, prepared, cut, working, asked⟩ := answer R' keeps below small gaps
  obtain ⟨refines, angles, reads⟩ := bandReads_of_admittedAnswerAll full asked
  exact ⟨D, prepared, working, refines, angles, carrier, reads⟩

/-- The angular law of a scalar over a chart reads a request for its words: one bound of the orders of the working
requests is fixed with the words and orders, and below every positive ceiling the request without retained joins and
with its angles lowered below the ceiling is read at the clear points of every family of one working request which the
chart carries. Source: `03-separation.tex:91–98`; `04-calculus.tex:46–77,95–109,128–134,197–205,494–605`. -/
theorem AngularChartLaw.firstReads {Tag' : Type} {chart : PacketCore Tag' F n b} {power : ℝ}
    (law : AngularChartLaw K chart power mark) (R : PacketRequest m n k b) (germ : OrdinaryRequirementsAtGerm R) :
    ∃ bound : ℕ, ∀ (ceiling : Fin m → ℝ) (positive : ∀ j, 0 < ceiling j),
      ∃ (D : PacketData K) (prepared : PacketRequest m n k b),
      let W := (D.plan prepared).working
      W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧ R.backstep ≤ W.backstep ∧
      (R.lowered ceiling positive).Refines W ∧ CarriedOn D chart power ∧
      AdmittedAngularBandReadsAt K D mark R prepared := by
  obtain ⟨bound, _, _, answer⟩ := law.bandReads R.withoutJoins germ R.withoutJoins.orderBound
  refine ⟨bound, fun ceiling positive => ?_⟩
  obtain ⟨D, prepared, working, into, _, carrier, reads⟩ := answer (R.lowered ceiling positive) (R.lowered_keeps ceiling positive)
    R.withoutJoins.ordersBelow_orderBound (fun j hj => absurd hj (Finset.notMem_empty j))
    (gapTransitionsAtJoins_of_empty rfl)
  refine ⟨D, prepared, working.1, working.2.1, working.2.2.1, into, carrier, fun hard => ?_⟩
  obtain ⟨M, p, lead, M0, p0, lead0, read⟩ := reads hard
  refine ⟨M, p, lead, M0, p0, lead0, ?_⟩
  intro ι B A seed hardB taylor carried marks weight ε hε
  obtain ⟨far, common, at_far⟩ := read B seed hardB taylor carried marks weight ε hε
  refine ⟨far, common, fun i sign j z clear lead target => ?_⟩
  obtain ⟨r, good, seam⟩ := at_far i sign j z clear lead target
  exact ⟨r, BandRead.ofWords (R := R.lowered ceiling positive) (R' := R) (fun _ h => h) good,
    fun high => BandSeam.ofWords (R := R.lowered ceiling positive) (R' := R) (fun _ h => h) (seam high)⟩

end Reads

#print axioms AngularChartLaw.law
#print axioms AngularChartLaw.of_chart
#print axioms AngularRoomChartLaw.chartLaw
#print axioms AngularRoomLaw.law
#print axioms bandReads_of_admittedAnswerAll
#print axioms AngularChartLaw.bandReads
#print axioms AngularChartLaw.firstReads

end Hilbert16.CleanRoom
