import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonFreeLogIdentity
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FamilySheets
import Hilbert16.CleanRoom.Calculus.PathMarkedComparison
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.SheetComparisonRequestRoom
import Hilbert16.CleanRoom.Calculus.SheetFamily
import Hilbert16.CleanRoom.Calculus.SheetFamilyComparison
import Hilbert16.CleanRoom.Calculus.SheetFamilyRoomCoverage
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Comparison of the recorded path sheets
Source: `04-calculus.tex:46–77,223–241,675–687,795–1004`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SheetGraph

open Filter Set Hilbert16.Blueprint

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  (G : SheetGraph X L weight)

/-- The band marks keep the old determination and the free path. The analytic
terminal sheet has a fixed mark. -/
def comparisonMarking : ComparisonMarking F b G.graph.Lift where
  band test := pathMark G.old S.context.firstBand test.path.freeLog
  terminal _ _ := (G.tag, none)

variable {G} {Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b Q ι}
  {V : Set (Space n)} {N broad M r : ℕ} {ρ radius C p lead : ℝ}

/-- The real column estimates on a right neighborhood of each ready column.
Only fixed windows about the free anchors use a vanishing modulus.
Source: `04-calculus.tex:46–57,675–687`. -/
def ComparisonRealColumns (G : SheetGraph X L weight) (A : ControlledPacketTests F b Q ι)
    (N : ℕ) (far : RateThreshold m) (D : ℝ) (small : ℝ → VanishingModulus) : Prop :=
  ∀ i t, (A.test i).workingAnchor - Q.backstep ≤ t → far.Ready (A.test i).path t →
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo t (t + δ), ∀ a, 0 < a → a ≤ N → ∀ l,
      ‖realJet a (fun x => (G.wide.value (packetRealSourcePath (A.test i) x) l : ℂ)) s‖ ≤ D ∧
      ∀ window : ℝ, |t - (A.test i).path.anchor| ≤ window →
        ‖realJet a (fun x => (G.wide.value (packetRealSourcePath (A.test i) x) l : ℂ)) s‖ ≤
          (small window).value t

/-- Each used band point clears the lead of the supplied room and its real
source lies in the wide branch domain used to construct the sheets.
Source: `04-calculus.tex:46–77,825–855`. -/
def ComparisonSheetCoverage (G : SheetGraph X L weight) (A : ControlledPacketTests F b Q ι)
    (V : Set (Space n)) (src : Set (Space (n + k))) (H : RateThreshold m) (lead : ℝ) : Prop :=
  ∀ i sign j z, SheetPoint G.actual W.chart G.room G.wide V A H i sign j z →
    (A.test i).workingAnchor - Q.backstep + lead ≤ z.re ∧
      packetRealSourcePath (A.test i) z.re ∈ src

/-- Assemble the comparison estimates at the path marks from the covered wide
sheets and the real columns. -/
theorem Family.comparisonServed_of_roomSheets_at_rate (fam : G.Family A) (fit : G.InBox Q V)
    {src : Set (Space (n + k))}
    (sheets : RoomFamilySheets S src W.chart G.room G.wide G.centre G.old G.tag V A
      weight G.sidePower N broad M ρ radius C p lead)
    {H farR : RateThreshold m} (commonH : CommonFar A H)
    (coverage : G.ComparisonSheetCoverage A V src H lead)
    {D : ℝ} {small : ℝ → VanishingModulus}
    (C0 : 0 < C) (D0 : 0 < D) (commonR : CommonFar A farR)
    (columns : G.ComparisonRealColumns A N farR D small)
    (words : ∀ word ∈ Q.derivatives, word.length ≤ M)
    (order : r < N) (deep : N ≤ M) (jet : N ≤ Q.jetOrder) (taylor : N ≤ Q.taylorOrder)
    (limit : ∀ t ∈ Q.ordinary.larger, t ∈ L.complexDomain ∧
      L.complexInput t ∈ Metric.ball (Blueprint.complexify (Fin.append b u)) ρ) :
    ∃ (far : RateThreshold m) (K : ℝ), CommonFar A far ∧ 0 < K ∧
      ∀ c : ℝ, c ≤ p → ComparisonFamilyServed G.graph broad N r A far
        (fun i => G.comparisonMarking.band (A.test i))
        (fun i => G.comparisonMarking.terminal (A.test i)) radius K c small := by
  exact fam.comparisonServed_at_rate fit (sheets.toComparisonFamily commonH coverage)
    C0 D0 commonR columns words order deep jet taylor limit

/-- Assemble the comparison estimates at the path marks from the covered wide
sheets and the real columns. -/
theorem Family.comparisonServed_of_roomSheets (fam : G.Family A) (fit : G.InBox Q V)
    {src : Set (Space (n + k))}
    (sheets : RoomFamilySheets S src W.chart G.room G.wide G.centre G.old G.tag V A
      weight G.sidePower N broad M ρ radius C p lead)
    {H farR : RateThreshold m} (commonH : CommonFar A H)
    (coverage : G.ComparisonSheetCoverage A V src H lead)
    {D : ℝ} {small : ℝ → VanishingModulus}
    (C0 : 0 < C) (D0 : 0 < D) (commonR : CommonFar A farR)
    (columns : G.ComparisonRealColumns A N farR D small)
    (words : ∀ word ∈ Q.derivatives, word.length ≤ M)
    (order : r < N) (deep : N ≤ M) (jet : N ≤ Q.jetOrder) (taylor : N ≤ Q.taylorOrder)
    (limit : ∀ t ∈ Q.ordinary.larger, t ∈ L.complexDomain ∧
      L.complexInput t ∈ Metric.ball (Blueprint.complexify (Fin.append b u)) ρ) :
    ∃ (far : RateThreshold m) (K : ℝ), CommonFar A far ∧ 0 < K ∧
      ComparisonFamilyServed G.graph broad N r A far
        (fun i => G.comparisonMarking.band (A.test i))
        (fun i => G.comparisonMarking.terminal (A.test i)) radius K p small := by
  exact fam.comparisonServed fit (sheets.toComparisonFamily commonH coverage)
    C0 D0 commonR columns words order deep jet taylor limit

/-- Serving each prepared request on the recorded atlas gives the comparison
graph, with the overlap furnished by the common free path.
Source: `04-calculus.tex:223–241,927–939,998–1004`. -/
theorem comparisonGraphMarked_of_serving (G : SheetGraph X L weight) {previous broad identify : ℕ}
    (context : S.contextData.coherenceOrder ≤ previous)
    (data : ∀ i, (P.data i).coherenceOrder ≤ previous)
    (margin : previous + 2 < broad) (deep : broad ≤ identify)
    (serving : ∀ accuracy r T : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ demand : PacketRequest m n k b, OrdinaryRequirementsAtGerm demand →
        (∀ word ∈ demand.derivatives, word.length ≤ T) →
        (∀ j, demand.maximumJoinEpsilon j ≤ ceiling j) →
        ∃ (request : PacketRequest m n k b) (N : ℕ),
          ComparisonRequestPrepared G.graph identify demand request accuracy N r ∧
          ∀ (κ : Type) (reference : ControlledPacketTests F b request κ), AdmittedFamily G.branch reference →
            ∃ (far : RateThreshold m) (radius C c : ℝ) (small : ℝ → VanishingModulus)
              (eval : GraphEvaluationFamily G.actual.problem.sourceDomain S.context.freeDomain reference far),
              CommonFar reference far ∧ 0 < radius ∧ 0 < C ∧ 0 < c ∧
                ComparisonFamilyServed G.graph broad N r eval.actual far
                  (fun i => G.comparisonMarking.band (reference.test i))
                  (fun i => G.comparisonMarking.terminal (reference.test i)) radius C c small) :
    ComparisonGraphMarked G.graph previous broad identify G.comparisonMarking := by
  refine ⟨context, data, margin, deep, serving, ?_⟩
  intro Q Q' N r N' r' _ _ _ _ κ A κ' A' _ _ far far' _ _ _ _ _ _ _ _ eval eval' _ _
  exact pathMarking_overlap G.graph rfl identify S.context.firstBand G.old (fun _ _ => G.tag)
    eval.freeLog_eq eval'.freeLog_eq

#print axioms Family.comparisonServed_of_roomSheets_at_rate
#print axioms Family.comparisonServed_of_roomSheets
#print axioms comparisonGraphMarked_of_serving

end Hilbert16.CleanRoom.SheetGraph
