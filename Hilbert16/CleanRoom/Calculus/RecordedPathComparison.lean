import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.SheetFamilyComparison
import Hilbert16.CleanRoom.Calculus.SheetFamilyRoomCoverage
import Hilbert16.CleanRoom.Calculus.SheetComparisonRequestRoom
import Hilbert16.CleanRoom.Calculus.ComparisonFreeLogIdentity
/-! # Comparison of the recorded path sheets
Source: `04-calculus.tex:46–77,223–241,675–687,795–1004`.
-/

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

end Hilbert16.CleanRoom.SheetGraph
