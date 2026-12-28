import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.FamilySheets
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.RecordedPathComparison
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.RoomSheetsBackstep
import Hilbert16.CleanRoom.Calculus.SheetFamily
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
/-! # Comparison after reserving a longer backstep
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,223–241,825–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SheetGraph

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P}
  {weight : ℝ} {G : SheetGraph X L weight} {Q O : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b O ι} {V : Set (Space n)}
  {N broad M r : ℕ} {ρ radius C p lead : ℝ}

/-- At the reading cut the actual source box lies in the wide branch source
used to construct the sheets. -/
theorem comparisonSheetCoverage_at_cut {B : ControlledPacketTests F b Q ι} {H : RateThreshold m} :
    G.ComparisonSheetCoverage B V (productSet G.box (farFree F G.level)) H 0 := by
  intro i sign j z point
  have cut := (B.test i).cut_lt_re_of_mem_room point.usable.1
  have inside := point.inside
  rw [G.source] at inside
  exact ⟨by simpa only [add_zero] using cut.le, ⟨inside.1, inside.2.2⟩⟩

/-- The wide sheets constructed from a prepared family with a reserved lead
serve its restriction at the shorter backstep. -/
theorem Family.comparisonServed_of_longerBackstep (fit : Q.Refines O)
    (order : Q.taylorOrder = O.taylorOrder) (longer : Q.backstep + lead ≤ O.backstep)
    (fam : G.Family (A.weaken fit order)) (box : G.InBox Q V)
    (sheets : RoomFamilySheets S (productSet G.box (farFree F G.level)) W.chart G.room G.wide
      G.centre G.old G.tag V A weight G.sidePower N broad M ρ radius C p lead)
    {farR : RateThreshold m} {D : ℝ} {small : ℝ → VanishingModulus}
    (C0 : 0 < C) (D0 : 0 < D) (commonR : CommonFar (A.weaken fit order) farR)
    (columns : G.ComparisonRealColumns (A.weaken fit order) N farR D small)
    (words : ∀ word ∈ Q.derivatives, word.length ≤ M)
    (vertical : r < N) (deep : N ≤ M) (jet : N ≤ Q.jetOrder) (taylor : N ≤ Q.taylorOrder)
    (limit : ∀ t ∈ Q.ordinary.larger, t ∈ L.complexDomain ∧
      L.complexInput t ∈ Metric.ball (Blueprint.complexify (Fin.append b u)) ρ) :
    ∃ (far : RateThreshold m) (K : ℝ), CommonFar (A.weaken fit order) far ∧ 0 < K ∧
      ComparisonFamilyServed G.graph broad N r (A.weaken fit order) far
        (fun i => G.comparisonMarking.band ((A.weaken fit order).test i))
        (fun i => G.comparisonMarking.terminal ((A.weaken fit order).test i)) radius K p small := by
  exact fam.comparisonServed_of_roomSheets box (sheets.restrictBackstep fit order longer)
    (H := ⟨[]⟩) (fun _ h => False.elim (List.not_mem_nil h)) comparisonSheetCoverage_at_cut C0 D0 commonR columns words
    vertical deep jet taylor limit

#print axioms comparisonSheetCoverage_at_cut
#print axioms Family.comparisonServed_of_longerBackstep

end Hilbert16.CleanRoom.SheetGraph
