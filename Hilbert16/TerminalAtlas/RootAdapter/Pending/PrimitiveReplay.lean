import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveCohortSelection
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ProjectedPrimitiveRetest
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SeamDatum
/-! # The dispersal of a projected primitive on a refined chart

A refined flag asks the primitive assumption anew. The projected primitive
has a concrete dispersal there. Its rooms keep the retained unit slice and
its plan inserts identity transitions. Its array is determined by the jet.
Source: `04-calculus.tex:95–122,1107–1144`, `11-counting.tex:881–894`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers Hilbert16.LocalElimination Hilbert16.RawPackets Hilbert16.TerminalAtlas

section Plan

variable {a m m₀ n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- The evaluated unused transitions of every plan are identities.
Source: `04-calculus.tex:1109–1113,1133–1136`. -/
def PlanSeams (node : Fin m₀ ↪o Fin m) (X : ChartDispersal A word array E) : Prop :=
  ∀ (R : PacketRequest m n k b) {T : PacketTest F n b (X.plan R).working}
    (Ev : PacketEvaluation X.core T), Unused node Ev

/-- The raw functions do not use the unused nodes on one ordinary room.
Source: `04-calculus.tex:95–109,1109–1113,1133–1136`. -/
def RawSeams (node : Fin m₀ ↪o Fin m) (X : ChartDispersal A word array E) : Prop :=
  ∃ O : Set (ComplexSpace n), IsOpen O ∧ complexify b ∈ O ∧
    PacketCalculus.RawUnused node X.core.coefficientFamily O

end Plan

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}

/-- The refined chart has a constant packet, so a projected primitive has its
passive relation before a dispersal is chosen.
Source: `04-calculus.tex:1089–1133`. -/
theorem exists_passiveRetest_on_chart
    {P : RealPacketField (FlagLift F) F n b} {B : PacketRegimeWitness P.core}
    {S : FlagSaturation (packetOrdinaryFlag P.core B)} {free : Fin k ↪o Fin S.freeCount}
    (eligible : FloorPlan.eligible S free)
    {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
    (maps : MapsTo (project S free) D.domain C.domain)
    (scales : ∀ x ∈ D.domain, ∀ j, D.scale x (S.oldNode j) = C.scale (project S free x) j)
    (sub : ℕ → ℕ) (strict : StrictMono sub)
    (references : ∀ q, project S free (D.reference q) = C.reference (sub q))
    {A : PrimitiveFlagMap model C} {A' : PrimitiveFlagMap model D}
    (arguments : A'.arguments = A.arguments ∘ project S free) :
    ∃ R : PrimitiveRetest A A', R.oldNode = S.oldNode ∧ R.oldFree = free ∧
      R.oldCoordinates = project S free ∧ R.ordinary = ordinary S ∧
      ∀ j sign ν, ((R.increment j).tree.array sign).coeff ν = 0 := by
  obtain ⟨E⟩ := nonempty_flagChartExtension D
  have rates : 0 < S.scaleCount := (Nat.zero_le _).trans_lt (S.oldNode P.core.firstBand).isLt
  obtain ⟨R,node,onFree,coordinates,_,ordinary,zero⟩ := PrimitiveProjection.exists_passiveRetest_on_core
    (initialChartCore D rates E D.freeDomain D.free_open subset_rfl) (initialChartRoomData D rates E)
    (flagRealDomain_subset E subset_rfl) (flagReference_covered E (Eventually.of_forall D.reference_free))
    eligible maps scales sub strict references arguments
  exact ⟨R,node,onFree,coordinates,ordinary,zero⟩

end Hilbert16.CleanRoom.Refinement
