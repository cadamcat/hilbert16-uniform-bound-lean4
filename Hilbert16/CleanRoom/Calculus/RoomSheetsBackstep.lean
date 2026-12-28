import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakeningData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.SheetReads
import Hilbert16.CleanRoom.Calculus.SheetRules
import Hilbert16.CleanRoom.Calculus.SheetSeams
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TubeRootWith
import Hilbert16.ExponentialMonomial.SeriesTail
/-! # Reading recorded sheets on a shorter backstep
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,223–241,825–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {S₀ : CoreSquare P} {D : PacketCore Tag F (n + q) (Fin.append b u)} {room : CoreRoom S₀}
  {B : RealOrdinaryBranch room.problem} {Y : CentreScheme F n q}
  {old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {tag : Tag}
  {V : Set (Space n)} {src : Set (Space (n + k))}
  {Q O : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b O ι}
  {weight power ρ radius C p lead : ℝ} {N broad M : ℕ}

/-- The extra backstep of the prepared family pays the lead at every sheet
point of its restriction. The sheets and their marks are preserved. -/
theorem RoomFamilySheets.restrictBackstep
    (sheets : RoomFamilySheets S src D room B Y old tag V A weight power N broad M ρ radius C p lead)
    (fit : Q.Refines O) (taylor : Q.taylorOrder = O.taylorOrder)
    (longer : Q.backstep + lead ≤ O.backstep) :
    RoomFamilySheets S src D room B Y old tag V (A.weaken fit taylor) weight power N broad M ρ radius C p 0 := by
  have liftPoint {far : RateThreshold m} {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
      (point : RoomSheetPoint src D room B V (A.weaken fit taylor) far 0 i sign j z) :
      RoomSheetPoint src D room B V A far lead i sign j z := by
    refine ⟨⟨(A.test i).weaken_domain_subset fit point.usable.1, point.usable.2⟩,
      point.upward, point.ready, ?_, ⟨point.column.near, point.column.source, point.column.frame⟩, point.inside⟩
    have past : (A.test i).workingAnchor - Q.backstep + 0 ≤ z.re := point.farther
    linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨far, common, root⟩ := sheets.root
    exact ⟨far, common, fun i sign j z point => root i sign j z (liftPoint point)⟩
  · intro w ε positive
    obtain ⟨far, common, bounds⟩ := sheets.bounds w ε positive
    exact ⟨far, common, fun i sign j z point => bounds i sign j z (liftPoint point)⟩

#print axioms RoomFamilySheets.restrictBackstep

end Hilbert16.CleanRoom
