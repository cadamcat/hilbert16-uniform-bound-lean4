import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.MatchedFlagScales
import Hilbert16.CleanRoom.Calculus.SheetService
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.Calculus.WindowSheetTrialReads
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The common scale of a marked column sheet

An ordinary trial at a recorded sheet reads the logarithms of
the new path. Any old trial at the same marked input therefore
reads the same scale, including an old trial in a rejoined room.
Source: `02-flags.tex:352–364`;
`04-calculus.tex:95–127,905–977,1077–1086`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b Q ι} {N : ℕ}
  {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}

/-- One recorded sheet with an ordinary trial at its graph input
and the exact owning scale of the new path. -/
structure MarkedColumnSheet (Y : WindowSheetService G V mark branch J ρ O A N)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) where
  sheet : VectorRepresentativeAt (G.atDepth sign j.castSucc) (mark (A.test i).path.freeLog sign j) ((A.test i).input z)
  trial : Y.Index
  member : Y.member trial = i
  side : Y.trials.sign trial = sign
  band : Y.trials.band trial = j
  point : Y.trials.point trial = z
  input : (Y.serving.actual.test trial).input z =
    (G.atDepth sign j.castSucc).graphInput sheet.representative ((A.test i).input z)
  scale : ((Y.serving.actual.test trial).geometry.determination sign j).scale j z =
    ((A.test i).geometry.determination sign j).scale j z

theorem WindowSheetService.exists_marked_column_sheet (Y : WindowSheetService G V mark branch J ρ O A N)
    (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j)
    {K : PacketCore G.Lift F n b} (seed : PacketFlagEvaluation K (A.test i))
    (logs : ∀ sign j l, K.logarithm sign j l = (G.atDepth sign j.castSucc).pullback G.erase (S.context.logarithm sign j l))
    (germs : ∀ l, SameGermAt (K.logarithm sign j l) (seed.lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input z))
    (below : z ∈ usablePacketBand (A.test i) sign j) (high : 0 < signedHeight sign z)
    (ready : Y.far.Ready (A.test i).path z.re) :
    Nonempty (MarkedColumnSheet Y i sign j z) := by
  obtain ⟨sht, _, _, a, rfl, rfl, rfl, rfl, input⟩ := Y.sheet i sign j z below high ready
  have matched := (Y.serving.input_point a).trans input
  have logs' := Y.same_logarithms_at_trial erased seed logs germs sht matched (Y.trials.band a)
  exact ⟨⟨sht, a, rfl, rfl, rfl, rfl, matched, congrArg Complex.exp logs'⟩⟩

namespace MarkedColumnSheet

variable {Y : WindowSheetService G V mark branch J ρ O A N}

/-- The chosen graph input is independent of the representative of
the same sheet at this point. -/
theorem graphInput_eq (s : MarkedColumnSheet Y i sign j z)
    (s' : VectorRepresentativeAt (G.atDepth sign j.castSucc) (mark (A.test i).path.freeLog sign j) ((A.test i).input z)) :
    (G.atDepth sign j.castSucc).graphInput s.sheet.representative ((A.test i).input z) =
      (G.atDepth sign j.castSucc).graphInput s'.representative ((A.test i).input z) := by
  have eq := (G.atDepth sign j.castSucc).overlap s.sheet.representative s'.representative
    (s.sheet.same_lift.trans s'.same_lift.symm) ⟨s.sheet.contains, s'.contains⟩
  exact congrArg (ordinaryGraphInput ((A.test i).input z)) eq

/-- A second old evaluation at the same input and mark uses the
same owning scale as the recorded sheet. -/
theorem scale_eq (s : MarkedColumnSheet Y i sign j z) {W : PacketRequest m (n + q) k (Fin.append b u)}
    {T : PacketTest F (n + q) (Fin.append b u) W} (seed : PacketFlagEvaluation V.chart T)
    (room : z ∈ (T.geometry.room sign j).domain)
    (input : T.input z = (G.atDepth sign j.castSucc).graphInput s.sheet.representative ((A.test i).input z))
    (lift : seed.lift sign j = V.mark (A.test i).path.freeLog sign j) :
    (T.geometry.determination sign j).scale j z = ((A.test i).geometry.determination sign j).scale j z := by
  have room' : z ∈ ((Y.serving.actual.test s.trial).geometry.room sign j).domain := by
    let a := s.trial
    have same := congrArg₂ (fun sign j => ((Y.serving.actual.test a).geometry.room sign j).domain) s.side s.band
    have here : Y.trials.point a ∈ ((Y.serving.actual.test a).geometry.room sign j).domain :=
      same ▸ (Y.serving.usable a).1
    exact Eq.mp (congrArg (fun w : ℂ => w ∈ ((Y.serving.actual.test a).geometry.room sign j).domain) s.point) here
  have lift' : seed.lift sign j = (Y.serving.seed s.trial).lift sign j := by
    rw [Y.serving.lifts]
    change seed.lift sign j = V.mark (A.test (Y.member s.trial)).path.freeLog sign j
    rwa [s.member]
  exact (scale_eq_of_matched_flags seed (Y.serving.seed s.trial) room room' (input.trans s.input.symm) lift' j).trans s.scale

end MarkedColumnSheet

#print axioms WindowSheetService.exists_marked_column_sheet
#print axioms MarkedColumnSheet.graphInput_eq
#print axioms MarkedColumnSheet.scale_eq

end Hilbert16.CleanRoom.Series
