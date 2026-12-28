import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.ComparisonInterpolation
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.PairedSweepService
import Hilbert16.CleanRoom.Calculus.PreparedColumnCurve
import Hilbert16.CleanRoom.Calculus.PreparedReferenceData
import Hilbert16.CleanRoom.Calculus.PreparedSheetSelectionReserve
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The prepared safe-column read in the solved list reply

The cofinal old columns and the good windows of a solved reply use
one detuning of the same old answer. The prepared read applies at
that detuning to both requests for column estimates.
Source: `03-separation.tex:149–172`; `04-calculus.tex:101–127,1077–1087`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.OwningSymbols
open Hilbert16.OrdinaryPacketPackages (ProductRoom)
open scoped ContDiff

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R₀ : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R₀.problem} {G : LiftedImplicitGraph S R₀ B}
  {V : ServedChart S.context} {Co : PacketCore Tag F (n + q) (Fin.append b u)} {cut : PacketRestriction S.context Co}
  {old : Fin v → FrameAtom Co} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : ListAnswers (V.restrict cut) old g) {a : law.Answer}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {e : Fin v} {clean : Bool} {t : Finset (OldItem m q)} {d : ℕ} {c : ℝ}
  {branch : Space (n + k) → Space q} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift}

variable {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight ρ : ℝ}

/-- The inputs retained by the native sheet preparation for its own
column reply. They depend on the target family and the working answer. -/
structure PreparedMemberColumnCase (Gx : SheetGraph Xw L weight)
    {columnBranch : Space (n + k) → Space q}
    (Y : WindowSheetService Gx.graph V (fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
      columnBranch (limitJacobian P) ρ (law.working a).controls A (d + 1)) where
  σ : Gx.SheetRoom
  U : Set (Space n)
  family : Gx.RoomFamily σ A
  fit : Gx.RoomBox σ R U
  J : ℕ
  branchJets : ℕ
  branchRadius : ℝ
  branch : Xw.square.BranchTestJetsIn Gx.room Gx.wide (J + 2) U branchJets branchRadius
  branchJet : max branchJets (J + 2) ≤ R.jetOrder
  branchTaylorOrder : max branchJets (J + 2) ≤ R.taylorOrder
  broad : ℕ
  broadRadius : ℝ
  rootBound : ℝ
  rootPower : ℝ
  sheetRadius : ℝ
  rootOrder : broad < J + 3
  rootBound0 : 0 ≤ rootBound
  sheets : RoomFamilySheets S σ.realDomain V.chart Gx.room Gx.wide Gx.centre Gx.old Gx.tag U A
    weight Gx.sidePower (J + 3) broad (d + 1) sheetRadius broadRadius rootBound rootPower 0
  reserve : ℝ
  nonnegative : 0 ≤ reserve
  donor : PreparedReferenceData A reserve nonnegative
  restriction : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative))
  literal : ∀ i, A.test i = (donor.reference.test i).weaken restriction
  angular : donor.reference.InAngularRooms
  /-- The donor trials use a power below that of the selected old answer. -/
  trialPower : ℝ := Gx.outer
  powers : ∀ i, (donor.reference.test i).geometry.sidePower ≤ trialPower
  less : trialPower < V.power
  order : ℕ
  jets : ℕ
  side : ℝ
  lead : ℝ
  near : Set (ComplexSpace (n + q))
  trialRoom : Set (ComplexSpace (n + q))
  sideWeight : side ≤ R.minimumSideWeight
  joins : ∀ j, 4 * R.maximumJoinEpsilon j ≤ (law.working a).controls.maximumJoinEpsilon j
  jet : jets ≤ R.jetOrder
  taylor : jets ≤ R.taylorOrder
  span : ℝ
  step : ℝ
  service : PreparedColumnService law R near order jets side lead span step reserve a
  span0 : 0 < span
  step0 : 0 ≤ step
  stepLead : lead ≤ step
  reserveFits : span + step + 3 ≤ reserve
  spanFits : 3 * (law.working a).controls.safeIntervalLength + 9 < span
  opened : IsOpen trialRoom
  ordinary : ∀ x ∈ trialRoom, (fun j => (x j).re) ∈ V.chart.ordinaryDomain
  serviceRoom : trialRoom ⊆ near
  oldRoom : trialRoom ⊆ (law.working a).controls.ordinary.larger
  sweepRoom : trialRoom ⊆ (law.good a).sweeps.near
  radius : ℝ
  radius0 : 0 < radius
  ballFit : ball (Blueprint.complexify (Fin.append b u)) radius ⊆ trialRoom
  orders : order + 3 ≤ J
  gate : RateThreshold m
  common : CommonFar A gate
  curveBound : ℝ
  curveBound0 : 0 ≤ curveBound
  readRoom : ∀ i (z : ℂ) sign j, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
    gate.Ready (A.test i).path z.re → Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
      (Gx.wide.value (packetRealSourcePath (A.test i) z.re))) ∈ ball (Blueprint.complexify (Fin.append b u)) (radius / 3)
  curve : ∀ i (z u : ℝ), (A.test i).geometry.commonStart < z → (A.test i).geometry.commonStart < u →
    gate.Ready (A.test i).path z → |u - z| ≤ 1 → ∀ t ∈ uIcc z u, ∀ j,
      ContDiffAt ℝ (order + 4 : ℕ) (fun s => compositeOldReference (A.test i) Gx.wide.value s j) t ∧
      ‖realJet (order + 4) (fun s => (compositeOldReference (A.test i) Gx.wide.value s j : ℂ)) t‖ ≤ curveBound
  columnData : ∃ (H : RateThreshold m), CommonFar A H ∧
    ∀ i (v a : ℝ), (A.test i).geometry.commonStart < v → (A.test i).geometry.commonStart < a →
      H.Ready (A.test i).path v → |a - v| ≤ 1 →
      Gx.wide.value (packetRealSourcePath (A.test i) a) = columnBranch (packetRealSourcePath (A.test i) a) ∧
      (A.test i).path.referenceBackground a = V.chart.realBackgroundFunction
        (realOrdinaryGraphInput (packetRealSourcePath (A.test i) a) (columnBranch (packetRealSourcePath (A.test i) a)))
  windowConstant : R.collarWindowConstant ≤ (law.working a).controls.collarWindowConstant

end Hilbert16.CleanRoom.Series
