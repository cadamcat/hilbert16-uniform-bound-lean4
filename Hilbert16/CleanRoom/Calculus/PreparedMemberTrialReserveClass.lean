import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.LowerOrderWindowSheetService
import Hilbert16.CleanRoom.Calculus.PairedSweepService
import Hilbert16.CleanRoom.Calculus.PreparedColumnRoom
import Hilbert16.CleanRoom.Calculus.PreparedSquareSheetTrialsReserve
import Hilbert16.CleanRoom.Calculus.PreparedSheetService
/-! # The common sheet trial room before admission reserves -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.Series
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart S.context} {X : WideSquare S V.toWideChart}
  {L : OrdinaryImplicitLimit P} {weight : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {near room : Set (ComplexSpace (n + q))} {depth : RayDepth V.chart}
  {order jets J jets₂ broad M : ℕ} {U : Set (Space n)}
  {side frameLead ρ ρ₀ radius : ℝ}

/-- At the actual earlier cut, a fitted probe supplies the square's
reserved primary sheet service. The probe and the ready-centre
receipt come from the caller, and the same marked trials are read
at the working cut.
Source: `04-calculus.tex:42–77,795–855,889–977`. -/
theorem SheetGraph.exists_reserved_sheetService_onProbe (G : SheetGraph X L weight)
    (old : G.old = V.mark) (σ : G.SheetRoom)
    (anchors : PacketRegimeWitness C₀) (branch : X.square.BranchTestJetsIn G.room G.wide (J + 2) U jets₂ ρ₀)
    (shape : LeftSlack.BlockShape F) (orders : order ≤ J) (orderLarge : m + 6 ≤ order)
    {trialPower : ℝ} (less : trialPower < V.power) (rootOrder : broad < J + 3)
    (probe : OrdinaryRoom (n + q) (Fin.append b u)) :
      ∀ {step oldReserve reserve : ℝ}, 0 ≤ step →
        ∀ (old0 : 0 ≤ oldReserve) (nonnegative : 0 ≤ reserve), step + oldReserve + 4 ≤ reserve →
      ∀ {O : PacketRequest m (n + q) k (Fin.append b u)} {side frameLead sideFloor : ℝ},
        (fitBack : O.Refines ((O.raiseSideWeight sideFloor).withBackstep (O.backstep + oldReserve) (le_add_of_nonneg_right old0))) →
        WindowServesRoomsAt V.chart V.mark order V.power near depth jets
          ((O.raiseSideWeight sideFloor).withBackstep (O.backstep + oldReserve) (le_add_of_nonneg_right old0)) side frameLead → frameLead ≤ step →
        closure probe.larger ⊆
          ((room ∩ near) ∩ (O.ordinary.larger ∩ ball (Blueprint.complexify (Fin.append b u)) ρ)) ∩
            {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} →
      ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
        (D : PreparedReferenceData A reserve nonnegative)
        (reads : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative))),
        (∀ i, A.test i = (D.reference.test i).weaken reads) →
        ∀ {near' : Set (ComplexSpace n)},
        TrialControls G.graph near' O side (max (max jets₂ (J + 2)) jets) R → G.RoomFamily σ A →
        (∃ H : RateThreshold m, CommonFar A H ∧
          ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
            H.Ready (A.test i).path z.re →
            BranchColumn V.chart G.room G.wide U (A.test i) z.re ∧
            packetRealSourcePath (A.test i) z.re ∈ σ.realDomain ∧
            Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
              (G.wide.value (packetRealSourcePath (A.test i) z.re))) ∈ probe.smaller) →
        D.reference.InAngularRooms →
        (∀ i, (D.reference.test i).geometry.sidePower ≤ trialPower) →
        ∀ {C p broadRadius : ℝ}, 0 ≤ C →
        RoomFamilySheets S σ.realDomain V.chart G.room G.wide G.centre G.old G.tag U A
          weight G.sidePower (J + 3) broad M ρ broadRadius C p 0 →
        ∃ (Y : WindowSheetService G.graph V (fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
          G.wide.value (limitJacobian P) ρ O A M)
          (Z : WindowFrameTrials V.chart room order (D.reference.reindex Y.member))
          (long : WindowFrameServing V.chart V.mark V.power
            ((O.raiseSideWeight sideFloor).withBackstep (O.backstep + oldReserve) (le_add_of_nonneg_right old0)) Z),
          FloorAfterStarts long.actual ∧ Y.serving.actual = long.actual.weaken fitBack rfl ∧
          (∀ a, Z.sign a = Y.trials.sign a ∧ Z.band a = Y.trials.band a ∧ Z.point a = Y.trials.point a ∧ Z.input a = Y.trials.input a) ∧
          Z.box ⊆ closure probe.larger ∧
          (∀ a, (long.actual.test a).geometry.commonStart = (Y.serving.actual.test a).geometry.commonStart - oldReserve) ∧
          (∀ a, ExplicitRulesTo (long.actual.test a).path
            ((long.actual.test a).workingAnchor - (O.backstep + oldReserve))) := by
  intro step oldReserve reserve step0 old0 nonnegative enough
  intro O side frameLead sideFloor fitBack service stepLead fit R ι A D reads literal nearRead controls fam read
    angular powers C p broadRadius C0 sheets
  obtain ⟨Hroom, commonRoom, roomAt⟩ := read
  have path (i : ι) : (A.test i).path = (D.reference.test i).path := by
    rw [literal i]
    rfl
  have edges (i : ι) (sign : Bool) (p : Fin m) (t : ℝ) :
      ((A.test i).geometry.room sign p).good t - ((A.test i).geometry.room sign p).collarWidth t =
      ((D.reference.test i).geometry.room sign p).good t - ((D.reference.test i).geometry.room sign p).collarWidth t := by
    rw [literal i]
    rfl
  obtain ⟨demand, fixed, select⟩ := exists_reserved_square_sheetTrials_onRoom
    (room := room) (near := near) (depth := depth) (jets := jets) (ρ := ρ) (nonnegative := nonnegative)
    anchors G.room G.wide branch shape orders step0 old0 enough less probe
  subst demand
  obtain ⟨H, ν, member, Y, served, Z, long, common, hasFloor, cut, same, longBox, starts, box, trialAt, column, covers⟩ :=
    select fitBack service stepLead fit A D ((le_max_left _ _).trans controls.jets_le) ((le_max_left _ _).trans controls.taylor_le)
      ((le_max_right _ _).trans controls.jets_le) ((le_max_right _ _).trans controls.taylor_le)
      controls.side_le controls.ceilings controls.backstep_lt.le angular powers path edges fam.tuned fam.taylor Hroom commonRoom C C0
  let E := G.sheetServiceAtCutOn old σ sheets rootOrder C0
    member orderLarge Y served box column commonRoom roomAt ⟨H, common, covers⟩
  refine ⟨E, Z, long, hasFloor, cut, same, longBox, starts, fun a => ?_⟩
  have explicit := D.explicitAtCut (member a)
  exact long.explicitRules a explicit (fun l =>
    FreePath.monotoneOn_freeReferenceLog _ explicit.tuned.follows l)

end Hilbert16.CleanRoom

namespace Hilbert16.CleanRoom.Series

section Paired

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Set Metric

variable {Tag T₀ : Type} {m n n₀ k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {C₀ : PacketCore T₀ F n₀ b₀} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}

end Paired

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag T₀ : Type} {m n n₀ k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {C₀ : PacketCore T₀ F n₀ b₀} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : ListAnswers (V.restrict frameCut) old g) (a : law.Answer)

end Hilbert16.CleanRoom.Series
