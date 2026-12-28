import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularOrderBound
import Hilbert16.CleanRoom.Calculus.AngularReadLeads
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.BranchPointReads
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedBeforeFringe
import Hilbert16.CleanRoom.Calculus.PreparedBranchReads
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Finite requests for prepared branch reads
Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:46–77,95–122,663–709,795–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

/-- Choose the angles and the trial reserve from the two old services.
Their boxes then give the branch neighbourhood before any reading family
is selected. The old requests have room for the reserved backstep. -/
theorem exists_preparedBranchReadPlan {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
    (leads : ∀ c, ChartReadLeads (S.tuple.core c) W.chart power mark)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {order J : ℕ} (serve : ServesFrame W.chart mark order power) (orders : order ≤ J)
    (Q₀ : PacketRequest m (n + q) k (Fin.append b u)) (germ : OrdinaryRequirementsAtGerm Q₀) (T : ℕ)
    (deep : 7 ≤ order) {weight₀ power₀ outer : ℝ} (weight0 : 0 ≤ weight₀) (strict : outer < power₀)
    (top : power₀ ≤ 4) (lowPower : 2 ≤ power₀) :
    ∃ cap : Fin m → ℝ, (∀ j, 0 < cap j) ∧ ∀ Q : PacketRequest m (n + q) k (Fin.append b u),
      KeepsLabels Q₀ Q → Q.OrdersBelow T → ∃ reserve : ℝ, 0 ≤ reserve ∧
      ∀ Q' : PacketRequest m (n + q) k (Fin.append b u),
        Q.SameBeforeCeiling Q' → (∀ j, Q'.maximumJoinEpsilon j ≤ cap j) → GapTransitionsAtJoins Q' →
        ∃ (V : Set (Space n)) (side : ℝ) (join : Fin m → ℝ) (jets : ℕ), IsOpen V ∧ b ∈ V ∧
          (∀ j, 0 < join j ∧ (j ∈ Q'.retainedJoins → Q'.maximumJoinEpsilon j ≤ 16 * join j)) ∧
          ∀ (R : PacketRequest m n k b), R.backstep + reserve < Q'.backstep →
            side ≤ R.minimumSideWeight → (∀ j, R.maximumJoinEpsilon j ≤ join j) →
            ∀ {ι : Type} (A : ControlledPacketTests F b R ι) {nonnegative : 0 ≤ reserve}
              (P : PreparedBeforeData A reserve nonnegative),
              jets ≤ R.jetOrder → jets ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
              Nonempty (OrdinaryTaylorControl A R.taylorOrder) → SlowForward A →
              ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) → P.RetainsFringe →
                BranchPointReads X room B mark Q' J weight₀ power₀ outer V 0 A := by
  let shape := LeftSlack.blockShape_of_saturated anchors.flag_saturated
  obtain ⟨cap, cap0, readsAll⟩ := serve.bandReads
    (fun c => S.tuple.core c) (fun c => (S.tuple.background c).trans W.background.symm)
    (fun c => (S.tuple.logarithm c).trans W.logarithm.symm) leads shape Q₀ germ T
  obtain ⟨leadI, leadI0, insideAll⟩ := serve.insideSideLed deep weight0 strict top lowPower
    (serve.ceiling_positive (sideOrder m (n + q) k (Fin.append b u))) fun _ => le_rfl
  refine ⟨fun j => min (cap j) (serve.ceiling (sideOrder m (n + q) k (Fin.append b u)) j),
    fun j => lt_min (cap0 j) (serve.ceiling_positive _ j), fun Q keeps below => ?_⟩
  obtain ⟨leadR, backR, leadR0, backR0, readsQ⟩ := readsAll Q keeps below
  let span := max leadR leadI + 1
  let step := max backR leadI
  let reserve := span + step + 2
  have span0 : 0 < span := by dsimp only [span]; positivity
  have step0 : 0 ≤ step := backR0.trans (le_max_left _ _)
  have enough : span + step + 1 < reserve := by dsimp only [reserve]; linarith
  have spanR : leadR < span := (le_max_left _ _).trans_lt (lt_add_one _)
  have spanI : leadI < span := (le_max_right _ _).trans_lt (lt_add_one _)
  refine ⟨reserve, by dsimp only [reserve]; positivity, fun Q' same small gaps => ?_⟩
  obtain ⟨sideR, joinR, jetsR, boxR, joinR0, openR, inR, reads⟩ :=
    readsQ Q' same (fun j => (small j).trans (min_le_left _ _)) gaps
  obtain ⟨sideI, jetsI, β, boxI, backI, openI, inI, inside⟩ :=
    insideAll Q'.backstep Q'.maximumJoinEpsilon_positive fun j => (small j).trans (min_le_right _ _)
  let side := max weight₀ (max sideR sideI)
  let join (j : Fin m) := min (joinR j) (Q'.maximumJoinEpsilon j / 4)
  have join0 (j : Fin m) : 0 < join j ∧ (j ∈ Q'.retainedJoins → Q'.maximumJoinEpsilon j ≤ 16 * join j) := by
    refine ⟨lt_min (joinR0 j).1 (div_pos (Q'.maximumJoinEpsilon_positive j) four_pos), fun held => ?_⟩
    have least : Q'.maximumJoinEpsilon j / 16 ≤ join j :=
      le_min (by linarith [(joinR0 j).2 held]) (by linarith [Q'.maximumJoinEpsilon_positive j])
    linarith
  obtain ⟨V, jets, openV, inV, read⟩ :=
    exists_preparedBranchPointReads X anchors room B orders Q' shape span0 step0 enough reads openR inR
      inside openI inI (le_max_left _ _) (le_max_right _ _) spanR spanI
  refine ⟨V, side, join, jets, openV, inV, join0, fun R back weight angles => ?_⟩
  have base : weight₀ ≤ R.minimumSideWeight := (le_max_left _ _).trans weight
  have weightR : sideR ≤ R.minimumSideWeight := (le_max_left _ _).trans ((le_max_right _ _).trans weight)
  have weightI : sideI ≤ R.minimumSideWeight := (le_max_right _ _).trans ((le_max_right _ _).trans weight)
  intro ι
  exact read R back (back.trans backI) weightR weightI base
    (fun j => (angles j).trans (min_le_left _ _))
    (fun j => by linarith [(angles j).trans (min_le_right _ _)])

#print axioms exists_preparedBranchReadPlan

end Hilbert16.CleanRoom
