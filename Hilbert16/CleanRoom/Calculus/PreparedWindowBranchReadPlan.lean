import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.BranchPointReads
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedBeforeFringe
import Hilbert16.CleanRoom.Calculus.PreparedReferenceData
import Hilbert16.CleanRoom.Calculus.PreparedSheetReference
import Hilbert16.CleanRoom.Calculus.PreparedWindowBranchClass
import Hilbert16.CleanRoom.Calculus.PreparedWindowBranchReads
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowBandReads
import Hilbert16.CleanRoom.Calculus.WindowSideReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Prepared branch reads from selected window services
Source: 03-separation.tex:91–147; 04-calculus.tex:34–77,95–122,663–709,795–855.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

/-- Choose the point-reading neighborhood before specifying the
orders and leads of the equation and side requests. -/
theorem exists_preparedWindowBranchReadForClass_withReference {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {order J : ℕ} (orders : order ≤ J)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power weight₀ power₀ outer : ℝ}
    {boxR boxI : Set (ComplexSpace (n + q))}
    (openR : IsOpen boxR) (baseR : complexify (Fin.append b u) ∈ boxR)
    (openI : IsOpen boxI) (baseI : complexify (Fin.append b u) ∈ boxI) :
    ∃ V : Set (Space n), IsOpen V ∧ b ∈ V ∧
      ∀ (jetsR jetsI : ℕ) {reserve span step : ℝ}, 0 < span → 0 ≤ step → span + step + 1 < reserve →
      ∃ jets : ℕ,
      ∀ (Q : PacketRequest m (n + q) k (Fin.append b u))
        {sideR back leadR : ℝ} {joinR : Fin m → ℝ},
        JointWindowBandReadsIn W.chart mark order power (fun c => S.tuple.core c) Q sideR back joinR jetsR boxR leadR →
        (∀ j, 0 < joinR j ∧ (j ∈ Q.retainedJoins → Q.maximumJoinEpsilon j ≤ 16 * joinR j)) →
        ∀ {sideI leadI β : ℝ},
        WindowInsideSideIn W.chart mark order power weight₀ power₀ outer Q.maximumJoinEpsilon sideI leadI jetsI β boxI →
        Q.backstep ≤ β → back ≤ step → leadI ≤ step → leadR < span → leadI < span →
        ∃ (side : ℝ) (join : Fin m → ℝ),
          (∀ j, 0 < join j ∧ (j ∈ Q.retainedJoins → Q.maximumJoinEpsilon j ≤ 16 * join j)) ∧
          ∀ (R : PacketRequest m n k b), R.backstep + reserve < Q.backstep →
            side ≤ R.minimumSideWeight → (∀ j, R.maximumJoinEpsilon j ≤ join j) →
            ∀ {ι : Type} (A : ControlledPacketTests F b R ι) {nonnegative : 0 ≤ reserve}
              (prepared : PreparedSheetReference A reserve nonnegative),
              jets ≤ R.jetOrder → jets ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
              Nonempty (OrdinaryTaylorControl A R.taylorOrder) →
              ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
                BranchPointReads X room B mark Q J weight₀ power₀ outer V 0 A := by
  let shape := LeftSlack.blockShape_of_saturated anchors.flag_saturated
  obtain ⟨V, opened, base, atClass⟩ :=
    exists_preparedWindowBranchPointReadsForClass_withReference (mark := mark) (power := power) (weight₀ := weight₀)
      (power₀ := power₀) (outer := outer) X anchors room B orders
      shape openR baseR openI baseI
  refine ⟨V, opened, base, ?_⟩
  intro jetsR jetsI reserve span step span0 step0 enough
  obtain ⟨jets, read⟩ := atClass jetsR jetsI span0 step0 enough
  refine ⟨jets, fun Q {sideR back leadR joinR} reads joinR0 {sideI leadI β}
    inside backI backStep sideStep spanR spanI => ?_⟩
  let side := max weight₀ (max sideR sideI)
  let join (j : Fin m) := min (joinR j) (Q.maximumJoinEpsilon j / 4)
  have join0 (j : Fin m) : 0 < join j ∧ (j ∈ Q.retainedJoins → Q.maximumJoinEpsilon j ≤ 16 * join j) := by
    refine ⟨lt_min (joinR0 j).1 (div_pos (Q.maximumJoinEpsilon_positive j) four_pos), fun held => ?_⟩
    have least : Q.maximumJoinEpsilon j / 16 ≤ join j :=
      le_min (by linarith [(joinR0 j).2 held]) (by linarith [Q.maximumJoinEpsilon_positive j])
    linarith
  refine ⟨side, join, join0, fun R short weight angles ι A nonnegative prepared jet taylor tuned control inner less powers => ?_⟩
  have weightBase : weight₀ ≤ R.minimumSideWeight := (le_max_left _ _).trans weight
  have weightR : sideR ≤ R.minimumSideWeight := (le_max_left _ _).trans ((le_max_right _ _).trans weight)
  have weightI : sideI ≤ R.minimumSideWeight := (le_max_right _ _).trans ((le_max_right _ _).trans weight)
  have readAt := read Q reads inside backStep sideStep spanR spanI R short (short.trans_le backI) weightR weightI weightBase
    (fun j => (angles j).trans (min_le_left _ _))
    (fun j => by linarith [(angles j).trans (min_le_right _ _)]) A prepared.toPreparedReferenceData jet taylor tuned control
    prepared.angular prepared.sidePower inner less powers (fun i sign j _ => prepared.fringe i sign j)
  simpa only [BranchPointReads, add_zero] using readAt

/-- The full prepared family supplies the same explicit reference. -/
theorem exists_preparedWindowBranchReadForClass {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {order J : ℕ} (orders : order ≤ J)
    {reserve span step : ℝ} (span0 : 0 < span) (step0 : 0 ≤ step) (enough : span + step + 1 < reserve)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power weight₀ power₀ outer : ℝ}
    {jetsR jetsI : ℕ} {boxR boxI : Set (ComplexSpace (n + q))}
    (openR : IsOpen boxR) (baseR : complexify (Fin.append b u) ∈ boxR)
    (openI : IsOpen boxI) (baseI : complexify (Fin.append b u) ∈ boxI) :
    ∃ (V : Set (Space n)) (jets : ℕ), IsOpen V ∧ b ∈ V ∧
      ∀ (Q : PacketRequest m (n + q) k (Fin.append b u))
        {sideR back leadR : ℝ} {joinR : Fin m → ℝ},
        JointWindowBandReadsIn W.chart mark order power (fun c => S.tuple.core c) Q sideR back joinR jetsR boxR leadR →
        (∀ j, 0 < joinR j ∧ (j ∈ Q.retainedJoins → Q.maximumJoinEpsilon j ≤ 16 * joinR j)) →
        ∀ {sideI leadI β : ℝ},
        WindowInsideSideIn W.chart mark order power weight₀ power₀ outer Q.maximumJoinEpsilon sideI leadI jetsI β boxI →
        Q.backstep ≤ β → back ≤ step → leadI ≤ step → leadR < span → leadI < span →
        ∃ (side : ℝ) (join : Fin m → ℝ),
          (∀ j, 0 < join j ∧ (j ∈ Q.retainedJoins → Q.maximumJoinEpsilon j ≤ 16 * join j)) ∧
          ∀ (R : PacketRequest m n k b), R.backstep + reserve < Q.backstep →
            side ≤ R.minimumSideWeight → (∀ j, R.maximumJoinEpsilon j ≤ join j) →
            ∀ {ι : Type} (A : ControlledPacketTests F b R ι) {nonnegative : 0 ≤ reserve}
              (prepared : PreparedBeforeData A reserve nonnegative),
              jets ≤ R.jetOrder → jets ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
              Nonempty (OrdinaryTaylorControl A R.taylorOrder) →
              ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) → prepared.RetainsFringe →
                BranchPointReads X room B mark Q J weight₀ power₀ outer V 0 A := by
  obtain ⟨V, opened, base, atClass⟩ :=
    exists_preparedWindowBranchReadForClass_withReference (mark := mark) (power := power) (weight₀ := weight₀)
      (power₀ := power₀) (outer := outer) X anchors room B orders
      openR baseR openI baseI
  obtain ⟨jets, read⟩ := atClass jetsR jetsI span0 step0 enough
  refine ⟨V, jets, opened, base, fun Q {sideR back leadR joinR} reads joinR0 {sideI leadI β}
    inside backI backStep sideStep spanR spanI => ?_⟩
  obtain ⟨side, join, joins, reads⟩ := read Q reads joinR0 inside backI backStep sideStep spanR spanI
  refine ⟨side, join, joins, fun R short weight angles ι A nonnegative prepared jet taylor tuned control inner less powers fringe => ?_⟩
  exact reads R short weight angles A (prepared.toSheetReference fringe) jet taylor tuned control inner less powers

/-- Put the selected equation and inside-side services on the same
prepared interpolation room. The earlier reference pays both leads. -/
theorem exists_preparedWindowBranchReadAt {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {order J : ℕ} (orders : order ≤ J) (Q : PacketRequest m (n + q) k (Fin.append b u))
    {reserve span step : ℝ} (span0 : 0 < span) (step0 : 0 ≤ step) (enough : span + step + 1 < reserve)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power weight₀ power₀ outer : ℝ}
    {sideR back leadR : ℝ} {joinR : Fin m → ℝ} {jetsR : ℕ} {boxR : Set (ComplexSpace (n + q))}
    (reads : JointWindowBandReadsIn W.chart mark order power (fun c => S.tuple.core c) Q sideR back joinR jetsR boxR leadR)
    (openR : IsOpen boxR) (baseR : complexify (Fin.append b u) ∈ boxR)
    (joinR0 : ∀ j, 0 < joinR j ∧ (j ∈ Q.retainedJoins → Q.maximumJoinEpsilon j ≤ 16 * joinR j))
    {sideI leadI β : ℝ} {jetsI : ℕ} {boxI : Set (ComplexSpace (n + q))}
    (inside : WindowInsideSideIn W.chart mark order power weight₀ power₀ outer Q.maximumJoinEpsilon sideI leadI jetsI β boxI)
    (openI : IsOpen boxI) (baseI : complexify (Fin.append b u) ∈ boxI)
    (backI : Q.backstep ≤ β) (backStep : back ≤ step) (sideStep : leadI ≤ step)
    (spanR : leadR < span) (spanI : leadI < span) :
    ∃ (V : Set (Space n)) (side : ℝ) (join : Fin m → ℝ) (jets : ℕ), IsOpen V ∧ b ∈ V ∧
      (∀ j, 0 < join j ∧ (j ∈ Q.retainedJoins → Q.maximumJoinEpsilon j ≤ 16 * join j)) ∧
      ∀ (R : PacketRequest m n k b), R.backstep + reserve < Q.backstep →
        side ≤ R.minimumSideWeight → (∀ j, R.maximumJoinEpsilon j ≤ join j) →
        ∀ {ι : Type} (A : ControlledPacketTests F b R ι) {nonnegative : 0 ≤ reserve}
          (prepared : PreparedBeforeData A reserve nonnegative),
          jets ≤ R.jetOrder → jets ≤ R.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
          Nonempty (OrdinaryTaylorControl A R.taylorOrder) →
          ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) → prepared.RetainsFringe →
            BranchPointReads X room B mark Q J weight₀ power₀ outer V 0 A := by
  obtain ⟨V, jets, opened, base, read⟩ :=
    exists_preparedWindowBranchReadForClass (mark := mark) (power := power) (weight₀ := weight₀)
      (power₀ := power₀) (outer := outer) (jetsR := jetsR) (jetsI := jetsI)
      X anchors room B orders span0 step0 enough openR baseR openI baseI
  obtain ⟨side, join, join0, serve⟩ := read Q reads joinR0 inside backI backStep sideStep spanR spanI
  exact ⟨V, side, join, jets, opened, base, join0, serve⟩

#print axioms exists_preparedWindowBranchReadForClass_withReference
#print axioms exists_preparedWindowBranchReadForClass
#print axioms exists_preparedWindowBranchReadAt

end Hilbert16.CleanRoom
