import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolationFamily
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.InterpolantRealBounds
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.OneScaleClockTransfer
import Hilbert16.Blueprint.FlagCalculus.OneScaleControlledTests
import Hilbert16.Blueprint.FlagCalculus.OneScaleReanchoring
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryRoomStrips
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagCalculus.RealAnchorInterpolation
import Hilbert16.Blueprint.FlagCalculus.RealAnchorValues
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.CompleteInterpolationAllScales
import Hilbert16.Blueprint.Pending.InterpolantDerivBound
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftStrip
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.Pending.SingleFreeGlobalRules
import Hilbert16.Blueprint.Systems
/-! # Actual one-scale packet tests through prescribed real anchors -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- A fixed original geometry and one selected ordinary interpolant give
an actual packet test at its prescribed real anchor. Every sufficiently
late target uses the original free function and the angular rooms from its prescribed cut.
Source: 03-separation.tex:78–112; 04-calculus.tex:704–786. -/
def oneScaleAnchorPacketTest {n : ℕ} {R : PacketRequest 1 n 1 (0 : Space n)}
    (q : ℕ) (G : AngularGeometry (singleFreePath q))
    (order : R.jetOrder + R.taylorOrder ≤ G.jetOrder)
    (weight : R.minimumSideWeight ≤ G.sideWeight)
    (epsilon : ∀ j, G.epsilon j ≤ R.maximumJoinEpsilon j)
    (strip : ∀ sign j z, z ∈ (G.room sign j).domain → |z.im| < 1)
    {S : OrdinaryInterpolationScheme
      (realAnchorInterpolationRequest R.ordinary R.jetOrder R.backstep R.backstep_nonnegative)}
    {D : OrdinaryInterpolationDatum
      (realAnchorInterpolationRequest R.ordinary R.jetOrder R.backstep R.backstep_nonnegative)}
    {c₀ : ℝ} (I : LowerJetInterpolant _ D S.scale c₀ S.constant)
    (far : G.commonStart < D.anchor - R.backstep) :
    PacketTest singleFreeSignature n 0 R := by
  have hanchor : D.anchor - R.backstep < D.anchor := sub_lt_self _ R.backstep_positive
  exact
    { path := sourceFreePath (D.anchor - R.backstep) D.anchor hanchor
      ordinary := I.test
      workingAnchor := D.anchor
      working_anchor_after_tuning := le_rfl
      geometry := (G.restrictStart (D.anchor - R.backstep) far.le).sourceClockTransfer
        (D.anchor - R.backstep) D.anchor hanchor le_rfl
      geometry_order := order
      side_weight_guard := weight
      join_epsilon_guard := epsilon
      full_ordinary_range := by
        intro sign j z hz _
        have hstrip := strip sign j z (AngularGeometry.restrictStart_domain_subset _ _ far.le hz)
        refine ⟨?_, I.ordinary_range z hstrip⟩
        rw [I.domain]
        exact hstrip
      backstep_room := by rw [I.start]; exact le_rfl
      path_backstep := le_rfl
      geometry_backstep := rfl }

/-- The rooms of the one-scale anchor test lie in the original rooms. -/
theorem oneScaleAnchorPacketTest_room_subset {n : ℕ} {R : PacketRequest 1 n 1 (0 : Space n)}
    (q : ℕ) (G : AngularGeometry (singleFreePath q))
    (order : R.jetOrder + R.taylorOrder ≤ G.jetOrder)
    (weight : R.minimumSideWeight ≤ G.sideWeight)
    (epsilon : ∀ j, G.epsilon j ≤ R.maximumJoinEpsilon j)
    (strip : ∀ sign j z, z ∈ (G.room sign j).domain → |z.im| < 1)
    {S : OrdinaryInterpolationScheme
      (realAnchorInterpolationRequest R.ordinary R.jetOrder R.backstep R.backstep_nonnegative)}
    {D : OrdinaryInterpolationDatum
      (realAnchorInterpolationRequest R.ordinary R.jetOrder R.backstep R.backstep_nonnegative)}
    {c₀ : ℝ} (I : LowerJetInterpolant _ D S.scale c₀ S.constant)
    (far : G.commonStart < D.anchor - R.backstep) {sign : Bool} {j : Fin 1} {z : ℂ}
    (hz : z ∈ ((oneScaleAnchorPacketTest q G order weight epsilon strip I far).geometry.room
      sign j).domain) :
    z ∈ (G.room sign j).domain :=
  AngularGeometry.restrictStart_domain_subset _ _ far.le hz

/-- The actual complex independent input at the real anchor is the
prescribed ordinary value and the unchanged exponential free input. -/
theorem oneScaleAnchorPacketTest_anchor {n : ℕ} {R : PacketRequest 1 n 1 (0 : Space n)}
    (q : ℕ) (G : AngularGeometry (singleFreePath q))
    (order : R.jetOrder + R.taylorOrder ≤ G.jetOrder)
    (weight : R.minimumSideWeight ≤ G.sideWeight)
    (epsilon : ∀ j, G.epsilon j ≤ R.maximumJoinEpsilon j)
    (strip : ∀ sign j z, z ∈ (G.room sign j).domain → |z.im| < 1)
    {S : OrdinaryInterpolationScheme
      (realAnchorInterpolationRequest R.ordinary R.jetOrder R.backstep R.backstep_nonnegative)}
    {D : OrdinaryInterpolationDatum
      (realAnchorInterpolationRequest R.ordinary R.jetOrder R.backstep R.backstep_nonnegative)}
    {c₀ : ℝ} (I : LowerJetInterpolant _ D S.scale c₀ S.constant)
    (far : G.commonStart < D.anchor - R.backstep) :
    (oneScaleAnchorPacketTest q G order weight epsilon strip I far).input (D.anchor : ℂ) =
      fun j => ((Fin.append (D.jet 0) (fun _ : Fin 1 => Real.exp (Real.exp D.anchor))) j : ℂ) := by
  ext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [oneScaleAnchorPacketTest, PacketTest.input, Fin.append_left] using
      congrFun I.real_anchor_value i
  · simp only [oneScaleAnchorPacketTest, PacketTest.input, Fin.append_right,
      sourceFreePath, Complex.ofReal_exp]

/-- The entire initial family has the original ordinary controls and
one common geometry constant/error modulus, even when the anchor values
and broad-bump scales vary. Source: 04-calculus.tex:704–794. -/
def oneScaleAnchorPacketFamily {n : ℕ} {R : PacketRequest 1 n 1 (0 : Space n)}
    (q : ℕ) (G : AngularGeometry (singleFreePath q))
    (order : R.jetOrder + R.taylorOrder ≤ G.jetOrder)
    (weight : R.minimumSideWeight ≤ G.sideWeight)
    (epsilon : ∀ j, G.epsilon j ≤ R.maximumJoinEpsilon j)
    (strip : ∀ sign j z, z ∈ (G.room sign j).domain → |z.im| < 1)
    (background : ∀ sign j l z, z ∈ (G.room sign j).domain →
      (G.determination sign j).background z l = 0)
    {S : OrdinaryInterpolationScheme
      (realAnchorInterpolationRequest R.ordinary R.jetOrder R.backstep R.backstep_nonnegative)}
    {ι : Type} {inputs : OrdinaryInterpolationFamilyInput S ι}
    (U : ControlledOrdinaryInterpolants inputs)
    (far : ∀ i, G.commonStart < (inputs.datum i).anchor - R.backstep) :
    ControlledPacketTests singleFreeSignature 0 R ι :=
  oneScaleControlledTests
    (fun i => oneScaleAnchorPacketTest q G order weight epsilon strip (U.selected i) (far i))
    (fun i => followsFreeRules_single_exp
      (oneScaleAnchorPacketTest q G order weight epsilon strip (U.selected i) (far i)).path
      (fun _ => rfl) rfl)
    U.family (fun i => (U.actual_test i).symm)
    (max S.constant (S.constant * S.radius)) G.constant
    (lt_of_lt_of_le S.constant_positive (le_max_left _ _))
    (fun i j a ha u _ => (U.selected i).full_real_jet_bound (inputs.amplitude_small i).le j a ha u)
    (fun _ => le_rfl) G.error (fun _ _ => le_rfl)
    (fun i sign j l z hz => background sign j l z
      (oneScaleAnchorPacketTest_room_subset q G order weight epsilon strip (U.selected i) (far i) hz))
    (fun _ _ _ => rfl)
    G.polylogPower (fun _ => le_rfl)
    G.bufferPower (fun _ => le_rfl)
    (fun i => ⟨fun z _ _ hw => by
        change |z.im| < (U.selected i).test.halfWidth at hw
        change z ∈ (U.selected i).test.domain
        rw [(U.selected i).domain]
        rw [(U.selected i).width] at hw
        exact hw,
      fun sign j z hz => by
        change |z.im| < (U.selected i).test.halfWidth
        rw [(U.selected i).width]
        exact strip sign j z
          (oneScaleAnchorPacketTest_room_subset q G order weight epsilon strip (U.selected i)
            (far i) hz)⟩)
    (-(singleFreePath q).start)
    (fun i => by
      rw [neg_neg]
      exact G.path_start.trans ((far i).le.trans (sub_le_self _ R.backstep_nonnegative)))
    (OrdinaryRoomGrowth.of_deriv_bound _ oneScaleSourceThreshold G.bufferPower (fun _ => le_rfl)
      (S.constant * S.radius)
      (fun i sign j z hz _ _ => U.deriv_le i z
        ((oneScaleAnchorPacketTest q G order weight epsilon strip (U.selected i)
          (far i)).room_ordinary_range hz).1))
    (OrdinaryRoomDrift.of_strip_deriv _ (S.constant * S.radius)
      (fun i z _ _ hw => by
        change |z.im| < (U.selected i).test.halfWidth at hw
        change z ∈ (U.selected i).test.domain
        rw [(U.selected i).domain]
        rw [(U.selected i).width] at hw
        exact hw)
      (fun i sign j z hz => by
        change |z.im| < (U.selected i).test.halfWidth
        rw [(U.selected i).width]
        exact strip sign j z
          (oneScaleAnchorPacketTest_room_subset q G order weight epsilon strip (U.selected i)
            (far i) hz))
      (fun i z hz _ _ => U.deriv_le i z hz))
    (selectedInterpolants_ordinaryDerivativeTaylor U R.taylorOrder _
      (fun i sign j z hz =>
        (PacketTest.room_ordinary_range
          (oneScaleAnchorPacketTest q G order weight epsilon strip (U.selected i) (far i)) hz).1))

#print axioms oneScaleAnchorPacketTest
#print axioms oneScaleAnchorPacketTest_anchor
#print axioms oneScaleAnchorPacketTest_room_subset
#print axioms oneScaleAnchorPacketFamily

end Hilbert16.Blueprint
