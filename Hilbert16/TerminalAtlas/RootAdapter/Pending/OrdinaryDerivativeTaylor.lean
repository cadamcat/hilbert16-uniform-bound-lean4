import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.VerticalFreeJets
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.RawPackets.ChartCohortResponses
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ChartFrameCohortSource
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveAngularForwardDatum
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveRateGapInput
/-! # Differentiated Taylor control of ordinary inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers Hilbert16.RawPackets
open Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k}
  {b : Space n} {core : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

private theorem linearTaylor_firstJet (g : ℝ → ℂ) (u v : ℝ) :
    realJet 1 (realTaylor 1 g u) v = Complex.I * realJet 1 g u := by
  simp [PathSupply.realJet_realTaylor]

private theorem room_height_le_commonBound_sq (A : ControlledPacketTests F b R ι)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (room : z ∈ ((A.test i).geometry.room sign j).domain) : |z.im| ≤ A.commonBound ^ 2 := by
  let T := A.test i
  have start : (T.geometry.room sign j).start < z.re := room.1
  have rate := T.geometry.rates_positive sign j z.re start
  have ref := T.geometry.reference_positive sign j j z.re start
  have realRate := (T.geometry.real_rate_bounds sign j j z.re start).1
  have one : 1 ≤ A.commonBound * T.path.rate j z.re :=
    ref.le.trans (((div_le_iff₀ T.geometry.constant_positive).mp realRate).trans
      (by rw [mul_comm A.commonBound]; exact mul_le_mul_of_nonneg_left (A.geometry_bound i) rate.le))
  have height := (le_div_iff₀ rate).mp (T.geometry.angular_width sign j z room)
  apply le_of_mul_le_mul_right _ rate
  calc
    |z.im| * T.path.rate j z.re ≤ T.geometry.constant := height
    _ ≤ A.commonBound := A.geometry_bound i
    _ ≤ A.commonBound ^ 2 * T.path.rate j z.re := by
      simpa only [pow_two, mul_assoc, mul_one] using
        mul_le_mul_of_nonneg_left one A.commonBound_positive.le

/-- The first differentiated Taylor estimate bounds the ordinary complex
Jacobian throughout the full forward rooms. -/
private theorem ordinary_deriv_bound (A : ControlledPacketTests F b R ι) :
    ∃ B : ℝ, ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      ‖deriv (A.test i).ordinary.value z‖ ≤ B := by
  obtain ⟨D, Dnonneg, bound⟩ := A.ordinary_derivative_taylor
  refine ⟨D * A.commonBound ^ 2 + D, fun i sign band z inside => ?_⟩
  let O := (A.test i).ordinary
  have own : z ∈ O.domain := ((A.test i).room_ordinary_range inside).1
  have point : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  let f := fun w => O.value w j
  let g := fun x => (O.real_reference x j : ℂ)
  have differential : HasDerivAt O.value (deriv O.value z) z :=
    (O.holomorphic z own).differentiableAt.hasDerivAt
  have component : deriv f z = deriv O.value z j :=
    ((ContinuousLinearMap.proj j : ComplexSpace n →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt z
      differential).deriv
  have analytic : AnalyticOnNhd ℂ f O.domain := fun w hw =>
    (((ContinuousLinearMap.proj j : ComplexSpace n →L[ℂ] ℂ).analyticAt _).comp (O.holomorphic w hw))
  have vert : realJet 1 (fun v => f ((z.re : ℂ) + Complex.I * v)) z.im =
      Complex.I * deriv f z := by
    have point' : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := by rw [← mul_comm Complex.I, point]
    have jet := holomorphicLine_realJet O.domain_open analytic z.im Complex.I (z.re : ℂ) 1
      (by rwa [point'])
    simpa only [← mul_comm Complex.I, pow_one, iteratedDeriv_one, point] using jet
  have controls := bound i sign band j z.re z.im (by simpa only [point] using inside)
  have real : ‖realJet 1 g z.re‖ ≤ D := controls.1 1 le_rfl (le_max_left _ _)
  have rem := controls.2 1 1 (le_max_left _ _) le_rfl le_rfl
  change ‖realJet 1 (fun v => f ((z.re : ℂ) + Complex.I * v)) z.im -
    realJet 1 (realTaylor 1 g z.re) z.im‖ ≤ D * |z.im| ^ (1 + 1 - 1) at rem
  rw [vert, linearTaylor_firstJet, ← mul_sub, norm_mul, Complex.norm_I, one_mul] at rem
  rw [← component]
  calc
    ‖deriv f z‖ ≤ ‖deriv f z - realJet 1 g z.re‖ + ‖realJet 1 g z.re‖ := norm_le_norm_sub_add _ _
    _ ≤ D * |z.im| + D := add_le_add (by simpa using rem) real
    _ ≤ D * A.commonBound ^ 2 + D := add_le_add
      (mul_le_mul_of_nonneg_left (room_height_le_commonBound_sq A i sign band z inside) Dnonneg) le_rfl

/-- The ordinary derivative bound applies without an elapsed comparison. -/
theorem rateGapOrdinaryGrowth_of_derivativeTaylor (A : ControlledPacketTests F b R ι) :
    RateGapOrdinaryGrowth A := by
  obtain ⟨D, bounds⟩ := ordinary_deriv_bound A
  exact ⟨⟨[]⟩, CommonFar.nil, OrdinaryRoomGrowth.of_deriv_bound A.test ⟨[]⟩
    A.bufferBound A.buffer_bound D (fun i sign j z hz _ _ => bounds i sign j z hz)⟩

private theorem numericalReplies_of_testRooms (D : PacketData core)
    (rates : ∀ R, PlanRateGap (D.plan R).toQuantitativePacketPlan)
    (holds : ∀ (R : PacketRequest m n k b) (ι : Type),
      (ι → PacketTest F n b (D.plan R).working) → Prop)
    (rooms : ∀ (R : PacketRequest m n k b) (ι : Type)
      (A : ControlledPacketTests F b (D.plan R).working ι),
      D.familyRooms R ι A ↔ holds R ι A.test) :
    NumericalPlannedReplies D := by
  intro R I A _ room seed
  obtain ⟨O, cuts, growth, keeps, numerical⟩ :=
    numericalPlannedReplyWithJoins_of_rateGapOrdinaryGrowth (keep := PlannedRepliesKeepJoins D)
      (holds := holds) (growthBound := D.uniform_forward_anchors.growthBound)
      (fun R' I' B covers admitted E => by
        have room' := (rooms R' I' B).mpr admitted
        exact ⟨D.planned_response R' I' B covers room' E,
          ⟨D.planned_transition R' I' B covers room' E, D.planned_background R' I' B covers room' E⟩,
          D.planned_growth R' I' B covers room' E, fun h => h R' I' B covers room' E⟩)
      R A (rates R) ((rooms R I A).mp room) seed (rateGapOrdinaryGrowth_of_derivativeTaylor A)
  exact ⟨O, cuts.1, cuts.2, growth, keeps, fun _ _ => numerical⟩

variable {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {input : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension C} {V : Set (Space k)}
  {X : ChartDispersal input word array E} {Q : ChartFramePacket input word E' V}

private theorem familyRooms_eq_of_plan {Tag : Type} {core core' : PacketCore Tag F n b}
    (D : PacketData core) (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core' R)
    (same : core = core') (planEq : HEq D.plan plan)
    (roomEq : HEq D.familyRooms (fun (R : PacketRequest m n k b) (ι : Type)
      (A : ControlledPacketTests F b (plan R).working ι) => ∀ i, ChartTestRooms E' (A.test i))) :
    ∀ (R : PacketRequest m n k b) (ι : Type)
      (A : ControlledPacketTests F b (D.plan R).working ι),
      D.familyRooms R ι A ↔ ∀ i, ChartTestRooms E' (A.test i) := by
  subst core'
  have eq : D.plan = plan := eq_of_heq planEq
  subst plan
  intro R ι A
  exact eq_iff_iff.mp (congrFun (congrFun (congrFun (eq_of_heq roomEq) R) ι) A)

/-- The selected datum admits precisely the controlled chart-room tests
of its working request. -/
theorem selectedTrace_familyRooms (trace : ChartFrameCohortPlanTrace X Q) :
    ∀ (R : PacketRequest m n k b) (ι : Type)
      (A : ControlledPacketTests F b (Q.data.plan R).working ι),
      Q.data.familyRooms R ι A ↔ ∀ i, ChartTestRooms E' (A.test i) := by
  obtain ⟨Y, core, plan, rooms, _, _, _, _, _⟩ := trace.source
  exact familyRooms_eq_of_plan Q.data Y.plan core plan rooms

/-- The selected datum has numerical replies on its original chart rooms. -/
theorem selectedTrace_numericalReplies_of_derivativeTaylor (trace : ChartFrameCohortPlanTrace X Q) :
    NumericalPlannedReplies Q.data :=
  numericalReplies_of_testRooms Q.data (selectedDatum_forwardReceipts trace).1
    (fun _ _ tests => ∀ i, ChartTestRooms E' (tests i)) (selectedTrace_familyRooms trace)

/-- Select numerical replies on the original chart rooms and retain the other packet controls. -/
theorem sameCoreForwardDatum_of_derivativeTaylor (trace : ChartFrameCohortPlanTrace X Q) :
    SameCoreForwardDatum Q := by
  let numerical := selectedTrace_numericalReplies_of_derivativeTaylor trace
  let P : ChartFramePacket input word E' V :=
    { Q with
      data := packetDataOfNumericalReplies Q.data numerical
      planned_keeps := plannedRepliesKeepJoins_of_numericalReplies Q.data numerical Q.planned_keeps }
  obtain ⟨rates, starts, rebase, growth⟩ := selectedDatum_forwardReceipts trace
  exact ⟨P, rfl, HEq.rfl, HEq.rfl, HEq.rfl, rfl, starts, rebase, growth,
    fullForwardData_of_numericalReplies Q.data rates numerical⟩

/-- The selected primitive has a forward datum on its original core. -/
theorem PrimitiveTable.realized_of_derivativeTaylor {table : PrimitiveTable model}
    (valid : table.Valid) (trace : ChartFrameCohortPlanTrace X Q)
    (arrayEq : Q.core.tree.array = table m n k F b C input word) :
    table.Realized input word Q.core := by
  obtain ⟨P, same, _, _, _, _, _, _, _, full⟩ := sameCoreForwardDatum_of_derivativeTaylor trace
  exact PrimitiveTable.Realized.of_heq valid arrayEq P (heq_of_eq same.symm) full

#print axioms rateGapOrdinaryGrowth_of_derivativeTaylor
#print axioms selectedTrace_numericalReplies_of_derivativeTaylor
#print axioms sameCoreForwardDatum_of_derivativeTaylor
#print axioms PrimitiveTable.realized_of_derivativeTaylor

end Hilbert16.CleanRoom
