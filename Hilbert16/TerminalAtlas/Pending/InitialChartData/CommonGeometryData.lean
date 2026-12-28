import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagContours.Buffered
import Hilbert16.FlagContours.Regime
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily
/-! # Common geometric data for uniform same-path continuation -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.FlagContours
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b}

/-- Chosen later-order controls on the actual path and ordinary function.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
structure CommonPathControl (E : FlagChartExtension C) {R : PacketRequest m n k b}
    (t : PacketTest F n b R) (N J : ℕ) (start width constant : ℝ)
    (power : ℕ) (error : VanishingModulus) (exceptional : ℕ → VanishingModulus)
    (jetModulus : VanishingModulus) where
  context : ChartPathContext E t.path t.ordinary.value
  determination : ∀ sign j, t.geometry.determination sign j =
    chartDetermination E t.path t.ordinary.value context.region context.region_open context.analytic
  estimates : PathEstimates t.path
    (fun _ _ => chartDetermination E t.path t.ordinary.value
      context.region context.region_open context.analytic) N width start
  constant_bound : estimates.constant ≤ constant
  power_bound : estimates.polylogPower ≤ power
  error_bound : ∀ u, estimates.error.value u ≤ error.value u
  exceptional_bound : ∀ p u, (estimates.exceptional_error p).value u ≤ (exceptional p).value u
  background : Fin m → Fin m → ControlledBackground J
  background_domain : ∀ j l, angularRange t.path j width start ⊆ (background j l).domain
  background_value : ∀ j l, Set.EqOn (background j l).value
    (fun z => E.background (t.ordinary.value z) l) (angularRange t.path j width start)
  background_reference : ∀ j l u, (background j l).reference u = (t.path.referenceBackground u l : ℂ)
  background_bound : ∀ j l, (background j l).constant ≤ constant
  ordinary : OrdinaryTest n b N
  ordinary_value : ordinary.value = t.ordinary.value
  ordinary_start_lower : start ≤ ordinary.start
  ordinary_start_upper : ordinary.start ≤ start + 1
  ordinary_domain : ordinary.domain ⊆ context.region
  ordinary_jets : ∀ j r, 0 < r → r ≤ N → ∀ u : ℝ, (u : ℂ) ∈ ordinary.domain →
    ‖realJet r (fun v => (ordinary.real_reference v j : ℂ)) u‖ ≤ jetModulus.value u
  derivative : ∀ j z, z ∈ angularRange t.path j width start → ‖deriv t.ordinary.value z‖ ≤ constant

/-- Common later-order data and the geometries at all sufficiently large shifts.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77. -/
structure CommonContinuationGeometry (E : FlagChartExtension C)
    {Tag : Type} {core : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R}
    {Av : PacketAvailability core plan} {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily Av 2 R) (W : PacketRequest m n k b) where
  order : ℕ
  offset : ℝ
  width : ℝ
  constant : ℝ
  power : ℕ
  error : VanishingModulus
  exceptional : ℕ → VanishingModulus
  jetModulus : VanishingModulus
  order_large : W.jetOrder + W.taylorOrder + 2 ≤ order
  offset_nonnegative : 0 ≤ offset
  width_large : 4 ≤ width
  constant_positive : 0 < constant
  controls : ∀ q, CommonPathControl E (S.family.test q)
    (W.jetOrder + W.taylorOrder) order
    ((S.family.test q).workingAnchor + offset) width constant power error exceptional jetModulus
  epsilon : Fin m → ℝ
  epsilon_positive : ∀ j, 0 < epsilon j
  epsilon_half : ∀ j, epsilon j ≤ 1 / 2
  epsilon_old : ∀ q j, epsilon j ≤ (S.family.test q).geometry.epsilon j
  epsilon_retained : ∀ q j, j ∈ R.retainedJoins → epsilon j = (S.family.test q).geometry.epsilon j
  epsilon_request : ∀ j, epsilon j ≤ W.maximumJoinEpsilon j
  sideWeight : ℝ
  sideWeight_request : W.minimumSideWeight ≤ sideWeight
  geometryConstant : ℝ
  bufferPower : ℕ
  buffer_large : 8 ≤ bufferPower
  geometryError : VanishingModulus
  time : ℝ
  error_small : ∀ u, time ≤ u → error.value u ≤ 1 / 100
  geometryError_small : ∀ u, time ≤ u → geometryError.value u ≤ 1 / 8
  jetModulus_small : ∀ u, time ≤ u → jetModulus.value u ≤ 1
  baseShift : ℝ
  baseShift_nonnegative : 0 ≤ baseShift
  backstep : W.backstep ≤ R.backstep + baseShift
  far : ∀ x : {shift : ℝ // baseShift ≤ shift} × ℕ, ∀ u,
    (S.family.test x.2).workingAnchor + x.1.val - W.backstep - 3 < u →
      (S.family.test x.2).workingAnchor - R.backstep < u ∧ time + 2 < u ∧
        (S.family.test x.2).workingAnchor + offset + 2 < u
  regime : ∀ x : {shift : ℝ // baseShift ≤ shift} × ℕ, ∀ u,
    (S.family.test x.2).workingAnchor + x.1.val - W.backstep - 3 < u →
      Regime (controls x.2).estimates constant power sideWeight (posMin epsilon) u
  geometry : ∀ x : {shift : ℝ // baseShift ≤ shift} × ℕ, AngularGeometry (S.family.test x.2).path
  geometry_start : ∀ x, (geometry x).commonStart =
    (S.family.test x.2).workingAnchor + x.1.val - W.backstep
  geometry_determination : ∀ x sign j, (geometry x).determination sign j =
    chartDetermination E (S.family.test x.2).path (S.family.test x.2).ordinary.value
      (controls x.2).context.region (controls x.2).context.region_open (controls x.2).context.analytic
  geometry_weight : ∀ x, (geometry x).sideWeight = sideWeight
  geometry_sidePower : ∀ x, (geometry x).sidePower = (S.family.test x.2).geometry.sidePower
  geometry_epsilon : ∀ x, (geometry x).epsilon = epsilon
  geometry_constant : ∀ x, (geometry x).constant = geometryConstant
  geometry_error : ∀ x, (geometry x).error = geometryError
  geometry_order : ∀ x, (geometry x).jetOrder =
    W.jetOrder + W.taylorOrder
  geometry_power : ∀ x, (geometry x).polylogPower = power
  geometry_buffer : ∀ x, (geometry x).bufferPower = bufferPower
  geometry_rooms : ∀ x sign j z, z ∈ ((geometry x).room sign j).domain →
    z ∈ ((S.family.test x.2).geometry.room sign j).domain ∧
      z ∈ angularRange (S.family.test x.2).path j width ((S.family.test x.2).workingAnchor + offset) ∧
        |z.im| < 1 ∧ 50 ≤ (S.family.test x.2).path.rate j z.re
  geometry_cut : ∀ x sign j u, (geometry x).commonStart < u →
    ((geometry x).room sign j).upper u ≤ ((geometry x).room sign j).side u +
      2 * ((geometry x).room sign j).sideWidth u ∧
    ((geometry x).room sign j).sideWidth u ≤
      2 / (geometryConstant * (S.family.test x.2).path.rate j u *
        (1 + (S.family.test x.2).path.referenceLog j u) ^ bufferPower) ∧
    ((S.family.test x.2).geometry.room sign j).lower u ≤ ((geometry x).room sign j).lower u
  geometry_good : ∀ x sign j, epsilon j = (S.family.test x.2).geometry.epsilon j →
    ∀ u, (geometry x).commonStart < u →
      ((geometry x).room sign j).good u = ((S.family.test x.2).geometry.room sign j).good u
  geometry_collar : ∀ x sign j, epsilon j = (S.family.test x.2).geometry.epsilon j →
    ∀ z ∈ ((geometry x).room sign j).collar, z ∈ ((S.family.test x.2).geometry.room sign j).collar

open private exists_memberGeometry uniform_large from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily

end Hilbert16.TerminalAtlas.InitialChartData
