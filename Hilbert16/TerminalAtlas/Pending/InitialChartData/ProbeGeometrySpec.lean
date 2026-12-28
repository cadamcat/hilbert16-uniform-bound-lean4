import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbeVariations
/-! # The retained geometry of an exponential probe test -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

open private probeOrdinary probeMemberRate probeCenter probeCeiling AimedContours.dominanceWeight
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests

/-- Retained path, exponential ordinary test and chart-room geometry of a probe
member before selecting packet evaluations or a raw coverage threshold.
Source: 02-flags.tex:288–336,412–428; 03-separation.tex:911–919,1335–1392;
04-calculus.tex:704–790. -/
structure ProbeGeometrySpec (R : PacketRequest m n k b)
    (T : PacketTargets (initialChartCore C hm E V hV hVsub) R) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (X₀ : ExplicitFlagPaths A' (seedBackstep R))
    {J : ℕ} {V : ControlledPathVariations X₀ J}
    {U : UniformPathEstimates V (R.jetOrder + R.taylorOrder)}
    (UC : UniformContourConstruction U R.minimumSideWeight 2
      (probeCeiling R))
    (q : ℕ) (t : PacketTest F n b R) : Prop where
  path_start : t.path.start = (V.path q).anchor - R.backstep
  path_anchor : t.path.anchor = (V.path q).anchor
  path_freeLog : t.path.freeLog = (V.path q).freeLog
  path_referenceLog : t.path.referenceLog = (V.path q).referenceLog
  path_referenceBackground : t.path.referenceBackground = (V.path q).referenceBackground
  ord_value : t.ordinary.value = probeOrdinary T σ₀ X₀ q
  ord_start : t.ordinary.start = (V.path q).anchor - R.backstep - 1
  ord_halfWidth : t.ordinary.halfWidth = 1
  ord_domain : t.ordinary.domain =
    {z : ℂ | (V.path q).anchor - R.backstep - 1 < z.re ∧ |z.im| < 1}
  ord_real_ref : t.ordinary.real_reference = fun u j => b j +
    (T.point (σ₀ q) (Fin.castAdd k j) - b j) *
      Real.exp (-probeMemberRate R X₀ q * (u - probeCenter X₀ q))
  workingAnchor_eq : t.workingAnchor = (V.path q).anchor
  geom_commonStart : t.geometry.commonStart = (V.path q).anchor - R.backstep
  geom_constant : t.geometry.constant ≤ UC.constant
  geom_error : ∀ u, t.geometry.error.value u ≤ UC.error.value u
  geom_polylog : t.geometry.polylogPower ≤ UC.polylogPower
  geom_buffer : t.geometry.bufferPower ≤ max UC.bufferPower 6
  geom_sideWeight : t.geometry.sideWeight =
    max R.minimumSideWeight (AimedContours.dominanceWeight F)
  geom_epsilon : ∀ j, t.geometry.epsilon j = probeCeiling R j
  room_broad : ∀ sign j, (t.geometry.room sign j).domain ⊆
    angularRange (V.path q) j V.width ((V.path q).anchor - seedBackstep R)
  det_background : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → ∀ l,
    (t.geometry.determination sign j).background z l = E.background (probeOrdinary T σ₀ X₀ q z) l
  supplied_test : SuppliedTest E t (fun _ j => flagBandLift t.path j)
  follows_free : FollowsFreeRules t.path
  rooms : ChartTestRooms E t


end Hilbert16.TerminalAtlas.InitialChartData
