import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.ReindexedTests
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketDesign.Bridge
import Hilbert16.RootTargets.RootAnalytic
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootFamily
/-
Subfamilies of a first-band coupling and its analytic package.

Restricting a controlled family to a subfamily keeps every function,
constant, threshold and selected history. The coupling, its far
thresholds, the holomorphic proxies, their growth, the source ratios, the
first-band uniform data and a selected coupled family all restrict member
by member, with the same numerical constants. The restricted root coupling
of the restricted family is the restriction of the root coupling.
Source: 03-separation.tex:91–112,321–557,1335–1374.
-/
noncomputable section

namespace Hilbert16.RootTargets

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι κ : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The coupling restricted to a subfamily. -/
def reindexCoupled (G : CoupledFamily A E p ell) (σ : κ → ι) :
    CoupledFamily (A.reindex σ) (fun j => E (σ j)) p ell where
  bounds := G.bounds.onSubfamily σ
  packet := fun j sign => G.packet (σ j) sign
  sourceCount := G.sourceCount
  sourcePrecision := G.sourcePrecision
  sourcePrecision_positive := G.sourcePrecision_positive
  commonBound := G.commonBound
  commonBound_positive := G.commonBound_positive
  source_count := fun j sign => G.source_count (σ j) sign
  source_precision := fun j sign q => G.source_precision (σ j) sign q
  source_prefactor := fun j sign q => G.source_prefactor (σ j) sign q
  source_cost := fun j sign q => G.source_cost (σ j) sign q
  join_precision := fun j sign => G.join_precision (σ j) sign
  join_constant := fun j sign => G.join_constant (σ j) sign

/-- The root coupling of a restricted family is the restricted root
coupling. -/
theorem rootCoupledFamily_reindex
    (hp : p.val = 0)
    (hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ R.labels)
    (B : DifferentiatedPacketBounds A E) (σ : κ → ι) :
    rootCoupledFamily (A.reindex σ) (fun j => E (σ j)) hp
        hlabel (B.onSubfamily σ) =
      reindexCoupled (rootCoupledFamily A E hp hlabel B) σ :=
  rfl

/-- A far threshold restricted to a subfamily. -/
def reindexFar {G : CoupledFamily A E p ell} (H : CoupledFarThreshold G)
    (σ : κ → ι) : CoupledFarThreshold (reindexCoupled G σ) where
  threshold := H.threshold
  expressions := H.expressions
  packet_ready := fun j u hu => H.packet_ready (σ j) u hu

/-- Holomorphic proxies restricted to a subfamily. -/
def reindexProxy {G : CoupledFamily A E p ell} (P : CoupledProxyFamily G)
    (σ : κ → ι) : CoupledProxyFamily (reindexCoupled G σ) where
  far := reindexFar P.far σ
  narrowing := fun j => P.narrowing (σ j)
  domain_open := fun j => P.domain_open (σ j)
  ready := fun j z hz => P.ready (σ j) z hz
  full_forward := fun j => P.full_forward (σ j)
  sideWeight := P.sideWeight
  side_weight_bound := fun j => P.side_weight_bound (σ j)
  value := fun j => P.value (σ j)
  value_continuous := fun j => P.value_continuous (σ j)
  value_smooth := fun j => P.value_smooth (σ j)
  value_on := fun j sign => P.value_on (σ j) sign
  rawRate := fun j => P.rawRate (σ j)
  rate_on := fun j sign l hl => P.rate_on (σ j) sign l hl
  rawLog := fun j => P.rawLog (σ j)
  raw_log_piece := fun j sign i l z hi hz hz' => P.raw_log_piece (σ j) sign i l z hi hz hz'
  raw_log_join := fun j sign i hi l z hz hz' => P.raw_log_join (σ j) sign i hi l z hz hz'
  scale := fun j => P.scale (σ j)
  logarithm := fun j => P.logarithm (σ j)
  scale_holomorphic := fun j l hl => P.scale_holomorphic (σ j) l hl
  logarithm_holomorphic := fun j l hl => P.logarithm_holomorphic (σ j) l hl
  lifted_identity := fun j l z hl hz => P.lifted_identity (σ j) l z hl hz
  error := P.error
  scale_approximation := fun j l z hl hz => P.scale_approximation (σ j) l z hl hz
  logarithm_approximation := fun j l z hl hz => P.logarithm_approximation (σ j) l z hl hz
  comparison := P.comparison
  comparison_positive := P.comparison_positive
  scale_real_bound := fun j z hz => P.scale_real_bound (σ j) z hz
  barrier_bound := fun j z hz => P.barrier_bound (σ j) z hz
  side_defining := fun j sign z hz => P.side_defining (σ j) sign z hz
  positive := fun j z hz => P.positive (σ j) z hz
  side_fringe := fun j z hz hx => P.side_fringe (σ j) z hz hx

/-- Proxy growth restricted to a subfamily. -/
def reindexGrowth {G : CoupledFamily A E p ell} {P : CoupledProxyFamily G}
    (H : CoupledProxyGrowth G P) (σ : κ → ι) :
    CoupledProxyGrowth (reindexCoupled G σ) (reindexProxy P σ) where
  far := reindexFar H.far σ
  proxy_ready := fun j u hu => H.proxy_ready (σ j) u hu
  backstep := H.backstep
  backstep_nonnegative := H.backstep_nonnegative
  backstep_root := H.backstep_root
  backstep_pos := H.backstep_pos
  constant := H.constant
  constant_positive := H.constant_positive
  growth := fun j z hz hr hs => H.growth (σ j) z hz hr hs
  side_growth := fun j z hz hx hr hs => H.side_growth (σ j) z hz hx hr hs
  safe_columns := fun j a ha hs => H.safe_columns (σ j) a ha hs

/-- Source ratios restricted to a subfamily. The far thresholds produced by
the bounded-slope, large-slope and escape clauses restrict as well. -/
def reindexRatios {G : CoupledFamily A E p ell} {P : CoupledProxyFamily G}
    (H : CoupledSourceRatios G P) (σ : κ → ι) :
    CoupledSourceRatios (reindexCoupled G σ) (reindexProxy P σ) where
  far := reindexFar H.far σ
  proxy_ready := fun j u hu => H.proxy_ready (σ j) u hu
  comparison := H.comparison
  comparison_positive := H.comparison_positive
  fringe_comparison := fun j sign hp a ha hr => H.fringe_comparison (σ j) sign hp a ha hr
  central_comparison := fun j a ha hr => H.central_comparison (σ j) a ha hr
  bounded_slope := fun ρ M hρ hM => by
    obtain ⟨c, hc, T, hT, hbound⟩ := H.bounded_slope ρ M hρ hM
    exact ⟨c, hc, reindexFar T σ, fun j u hu => hT (σ j) u hu,
      fun j sign hp a ha hr hM' sourceSign q z hz hstart hv hx =>
        hbound (σ j) sign hp a ha hr hM' sourceSign q z hz hstart hv hx⟩
  bounded_central_slope := fun ρ low high hρ hlow hle => by
    obtain ⟨c, hc, T, hT, hbound⟩ := H.bounded_central_slope ρ low high hρ hlow hle
    exact ⟨c, hc, reindexFar T σ, fun j u hu => hT (σ j) u hu,
      fun j hp a ha hr hl hh sourceSign q z hz hstart hv hx =>
        hbound (σ j) hp a ha hr hl hh sourceSign q z hz hstart hv hx⟩
  large_slope := fun ρ hρ => by
    obtain ⟨M, c, hM, hc, T, hT, hbound⟩ := H.large_slope ρ hρ
    exact ⟨M, c, hM, hc, reindexFar T σ, fun j u hu => hT (σ j) u hu,
      fun j hp a ha hr hM' sourceSign q z hz hstart hv hx =>
        hbound (σ j) hp a ha hr hM' sourceSign q z hz hstart hv hx⟩
  escape := fun L hL => by
    obtain ⟨T, hT, hbound⟩ := H.escape L hL
    exact ⟨reindexFar T σ, fun j u hu => hT (σ j) u hu,
      fun j sign q z hz hstart hr hv => hbound (σ j) sign q z hz hstart hr hv⟩

/-- First-band uniform data restricted to a subfamily. -/
def reindexUniform {B : DifferentiatedPacketBounds A E}
    (U : FirstBandUniformData A E B) (σ : κ → ι) :
    FirstBandUniformData (A.reindex σ) (fun j => E (σ j)) (B.onSubfamily σ) where
  raw_root := U.raw_root
  zeroth := U.zeroth
  first := U.first
  polylogPower := U.polylogPower
  polylog_bound := fun j => U.polylog_bound (σ j)
  bufferPower := U.bufferPower
  buffer_bound := fun j => U.buffer_bound (σ j)
  sideWeight := U.sideWeight
  side_weight_bound := fun j => U.side_weight_bound (σ j)
  leading_buffer := fun j => U.leading_buffer (σ j)
  epsilon := U.epsilon
  epsilon_positive := U.epsilon_positive
  epsilon_fixed := fun j => U.epsilon_fixed (σ j)
  second_order := fun j => U.second_order (σ j)
  widthPower := U.widthPower
  room_widths := fun j => U.room_widths (σ j)
  marginConstant := U.marginConstant
  marginConstant_positive := U.marginConstant_positive
  side_margin := fun j => U.side_margin (σ j)

/-- The analytic package restricted to a subfamily. -/
def reindexPackage {hp : p.val = 0}
    {B : DifferentiatedPacketBounds A E} {U : FirstBandUniformData A E B}
    (P : RootAnalyticPackage A E hp B U) (σ : κ → ι) :
    RootAnalyticPackage (A.reindex σ) (fun j => E (σ j)) hp
      (B.onSubfamily σ) (reindexUniform U σ) where
  proxy := reindexProxy P.proxy σ
  growth := reindexGrowth P.growth σ
  ratios := reindexRatios P.ratios σ

variable {D : PacketData C} {V : PacketPathSupply C D}

/-- A selected coupled family restricted to a subfamily, on the same path
supply. -/
def reindexSelected {G : CoupledFamily A E p ell}
    (H : SelectedCoupledFamily V G) (σ : κ → ι) :
    SelectedCoupledFamily V (reindexCoupled G σ) where
  selected := fun j => H.selected (σ j)
  request := fun j => H.request (σ j)
  tests := fun j => H.tests (σ j)
  values := fun j sign => H.values (σ j) sign
  lifts := fun j => H.lifts (σ j)

#print axioms reindexProxy
#print axioms reindexRatios
#print axioms reindexPackage
#print axioms reindexSelected

end Hilbert16.RootTargets
