import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.CompatibleRates
import Hilbert16.Separation.DefectCorrection
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.LogLift
import Hilbert16.Separation.RawLogarithms
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.SeamExtension
/-!
# Inner proxies of a coupling: inputs and glued functions

The holomorphic proxies at an inner level `q < p` of a coupling at level `p`
are built from the level-`q` gluing of the band determinations: the same
selected cutoffs of the joins `j < q`, the outer band `q` reaching its own
side. The inputs are the finite-request controls that the rate corrections
use, without the inner proxies themselves; a quantitative control supplies
them, and so does a new coupling before its own inner proxies exist.
Source: 03-separation.tex:270–294, 321–433 (412: "constructed as in the proxy
lemma at level q"), 450–472.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The finite-request controls of a coupling other than its inner proxies:
every field of `CoupledQuantitativeControl` except `inner_proxies`, with the
same names and types. The inner rate corrections use only these; a new
coupling has them before its own inner proxies exist.
Source: 03-separation.tex:91–112,174–205,278–294,379–411,1335–1427. -/
structure InnerProxyInputs (G : CoupledFamily A E p ell) where
  far : CoupledFarThreshold G
  raw_labels : ∀ sign j, j ≤ p →
    (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels
  retained_joins : ∀ j, j < p → j ∈ R.retainedJoins
  normalizations : ∀ j : Fin m, j ≤ p → ∃ rs : List (NormalizationRequest m),
    (∀ r ∈ rs, r ∈ R.normalizations ∧ r.band = j) ∧
      ∀ l, (rs.map (fun r => r.exponent l)).sum =
        if j ≤ l ∧ l < p then ell l else 0
  zeroth : [] ∈ R.derivatives
  first : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R.derivatives
  polylogPower : ℕ
  bufferPower : ℕ
  polylog_bound : ∀ i, (A.test i).geometry.polylogPower ≤ polylogPower
  buffer_bound : ∀ i, (A.test i).geometry.bufferPower ≤ bufferPower
  sideWeight : ℝ
  side_weight_bound : ∀ i, (A.test i).geometry.sideWeight ≤ sideWeight
  leading_buffer : ∀ i (r child : Fin m), r ∉ Set.range F.freeNode → r < child →
    0 < F.coefficient r child → (∀ l, l < child → F.coefficient r l = 0) →
    2 * (1 + ∑ l, |F.coefficient r l|) ≤
      (A.test i).geometry.sideWeight * F.coefficient r child
  epsilon : Fin m → ℝ
  epsilon_positive : ∀ j, 0 < epsilon j
  epsilon_fixed : ∀ i j, (A.test i).geometry.epsilon j = epsilon j
  second_order : ∀ i, 2 ≤ (A.test i).geometry.jetOrder
  /-- At positive depth the request keeps real Taylor agreement of the
  backgrounds through order two, so that two determinations on the same path
  differ in phase by `O(Λ |v|³)`, below the good-contour margin `ε / Λ` on the
  angular scale. Source: 02-flags.tex:735–760; 03-separation.tex:91–112. -/
  taylor_order : 0 < p.val → 2 ≤ R.taylorOrder
  widthPower : ℕ
  room_widths : ∀ i sign j u, (A.test i).geometry.commonStart < u → far.threshold.Ready (A.test i).path u →
    1 / ((1 + (A.test i).path.referenceLog j u) ^ widthPower * (A.test i).path.rate j u) ≤
      ((A.test i).geometry.room sign j).sideWidth u ∧
    1 / ((1 + (A.test i).path.referenceLog j u) ^ widthPower * (A.test i).path.rate j u) ≤
      ((A.test i).geometry.room sign j).collarWidth u
  marginConstant : ℝ
  marginConstant_positive : 0 < marginConstant
  /-- The good collar retains its quadratic cosine margin.
  Source: 02-flags.tex:581–597. -/
  side_margin : ∀ i sign j u, (A.test i).geometry.commonStart < u → far.threshold.Ready (A.test i).path u →
    epsilon j / (marginConstant * (A.test i).path.rate j u ^ 2) ≤
      ((A.test i).geometry.room sign j).collarWidth u
  /-- Every good collar is at most a quarter of the quadratic angular scale
  throughout its room. Source: 02-flags.tex:581–597; 03-separation.tex:284–290. -/
  collar_upper : 0 < p.val → ∀ i sign j u,
    ((A.test i).geometry.room sign j).start < u →
    ((A.test i).geometry.room sign j).collarWidth u ≤
      epsilon j / (4 * (A.test i).path.rate j u ^ 2)
  /-- At positive depth the safe-column improvement holds on a logarithmic
  window wider than the box of the inner maximum principle: the box has
  half-length `C₁ log (2 + D)` with a fixed `C₁ > 1`, so that its harmonic
  barrier pays the end loss. The window is a request constant, raised by
  later requests. Source: 03-separation.tex:483–494. -/
  collar_window : 0 < p.val → 2 ≤ R.collarWindowConstant
  domains_open : ∀ i sign, IsOpen (coupledDomain (A.test i).geometry sign p)
  value_overlap : ∀ i, Set.EqOn (G.packet i true).value (G.packet i false).value
    (coupledDomain (A.test i).geometry true p ∩ coupledDomain (A.test i).geometry false p)
  rate_overlap : ∀ i l, p ≤ l → Set.EqOn
    ((G.packet i true).rate l) ((G.packet i false).rate l)
      (coupledDomain (A.test i).geometry true p ∩ coupledDomain (A.test i).geometry false p)
  /-- The two lateral determinations share the actual central function: their
  first-band logarithms of the inner indices agree on the common central room.
  Source: 03-separation.tex:270–277. -/
  central_overlap : 0 < p.val → ∀ i (l : Fin m), l < p → Set.EqOn
    (((A.test i).geometry.determination true C.firstBand).logarithm l)
    (((A.test i).geometry.determination false C.firstBand).logarithm l)
    (((A.test i).geometry.room true C.firstBand).domain ∩
      ((A.test i).geometry.room false C.firstBand).domain)
  source_owned : ∀ i sign q z, (G.packet i sign).sourceBand q < p →
    z ∈ coupledDomain (A.test i).geometry sign p →
    ((G.packet i sign).source q).value z ≠ 0 →
    signedHeight sign z <
      ((A.test i).geometry.room sign ((G.packet i sign).sourceBand q)).good z.re +
        ((A.test i).geometry.room sign ((G.packet i sign).sourceBand q)).collarWidth z.re
  cutoffLoss : VanishingModulus
  join_cutoff_smooth : ∀ i sign j (hj : j < p) z,
    z ∈ ((A.test i).geometry.room sign j).collar →
    ContDiffAt ℝ 1 ((G.packet i sign).joinRule j hj).value z
  join_cutoff_loss : ∀ i sign j (hj : j < p) z,
    z ∈ ((A.test i).geometry.room sign j).collar → far.threshold.Ready (A.test i).path z.re →
    ∀ direction ∈ ({1, Complex.I} : Finset ℂ),
      logPlusNorm (fderiv ℝ ((G.packet i sign).joinRule j hj).value
        z direction) ≤ cutoffLoss.value z.re * (A.test i).path.joinCost j z.re
  clock_comparison : ∃ t ∈ A.threshold.comparisons,
    t.1 = RateExpression.logarithm ⟨m - 1, by have hp := p.isLt; omega⟩
  gap_comparisons : ∀ j l : Fin m, j < l → ∃ t ∈ A.threshold.comparisons,
    t.1 = RateExpression.add (.logarithm j) (.mul (.constant (-1)) (.logarithm l))
  /-- Forward readiness as in `CoupledQuantitativeControl.forward_ready`: `T` is chosen after `H`
  and before the member and the time. Source: 04-calculus.tex:40–43,59–68. -/
  forward_ready : 0 < p.val → ∀ H : RateThreshold m,
    (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) →
    ∃ T : ℝ, ∀ i u, (A.test i).geometry.commonStart ≤ u → T ≤ u →
      (∀ e ∈ H.comparisons, e.1 = RateExpression.sinceAnchor →
        (A.test i).path.anchor + e.2 ≤ u) →
      H.Ready (A.test i).path u

/-- The forward readiness of the inputs as a distance after the common start. -/
theorem InnerProxyInputs.forward_ready_onset {G : CoupledFamily A E p ell} (I : InnerProxyInputs G)
    (hp : 0 < p.val) (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ i u, (A.test i).geometry.commonStart + s ≤ u →
      H.Ready (A.test i).path u :=
  A.forward_onset_of_far H (I.forward_ready hp H hH)

/-- A quantitative control supplies the inner inputs. -/
def CoupledQuantitativeControl.innerProxyInputs {G : CoupledFamily A E p ell}
    (Q : CoupledQuantitativeControl G) : InnerProxyInputs G where
  far := Q.far
  raw_labels := Q.raw_labels
  retained_joins := Q.retained_joins
  normalizations := Q.normalizations
  zeroth := Q.zeroth
  first := Q.first
  polylogPower := Q.polylogPower
  bufferPower := Q.bufferPower
  polylog_bound := Q.polylog_bound
  buffer_bound := Q.buffer_bound
  sideWeight := Q.sideWeight
  side_weight_bound := Q.side_weight_bound
  leading_buffer := Q.leading_buffer
  epsilon := Q.epsilon
  epsilon_positive := Q.epsilon_positive
  epsilon_fixed := Q.epsilon_fixed
  second_order := Q.second_order
  taylor_order := Q.taylor_order
  widthPower := Q.widthPower
  room_widths := Q.room_widths
  marginConstant := Q.marginConstant
  marginConstant_positive := Q.marginConstant_positive
  side_margin := Q.side_margin
  collar_upper := Q.collar_upper
  collar_window := Q.collar_window
  domains_open := Q.domains_open
  value_overlap := Q.value_overlap
  rate_overlap := Q.rate_overlap
  central_overlap := Q.central_overlap
  source_owned := Q.source_owned
  cutoffLoss := Q.cutoffLoss
  join_cutoff_smooth := Q.join_cutoff_smooth
  join_cutoff_loss := Q.join_cutoff_loss
  clock_comparison := Q.clock_comparison
  gap_comparisons := Q.gap_comparisons
  forward_ready := Q.forward_ready

/-- The selected cutoffs of the joins below level `q`, extended by their
constant outer values; zero from index `q` on. -/
noncomputable def innerJoinSequence (G : CoupledFamily A E p ell) (i : ι) (sign : Bool)
    (q : Fin m) (hq : q ≤ p) (z : ℂ) (a : ℕ) : ℂ :=
  if h : a < q.val then
    extendedJoinCutoff G i sign ⟨a, h.trans q.isLt⟩
      (show a < p.val from lt_of_lt_of_le h hq) z
  else 0

/-- The level-`q` lateral gluing of band functions `v j` (one per band) by the
selected cutoffs of the joins `j < q`. -/
noncomputable def innerLateralGlue (G : CoupledFamily A E p ell) (i : ι) (sign : Bool)
    (q : Fin m) (hq : q ≤ p) (v : Fin m → ℂ → ℂ) (z : ℂ) : ℂ :=
  successiveInterpolation (fun a => if h : a < m then v ⟨a, h⟩ z else 0)
    (innerJoinSequence G i sign q hq z) q.val

/-- The level-`q` gluing on the union of the two root-clipped lateral
domains: the positive representative wherever it is defined. -/
noncomputable def innerFullGlue (G : CoupledFamily A E p ell) (i : ι)
    (q : Fin m) (hq : q ≤ p) (v : Bool → Fin m → ℂ → ℂ) : ℂ → ℂ :=
  lateralGlue (fun sign => coupledDomain (rootClippedGeometry (A.test i).geometry) sign q)
    (fun sign => innerLateralGlue G i sign q hq (v sign))

/-- The glued level-`q` scale of index `l`. -/
noncomputable def innerFullScale (G : CoupledFamily A E p ell) (i : ι)
    (l q : Fin m) (hq : q ≤ p) : ℂ → ℂ :=
  innerFullGlue G i q hq (fun sign j => ((A.test i).geometry.determination sign j).scale l)

/-- The glued level-`q` logarithm of index `l`. -/
noncomputable def innerFullLog (G : CoupledFamily A E p ell) (i : ι)
    (l q : Fin m) (hq : q ≤ p) : ℂ → ℂ :=
  innerFullGlue G i q hq (fun sign j => ((A.test i).geometry.determination sign j).logarithm l)

/-- The area Cauchy correction of the glued level-`q` scale on the cut
`ub < Re z` of the root-clipped level-`q` domain. -/
noncomputable def innerScaleCorrection (G : CoupledFamily A E p ell) (i : ι)
    (l q : Fin m) (hq : q ≤ p) (ub : ℝ) (z : ℂ) : ℂ :=
  (Complex.I / 2) * areaCauchyTransform
    (zeroExtendedPathDefect
      (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q ∩ {w : ℂ | ub < w.re})
      (innerFullScale G i l q hq)) z

/-- The corrected level-`q` scale of index `l`. -/
noncomputable def innerProxyScale (G : CoupledFamily A E p ell) (i : ι)
    (l q : Fin m) (hq : q ≤ p) (ub : ℝ) (z : ℂ) : ℂ :=
  innerFullScale G i l q hq z - innerScaleCorrection G i l q hq ub z

/-- The logarithm of the corrected level-`q` scale of index `q`, lifted near
the glued logarithm. -/
noncomputable def innerProxyLog (G : CoupledFamily A E p ell) (i : ι)
    (q : Fin m) (hq : q ≤ p) (ub : ℝ) : ℂ → ℂ :=
  perturbedLogarithm (innerFullLog G i q q hq) (innerProxyScale G i q q hq ub)

end Hilbert16.Separation
