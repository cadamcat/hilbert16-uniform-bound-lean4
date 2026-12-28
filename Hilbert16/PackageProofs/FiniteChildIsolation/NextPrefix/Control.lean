import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
/-!
# Quantitative control on the original coupled family

Retain all supplied finite request, seam and geometric data in the native
control record and correct the inner scales on that same family.
Source: 03-separation.tex:91–112,270–294,321–433.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Assemble the existing control record without changing the supplied family. -/
def controlOfData (G : CoupledFamily A E p ell)
    (far : CoupledFarThreshold G)
    (raw_labels : ∀ sign j, j ≤ p →
    (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels)
    (retained_joins : ∀ j, j < p → j ∈ R.retainedJoins)
    (normalizations : ∀ j : Fin m, j ≤ p → ∃ rs : List (NormalizationRequest m),
    (∀ r ∈ rs, r ∈ R.normalizations ∧ r.band = j) ∧
      ∀ l, (rs.map (fun r => r.exponent l)).sum =
        if j ≤ l ∧ l < p then ell l else 0)
    (zeroth : [] ∈ R.derivatives)
    (first : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R.derivatives)
    (polylogPower : ℕ)
    (bufferPower : ℕ)
    (polylog_bound : ∀ i, (A.test i).geometry.polylogPower ≤ polylogPower)
    (buffer_bound : ∀ i, (A.test i).geometry.bufferPower ≤ bufferPower)
    (sideWeight : ℝ)
    (side_weight_bound : ∀ i, (A.test i).geometry.sideWeight ≤ sideWeight)
    (leading_buffer : ∀ i (r child : Fin m), r ∉ Set.range F.freeNode → r < child →
    0 < F.coefficient r child → (∀ l, l < child → F.coefficient r l = 0) →
    2 * (1 + ∑ l, |F.coefficient r l|) ≤
      (A.test i).geometry.sideWeight * F.coefficient r child)
    (epsilon : Fin m → ℝ)
    (epsilon_positive : ∀ j, 0 < epsilon j)
    (epsilon_fixed : ∀ i j, (A.test i).geometry.epsilon j = epsilon j)
    (second_order : ∀ i, 2 ≤ (A.test i).geometry.jetOrder)
    (taylor_order : 0 < p.val → 2 ≤ R.taylorOrder)
    (widthPower : ℕ)
    (room_widths : ∀ i sign j u, (A.test i).geometry.commonStart < u →
      far.threshold.Ready (A.test i).path u →
    1 / ((1 + (A.test i).path.referenceLog j u) ^ widthPower * (A.test i).path.rate j u) ≤
      ((A.test i).geometry.room sign j).sideWidth u ∧
    1 / ((1 + (A.test i).path.referenceLog j u) ^ widthPower * (A.test i).path.rate j u) ≤
      ((A.test i).geometry.room sign j).collarWidth u)
    (marginConstant : ℝ)
    (marginConstant_positive : 0 < marginConstant)
    (side_margin : ∀ i sign j u, (A.test i).geometry.commonStart < u →
      far.threshold.Ready (A.test i).path u →
    epsilon j / (marginConstant * (A.test i).path.rate j u ^ 2) ≤
      ((A.test i).geometry.room sign j).collarWidth u)
    (collar_upper : 0 < p.val → ∀ i sign j u,
    ((A.test i).geometry.room sign j).start < u →
    ((A.test i).geometry.room sign j).collarWidth u ≤
      epsilon j / (4 * (A.test i).path.rate j u ^ 2))
    (collar_window : 0 < p.val → 2 ≤ R.collarWindowConstant)
    (domains_open : ∀ i sign, IsOpen (coupledDomain (A.test i).geometry sign p))
    (value_overlap : ∀ i, Set.EqOn (G.packet i true).value (G.packet i false).value
    (coupledDomain (A.test i).geometry true p ∩ coupledDomain (A.test i).geometry false p))
    (rate_overlap : ∀ i l, p ≤ l → Set.EqOn
    ((G.packet i true).rate l) ((G.packet i false).rate l)
      (coupledDomain (A.test i).geometry true p ∩ coupledDomain (A.test i).geometry false p))
    (central_overlap : 0 < p.val → ∀ i (l : Fin m), l < p → Set.EqOn
    (((A.test i).geometry.determination true C.firstBand).logarithm l)
    (((A.test i).geometry.determination false C.firstBand).logarithm l)
    (((A.test i).geometry.room true C.firstBand).domain ∩
      ((A.test i).geometry.room false C.firstBand).domain))
    (source_owned : ∀ i sign q z, (G.packet i sign).sourceBand q < p →
    z ∈ coupledDomain (A.test i).geometry sign p →
    ((G.packet i sign).source q).value z ≠ 0 →
    signedHeight sign z <
      ((A.test i).geometry.room sign ((G.packet i sign).sourceBand q)).good z.re +
        ((A.test i).geometry.room sign ((G.packet i sign).sourceBand q)).collarWidth z.re)
    (cutoffLoss : VanishingModulus)
    (join_cutoff_smooth : ∀ i sign j (hj : j < p) z,
    z ∈ ((A.test i).geometry.room sign j).collar →
    ContDiffAt ℝ 1 ((G.packet i sign).joinRule j hj).value z)
    (join_cutoff_loss : ∀ i sign j (hj : j < p) z,
    z ∈ ((A.test i).geometry.room sign j).collar → far.threshold.Ready (A.test i).path z.re →
    ∀ direction ∈ ({1, Complex.I} : Finset ℂ),
      logPlusNorm (fderiv ℝ ((G.packet i sign).joinRule j hj).value
        z direction) ≤ cutoffLoss.value z.re * (A.test i).path.joinCost j z.re)
    (clock_comparison : ∃ t ∈ A.threshold.comparisons,
    t.1 = RateExpression.logarithm ⟨m - 1, by have hp := p.isLt; omega⟩)
    (gap_comparisons : ∀ j l : Fin m, j < l → ∃ t ∈ A.threshold.comparisons,
    t.1 = RateExpression.add (.logarithm j) (.mul (.constant (-1)) (.logarithm l)))
    (forward_ready : 0 < p.val → ∀ H : RateThreshold m,
    (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) →
    ∃ T : ℝ, ∀ i u, (A.test i).geometry.commonStart ≤ u → T ≤ u →
      (∀ e ∈ H.comparisons, e.1 = RateExpression.sinceAnchor →
        (A.test i).path.anchor + e.2 ≤ u) →
      H.Ready (A.test i).path u)
 : CoupledQuantitativeControl G where
  far := far
  raw_labels := raw_labels
  retained_joins := retained_joins
  normalizations := normalizations
  zeroth := zeroth
  first := first
  polylogPower := polylogPower
  bufferPower := bufferPower
  polylog_bound := polylog_bound
  buffer_bound := buffer_bound
  sideWeight := sideWeight
  side_weight_bound := side_weight_bound
  leading_buffer := leading_buffer
  epsilon := epsilon
  epsilon_positive := epsilon_positive
  epsilon_fixed := epsilon_fixed
  second_order := second_order
  taylor_order := taylor_order
  widthPower := widthPower
  room_widths := room_widths
  marginConstant := marginConstant
  marginConstant_positive := marginConstant_positive
  side_margin := side_margin
  collar_upper := collar_upper
  collar_window := collar_window
  domains_open := domains_open
  value_overlap := value_overlap
  rate_overlap := rate_overlap
  central_overlap := central_overlap
  source_owned := source_owned
  cutoffLoss := cutoffLoss
  join_cutoff_smooth := join_cutoff_smooth
  join_cutoff_loss := join_cutoff_loss
  clock_comparison := clock_comparison
  gap_comparisons := gap_comparisons
  forward_ready := forward_ready
  inner_proxies := fun hp => (InnerProxies.exists_positive_inner_proxies G
    far raw_labels retained_joins normalizations zeroth
    first polylogPower bufferPower polylog_bound buffer_bound
    sideWeight side_weight_bound leading_buffer epsilon epsilon_positive
    epsilon_fixed second_order taylor_order widthPower room_widths
    marginConstant marginConstant_positive side_margin collar_upper collar_window
    domains_open value_overlap rate_overlap central_overlap source_owned
    cutoffLoss join_cutoff_smooth join_cutoff_loss clock_comparison gap_comparisons
    forward_ready
    hp).some

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
