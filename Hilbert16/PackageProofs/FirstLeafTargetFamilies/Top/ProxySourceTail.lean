import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorForwardReady
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ProxySourceBounds
import Hilbert16.PackageProofs.HolomorphicProxies.Top.TailGeometry
/-!
# Uniform source-ready tails of the original coupled domains

One offset from the original working anchors pays the actual source
threshold on every member, including its closed left edge. The native
angular tails preserve all functions and the selected joins.
Source: 03-separation.tex:379–433,1335–1379.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.HolomorphicProxies
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}
  {p : Fin m} {ell : Space m}

/-- The original selected family supplies actual native tails with a
single start offset and full-closure readiness for any permitted threshold. -/
theorem leaf_source_ready_narrowings
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (H : RateThreshold m)
    (expressions : ∀ e ∈ H.comparisons,
      ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1) :
    ∃ (offset : ℝ) (N : ∀ q, AngularNarrowing (S.family.test q).geometry p),
      1 ≤ offset ∧ ∀ q,
      (N q).geometry.commonStart = (S.family.test q).workingAnchor + offset ∧
      (N q).geometry.constant = (S.family.test q).geometry.constant ∧
      (N q).geometry.sideWeight = (S.family.test q).geometry.sideWeight ∧
      (N q).geometry.polylogPower = (S.family.test q).geometry.polylogPower ∧
      (N q).geometry.bufferPower = (S.family.test q).geometry.bufferPower ∧
      (N q).geometry.epsilon = (S.family.test q).geometry.epsilon ∧
      (N q).geometry.error = (S.family.test q).geometry.error ∧
      fullCoupledDomain (N q).geometry p =
        fullCoupledDomain (S.family.test q).geometry p ∩
          {z : ℂ | (S.family.test q).workingAnchor + offset < z.re} ∧
      (∀ z ∈ closure (fullCoupledDomain (N q).geometry p),
        H.Ready (S.family.test q).path z.re) ∧
      ∀ u, (S.family.test q).workingAnchor + offset < u →
        (u : ℂ) ∈ fullCoupledDomain (N q).geometry p := by
  obtain ⟨s, hs, ready⟩ := leaf_anchor_forward_ready S H expressions
  let offset := s + 1
  have hoffset : 1 ≤ offset := by dsimp [offset]; linarith
  have hstart (q : ℕ) : (S.family.test q).geometry.commonStart ≤
      (S.family.test q).workingAnchor + offset := by
    have h := (S.family.test q).geometry_backstep
    linarith [R.backstep_nonnegative]
  let N := fun q => tailAngularNarrowing (S.family.test q).geometry p
    ((S.family.test q).workingAnchor + offset) (hstart q)
  refine ⟨offset, N, hoffset, ?_⟩
  intro q
  have domain := tailAngularGeometry_fullCoupledDomain (S.family.test q).geometry p
    ((S.family.test q).workingAnchor + offset) (hstart q)
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, domain, ?_, ?_⟩
  · intro z hz
    have hclosed : IsClosed {w : ℂ | (S.family.test q).workingAnchor + offset ≤ w.re} :=
      isClosed_le continuous_const Complex.continuous_re
    have hsub : fullCoupledDomain (N q).geometry p ⊆
        {w : ℂ | (S.family.test q).workingAnchor + offset ≤ w.re} := by
      intro w hw
      change (S.family.test q).workingAnchor + offset ≤ w.re
      have hold : w ∈ fullCoupledDomain (S.family.test q).geometry p ∩
          {z : ℂ | (S.family.test q).workingAnchor + offset < z.re} := domain ▸ hw
      exact hold.2.le
    have hleft := closure_minimal hsub hclosed hz
    apply ready q z.re
    dsimp [offset] at hleft
    linarith
  · intro u hu
    exact ⟨true, real_mem_coupled_domain (N q).geometry true p u hu⟩

/-- On the actual native tails the SAME source envelope has its original
cost constant, amplitude and spare half-cost, without a readiness premise. -/
theorem leaf_proxy_source_tail
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (G : CoupledFamily S.family S.evaluation p ell) (source : CoupledSourceEnvelope G) :
    ∃ (offset : ℝ) (N : ∀ q, AngularNarrowing (S.family.test q).geometry p),
      1 ≤ offset ∧ ∀ q,
      (N q).geometry.commonStart = (S.family.test q).workingAnchor + offset ∧
      (N q).geometry.constant = (S.family.test q).geometry.constant ∧
      (N q).geometry.sideWeight = (S.family.test q).geometry.sideWeight ∧
      (N q).geometry.polylogPower = (S.family.test q).geometry.polylogPower ∧
      (N q).geometry.bufferPower = (S.family.test q).geometry.bufferPower ∧
      (N q).geometry.epsilon = (S.family.test q).geometry.epsilon ∧
      (N q).geometry.error = (S.family.test q).geometry.error ∧
      fullCoupledDomain (N q).geometry p =
        fullCoupledDomain (S.family.test q).geometry p ∩
          {z : ℂ | (S.family.test q).workingAnchor + offset < z.re} ∧
      (∀ z ∈ closure (fullCoupledDomain (N q).geometry p),
        source.far.threshold.Ready (S.family.test q).path z.re) ∧
      (∀ u, (S.family.test q).workingAnchor + offset < u →
        (u : ℂ) ∈ fullCoupledDomain (N q).geometry p) ∧
      (∀ sign j z, z ∈ coupledDomain (N q).geometry sign p →
        ((G.packet q sign).source j).value z ≠ 0 →
        Real.exp (source.costConstant * Real.exp z.re) ≤ ((G.packet q sign).source j).cost z ∧
        G.commonBound * Real.exp (-G.sourcePrecision / 2 * ((G.packet q sign).source j).cost z) ≤
          G.commonBound * source.amplitude * Real.exp (-z.re)) ∧
      ∀ sign z, z ∈ coupledDomain (N q).geometry sign p →
        (∀ j, ‖((G.packet q sign).source j).value z‖ ≤
          (G.commonBound * source.amplitude) * Real.exp (-z.re)) ∧
        ‖∑ j, ((G.packet q sign).source j).value z‖ ≤
          (((G.sourceCount : ℝ) + 1) * G.commonBound * source.amplitude) * Real.exp (-z.re) := by
  obtain ⟨offset, N, hoffset, data⟩ :=
    leaf_source_ready_narrowings (p := p) S source.far.threshold source.far.expressions
  refine ⟨offset, N, hoffset, ?_⟩
  intro q
  obtain ⟨hstart, hc, hw, hp, hb, he, herr, domain, ready, ray⟩ := data q
  refine ⟨hstart, hc, hw, hp, hb, he, herr, domain, ready, ray, ?_, ?_⟩
  · intro sign j z hz active
    have hzold := (N q).coupled_subset sign hz
    have hr := ready z (subset_closure ⟨sign, hz⟩)
    refine ⟨source.double_exponential q sign j z hzold hr active, ?_⟩
    have spare := mul_le_mul_of_nonneg_left (source.spare_cost q sign j z hzold hr active)
      G.commonBound_positive.le
    simpa only [mul_assoc, neg_div] using spare
  · intro sign z hz
    exact leaf_packet_source_envelope G source q sign z ((N q).coupled_subset sign hz)
      (ready z (subset_closure ⟨sign, hz⟩))


end Hilbert16.PackageProofs.FirstLeafTargetFamilies
