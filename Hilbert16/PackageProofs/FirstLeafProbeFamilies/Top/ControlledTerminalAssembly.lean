import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CouplingMembers
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalComparisonGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalGeometryFields
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalMemberCosts
import Hilbert16.PackageProofs.TerminalIsolation.FamilyCut
import Hilbert16.Retest.FormalArray
/-!
# A controlled terminal family on the original target windows

The exact records and the original common packet bounds supply every
field of terminal comparison. The supported source costs and canonical
geometry survive restriction to the chosen tail of the original tests.
Source: 03-separation.tex:1128–1166,1335–1374,1410–1427.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}

/-- Assemble all common terminal data from the actual records, unchanged
member couplings, original compact room, and fixed backstep columns. -/
def probeControlledTerminalFamily
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (exact : S.Exact) (G : CoupledFamily S.family S.evaluation p ell)
    (envelope : CoupledSourceEnvelope G) (P : SelectedCoupledFamily D.pathSupply G)
    (parent : ℕ → SelectedCoupledPrefix D.pathSupply p ell)
    (earlier : ∀ q, EarlierTerminalZero (parent q) a)
    (I : ∀ q, TerminalIsolation (parent q) a last (earlier q))
    (next : ∀ q, (I q).next = P.selected q)
    (history : ∀ q, (P.selected q).history = S.history q)
    (coupling : ∀ q, HEq (P.selected q).coupled (probeCoupledMember G q))
    (narrowing : ∀ q, HEq (I q).narrowing (terminalCut (I q).next.test.geometry p last (I q).left))
    (K c : ℝ) (hK : 0 < K) (hc : 0 < c)
    (constant : ∀ q, (I q).constant = K) (precision : ∀ q, (I q).precision = c)
    (index : ℕ → ℕ) (anchor : ℕ → ℝ) (anchor_far : Tendsto anchor atTop atTop)
    (left_after : ∀ q, (I (index q)).left < anchor q - 3)
    (ready : ∀ q u, anchor q - 3 < u →
      envelope.far.threshold.Ready (S.family.test (index q)).path u)
    (compact : Set (ComplexSpace n)) (hcompact : IsCompact compact)
    (room : R.ordinary.larger ⊆ compact)
    (coefficient : ∀ sign, compact ⊆ (C.coefficient sign (Function.update ell p a)).domain) :
    ControlledTerminalFamily D.pathSupply p ell a last := by
  have request (q : ℕ) : (I q).next.request = R := by
    rw [next q]
    exact P.request q
  have tests (q : ℕ) : HEq (I q).next.test (S.family.test q) := by
    rw [next q]
    exact P.tests q
  have fields (q : ℕ) := probe_terminal_geometry_fields (I q).next.test (S.family.test q)
    (request q) (tests q) p last (I q).narrowing (narrowing q)
  choose ordinary common narrowCommon geometryConstant polylog buffer side epsilon error domains goods using fields
  have members (q : ℕ) := probe_terminal_member_costs S exact G envelope q (I q).next
    (by rw [next q]; exact history q) (by rw [next q]; exact coupling q)
  choose paths counts costs using members
  let B := max K (max S.family.commonBound S.controls.sideWeight)
  have hB : 0 < B := hK.trans_le (le_max_left _ _)
  have geometryBound (q : ℕ) : (I q).narrowing.geometry.constant ≤ S.family.commonBound := by
    rw [geometryConstant q]
    exact S.family.geometry_bound q
  refine {
    selected := fun q => parent (index q)
    earlier := fun q => earlier (index q)
    isolated := fun q => I (index q)
    anchor := anchor
    anchors_far := anchor_far
    left := fun q => anchor q - 3
    left_after := left_after
    backstep := 3
    backstep_positive := by norm_num
    left_backstep := fun _ => le_rfl
    window_room := fun q => by linarith
    bound := B
    bound_positive := hB
    constant_bound := fun q => by rw [constant (index q)]; exact le_max_left _ _
    precision := c
    precision_positive := hc
    precision_bound := fun q => (precision (index q)).symm.le
    sourceCount := G.sourceCount
    source_count := fun q => counts (index q)
    costExponent := envelope.costConstant
    costExponent_positive := envelope.costConstant_positive
    cost_growth := ?_
    stripHeight := S.family.commonBound ^ 2
    stripHeight_positive := sq_pos_of_pos S.family.commonBound_positive
    strip := ?_
    geometry_bound := fun q => (geometryBound (index q)).trans
      ((le_max_left S.family.commonBound S.controls.sideWeight).trans (le_max_right _ _))
    polylogPower := S.family.polylogBound
    polylog_bound := fun q => by rw [polylog (index q)]; exact S.family.polylog_bound (index q)
    bufferPower := S.family.bufferBound
    buffer_bound := fun q => by rw [buffer (index q)]; exact S.family.buffer_bound (index q)
    side_weight_bound := fun q => by
      rw [side (index q)]
      exact (S.controls.side_weight_bound (index q)).trans
        ((le_max_right S.family.commonBound S.controls.sideWeight).trans (le_max_right _ _))
    epsilon := S.controls.epsilon
    epsilon_positive := S.controls.epsilon_positive
    epsilon_fixed := fun q j => by rw [epsilon (index q)]; exact S.controls.epsilon_fixed (index q) j
    geometryError := S.family.geometry_error
    geometry_error := fun q u hu => by
      rw [error (index q)]
      exact S.family.geometry_error_bound (index q) u
        ((S.family.test (index q)).cut_lt_of_commonStart_lt
          ((le_max_left _ _).trans_lt ((narrowCommon (index q)).symm.trans_lt hu))).le
    ordinaryCompact := compact
    ordinary_compact := hcompact
    coefficient_room := coefficient
    ordinary_range := ?_ }
  · intro q sign j z hz hu hnz
    rw [(I (index q)).source_cost sign j]
    apply costs (index q) sign j z ((I (index q)).narrowing.coupled_subset sign hz.1.1)
    · rw [paths (index q)]
      exact ready q z.re hu
    · intro hzero
      apply hnz
      rw [(I (index q)).source_value sign j z, hzero, zero_mul]
  · intro q sign z hz _
    exact (probe_coupled_domain_im_bound (I (index q)).narrowing.geometry sign p hz.1.1).trans
      (pow_le_pow_left₀ (I (index q)).narrowing.geometry.constant_positive.le (geometryBound (index q)) 2)
  · intro q sign z hz hu
    apply probe_terminal_inner_ordinary_range (I (index q)) (left_after q) ?_ sign hz hu
    simpa only [request (index q)] using room

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
