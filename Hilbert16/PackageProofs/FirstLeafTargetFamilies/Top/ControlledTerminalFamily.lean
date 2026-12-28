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
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalFamilyGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalGoodSideClosure
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalSourceCost
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalStrip
import Hilbert16.PackageProofs.TerminalIsolation.FamilyCut
import Hilbert16.Retest.FormalArray
/-!
# A controlled terminal family on the same receding targets

The existing records are restricted to one late tail. Their constants,
supported costs, angular controls and closed ordinary ranges are retained,
with comparison columns three units behind the original target centers.
Source: 03-separation.tex:1128–1166,1335–1427.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}
  {p : Fin m} {ell : Space m}

/-- Form a controlled family from the prescribed records, without a new
selection of members, terminal sources or target centers. -/
def leaf_controlled_terminal_family
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    {G : CoupledFamily S.family S.evaluation p ell} (P : SelectedCoupledFamily D.pathSupply G)
    (parent : ℕ → SelectedCoupledPrefix D.pathSupply p ell) (a : ℝ) (last : p.val + 1 = m)
    (earlier : ∀ q, EarlierTerminalZero (parent q) a)
    (I : ∀ q, TerminalIsolation (parent q) a last (earlier q))
    (next : ∀ q, (I q).next = P.selected q)
    (narrow : ∀ q, HEq (I q).narrowing
      (terminalCut (P.selected q).test.geometry p last (I q).left))
    (Env : ∀ q, CoupledSourceEnvelope (P.selected q).coupled)
    (cost : ℝ) (cost_positive : 0 < cost) (H : RateThreshold m)
    (env_cost : ∀ q, (Env q).costConstant = cost)
    (env_threshold : ∀ q, (Env q).far.threshold = H)
    (constant precision : ℝ) (constant_positive : 0 < constant) (precision_positive : 0 < precision)
    (constant_eq : ∀ q, (I q).constant = constant) (precision_eq : ∀ q, (I q).precision = precision)
    (count : ℕ) (counts : ∀ q sign, ((P.selected q).coupled.packet () sign).sourceCount ≤ count)
    (compact : Set (ComplexSpace n)) (compact_isCompact : IsCompact compact)
    (coefficient : ∀ sign, compact ⊆ (C.coefficient sign (Function.update ell p a)).domain)
    (room : R.ordinary.larger ⊆ compact)
    (center : ℕ → ℝ) (N : ℕ) (far : Tendsto (fun q => center (q + N)) atTop atTop)
    (windows : ∀ q, (I (q + N)).left < center (q + N) - 3 ∧
      ∀ u, center (q + N) - 3 < u → H.Ready (I (q + N)).next.test.path u) :
    ControlledTerminalFamily D.pathSupply p ell a last := by
  let geometry := leaf_terminal_family_geometry S P parent a last earlier I next narrow
  choose envelopes envelope_cost envelope_threshold using fun q =>
    leaf_source_envelope_congr (next q).symm (Env q)
  refine {
    selected := fun q => parent (q + N)
    earlier := fun q => earlier (q + N)
    isolated := fun q => I (q + N)
    anchor := fun q => center (q + N)
    anchors_far := far
    left := fun q => center (q + N) - 3
    left_after := fun q => (windows q).1
    backstep := 3
    backstep_positive := by norm_num
    left_backstep := fun _ => le_rfl
    window_room := by intro q; linarith
    bound := max constant (max S.family.commonBound S.controls.sideWeight)
    bound_positive := constant_positive.trans_le (le_max_left _ _)
    constant_bound := fun q => (constant_eq (q + N)).le.trans (le_max_left _ _)
    precision := precision
    precision_positive := precision_positive
    precision_bound := fun q => (precision_eq (q + N)).ge
    sourceCount := count
    source_count := by intro q sign; rw [next]; exact counts (q + N) sign
    costExponent := cost
    costExponent_positive := cost_positive
    cost_growth := ?_
    stripHeight := S.family.commonBound ^ 2
    stripHeight_positive := sq_pos_of_pos S.family.commonBound_positive
    strip := ?_
    geometry_bound := fun q => (geometry (q + N)).1.trans ((le_max_left _ _).trans (le_max_right _ _))
    polylogPower := S.controls.polylogPower
    polylog_bound := fun q => (geometry (q + N)).2.2.1
    bufferPower := S.controls.bufferPower
    buffer_bound := fun q => (geometry (q + N)).2.2.2.1
    side_weight_bound := fun q => (geometry (q + N)).2.1.trans ((le_max_right _ _).trans (le_max_right _ _))
    epsilon := S.controls.epsilon
    epsilon_positive := S.controls.epsilon_positive
    epsilon_fixed := fun q => (geometry (q + N)).2.2.2.2.1
    geometryError := S.family.geometry_error
    geometry_error := fun q u hu => (geometry (q + N)).2.2.2.2.2 u hu
    ordinaryCompact := compact
    ordinary_compact := compact_isCompact
    coefficient_room := coefficient
    ordinary_range := ?_ }
  · intro q sign j z hz hleft hne
    have hready : (envelopes (q + N)).far.threshold.Ready (I (q + N)).next.test.path z.re := by
      rw [envelope_threshold, env_threshold]
      exact (windows q).2 z.re hleft
    have hcost := leaf_terminal_source_cost (I (q + N)) (envelopes (q + N)) sign j z hz hready hne
    simpa only [envelope_cost, env_cost] using hcost
  · intro q sign z hz _
    exact (leaf_coupled_domain_im_bound _ sign p hz.1.1).trans
      (pow_le_pow_left₀ (I (q + N)).narrowing.geometry.constant_positive.le (geometry (q + N)).1 2)
  · intro q sign z hz hleft
    have hrange := leaf_terminal_closed_ordinary_range (I (q + N)) sign hz ((windows q).1.trans hleft)
    rw [next, P.request] at hrange
    rw [next]
    exact room hrange

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
