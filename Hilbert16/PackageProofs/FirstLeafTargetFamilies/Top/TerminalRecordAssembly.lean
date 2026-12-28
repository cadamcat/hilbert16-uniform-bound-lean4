import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.BoundaryContour
import Hilbert16.PackageProofs.TerminalIsolation.FamilyCut
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Domains
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Geometry
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.PackageProofs.TerminalIsolation.PreparedData
import Hilbert16.PackageProofs.TerminalIsolation.RealValues
import Hilbert16.Retest.FormalArray
/-!
# Terminal isolation on a prescribed final prefix

The actual normalized values, supported sources and isolation estimates
assemble the final record with the prescribed next coupling. The same path
and lifts preserve the old real value independently of the seams.
Source: 03-separation.tex:1065–1166,1226–1238,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m}

/-- The final record keeps the supplied prefix, constants and left edge. -/
theorem leaf_terminal_isolation_on_prefix
    (G next : SelectedCoupledPrefix V p ell) (a : ℝ) (last : p.val + 1 = m)
    (earlier : EarlierTerminalZero G a)
    (extension : LaterRequestExtension G.request next.request)
    (same : SamePacketPath G.test next.test)
    (anchor : G.test.workingAnchor ≤ next.test.workingAnchor)
    (lifts : (next.evaluation ()).lift = (G.evaluation ()).lift)
    (joins : ∀ sign j, j < p → next.test.geometry.epsilon j = G.test.geometry.epsilon j ∧
      ∀ u, (next.test.geometry.room sign j).start < u → (G.test.geometry.room sign j).start < u →
        (next.test.geometry.room sign j).good u = (G.test.geometry.room sign j).good u)
    (lf : Fin k) (hlf : F.freeNode lf = p)
    (far : CoupledFarThreshold next.coupled) (K c left : ℝ)
    (hK : 0 < K) (hc : 0 < c) (hleft : next.test.geometry.commonStart < left)
    (ready : ∀ u, left ≤ u → far.threshold.Ready next.test.path u)
    (hstart : next.test.workingAnchor - next.request.backstep ≤ left)
    (hreal : ∀ sign (u : ℝ), left < u →
      (u : ℂ) ∈ coupledDomain next.test.geometry sign p →
      next.test.InWindow next.coupled.bounds.threshold u →
      (next.coupled.packet () sign).value u = (G.coupled.packet () sign).value u)
    (room : ∀ sign, next.request.ordinary.larger ⊆
      (C.coefficient sign (Function.update ell p a)).domain)
    (zero : ∀ t ∈ earlierChildSet C p ell a, ∀ sign z, z ∈ next.request.ordinary.larger →
      (C.coefficient sign (Function.update ell p t)).value z = 0)
    (evaluation : ∀ sign, FormulaEvaluation (next.evaluation ()) (childIsolationFormula C sign p ell a)
      {z ∈ ((terminalNarrowing next.test.geometry p last).geometry.room sign p).collar | left < z.re})
    (isolation : ∀ sign word, word ∈ next.request.derivatives → ∀ z,
      z ∈ ((terminalNarrowing next.test.geometry p last).geometry.room sign p).collar → left < z.re →
      ‖(evaluation sign).jet word z‖ ≤ K * Real.exp (-c * next.test.path.joinCost p z.re))
    (boundary : ∀ sign u, left < u →
      let z := atHeight sign u (((terminalNarrowing next.test.geometry p last).geometry.room sign p).good u)
      ‖(next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z -
        (C.coefficient sign (Function.update ell p a)).value (next.test.ordinary.value z)‖ ≤
          K * Real.exp (-c * next.test.path.joinCost p u))
    (bounded : ∀ sign z,
      z ∈ terminalCoupledDomain (terminalNarrowing next.test.geometry p last).geometry sign p →
      left < z.re → ‖(next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z‖ ≤ K)
    (source : ∀ sign j, PacketSource (next.evaluation ()) sign
      ((next.coupled.packet () sign).sourceBand j) far.threshold)
    (source_value : ∀ sign j z, (source sign j).value z =
      ((next.coupled.packet () sign).source j).value z * terminalNormalizer next.test.path lf a z)
    (source_mechanism : ∀ sign j, (source sign j).mechanism = ((next.coupled.packet () sign).source j).mechanism)
    (source_cost : ∀ sign j, (source sign j).cost = ((next.coupled.packet () sign).source j).cost)
    (source_precision : ∀ sign j, c ≤ (source sign j).precision)
    (source_prefactor : ∀ sign j, (source sign j).prefactor ≤ K)
    (defect : ∀ sign z, z ∈ coupledDomain next.test.geometry sign p → left < z.re →
      fderiv ℝ (fun w => (next.coupled.packet () sign).value w * terminalNormalizer next.test.path lf a w)
        z Complex.I - Complex.I *
          fderiv ℝ (fun w => (next.coupled.packet () sign).value w * terminalNormalizer next.test.path lf a w) z 1 =
            ∑ j, (source sign j).value z) :
    ∃ I : TerminalIsolation G a last earlier,
      I.next = next ∧ I.constant = K ∧ I.precision = c ∧ I.left = left ∧
      I.lastFree = lf ∧ I.far.threshold = far.threshold ∧ HEq I.source source ∧
      HEq I.narrowing (terminalCut next.test.geometry p last I.left) := by
  let N := terminalNarrowing next.test.geometry p last
  let T := terminalCut next.test.geometry p last left
  have ht : T.geometry.commonStart = left := max_eq_right hleft.le
  have hcut (sign : Bool) : terminalCoupledDomain T.geometry sign p =
      terminalCoupledDomain N.geometry sign p ∩ {z | left < z.re} := by
    have h := terminalTail_domain N (max next.test.geometry.commonStart left)
      (le_max_left _ _) sign
    exact h.trans (by rw [max_eq_right hleft.le]; rfl)
  have hcollar (sign : Bool) {z : ℂ} (hz : z ∈ (T.geometry.room sign p).collar) :
      z ∈ (N.geometry.room sign p).collar ∧ left < z.re := by
    have h := terminalTail_collar N (max next.test.geometry.commonStart left)
      (le_max_left _ _) sign hz
    exact ⟨h.1, (le_max_right _ _).trans_lt h.2⟩
  have hw (u : ℝ) (hu : left < u) : next.test.InWindow next.coupled.bounds.threshold u :=
    ⟨hstart.trans hu.le, far.packet_ready () u (ready u hu.le)⟩
  let normalizer := terminalNormalizer next.test.path lf a
  let value := fun sign z => (next.coupled.packet () sign).value z * normalizer z
  let I : TerminalIsolation G a last earlier := {
    next := next
    extension := extension
    same_path := same
    anchor := anchor
    lifts := lifts
    joins := joins
    lastFree := lf
    last_free := hlf
    narrowing := T
    domain_open := fun sign => by
      rw [hcut]
      exact (isOpen_terminalCoupledDomain_narrowing next.test.geometry p last sign
        (next.control.domains_open () sign)).inter (isOpen_lt continuous_const Complex.continuous_re)
    normalizer := normalizer
    normalizer_formula := fun _ => rfl
    normalizer_holomorphic := terminalNormalizer_analytic lf a
    value := value
    value_formula := fun _ _ => rfl
    smooth := fun sign z hz =>
      (normalized_coupled_smooth next.coupled () sign lf a z
        (T.coupled_subset sign hz.1) (hw _ ((hcut sign).subset hz).2)).contDiffWithinAt
    overlap := fun z hz => normalized_coupled_overlap next.coupled next.control () lf a
      ⟨T.coupled_subset true hz.1.1, T.coupled_subset false hz.2.1⟩
    far := far
    left := left
    left_after_start := next.test.geometry.path_start.trans_lt hleft
    ready_forward := ready
    value_preserved := fun sign u hu _ => hreal sign u hu
      (N.coupled_subset sign (terminal_ray_mem_inner N.geometry sign p (hleft.trans hu)).1)
      (hw _ hu)
    ray_covered := fun sign u hu => terminal_ray_mem_inner T.geometry sign p (ht.trans_lt hu)
    boundary_covered := fun sign u hu => subset_closure
      (goodContour_mem_terminalDomain T.geometry sign p (ht.trans_lt hu))
    coefficient_room := room
    earlier_room := zero
    constant := K
    constant_positive := hK
    precision := c
    precision_positive := hc
    bounded := fun sign z hz => bounded sign z ((hcut sign).subset hz).1
    evaluation := fun sign => (evaluation sign).restrict fun _ hz => hcollar sign hz
    isolation := fun sign word hw z hz => isolation sign word hw z (hcollar sign hz).1
    boundary_error := boundary
    source := source
    source_value := source_value
    source_mechanism := source_mechanism
    source_cost := source_cost
    source_precision := source_precision
    source_prefactor := source_prefactor
    exact_defect := fun sign z hz hu => defect sign z (T.coupled_subset sign hz.1) hu }
  exact ⟨I, rfl, rfl, rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
