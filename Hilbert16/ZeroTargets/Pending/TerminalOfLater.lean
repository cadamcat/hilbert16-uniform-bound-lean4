import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ZeroTargets.TerminalIsolation
/-!
Zero subtrees: terminal isolation from the source data of a later prefix.
Source: 03-separation.tex:106–112,1065–1147.
-/

noncomputable section

namespace Hilbert16.ZeroTargets

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- Past a finite start every point of the real ray is in the working window of a
selected coupling. -/
private theorem coupled_window_start {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) :
    ∃ L : ℝ, ∀ u, L ≤ u → G.test.InWindow G.coupled.bounds.threshold u := by
  obtain ⟨s, _, hs⟩ := CoupledQuantitativeControl.forward_ready_of_finite
    G.family G.control.far.threshold G.control.far.expressions
  exact ⟨max (G.test.geometry.commonStart + s) (G.test.workingAnchor - G.request.backstep),
    fun u hu => ⟨(le_max_right _ _).trans hu,
      G.control.far.packet_ready () u (hs () u ((le_max_left _ _).trans hu))⟩⟩

theorem terminalIsolation_of_later {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (last : p.val + 1 = m)
    (earlier : EarlierTerminalZero G a) (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension G.request R') (words : HeldDemandsKept G.request R')
    (next : SelectedCoupledPrefix V p ell)
    (hnext : next.history = V.next G.history R' hr words)
    (src : TerminalIsolationSource next a last earlier)
    (hreal : ∀ sign (u : ℝ), (u : ℂ) ∈ coupledDomain G.test.geometry sign p →
      (u : ℂ) ∈ coupledDomain next.test.geometry sign p →
      G.test.InWindow G.coupled.bounds.threshold u →
      next.test.InWindow next.coupled.bounds.threshold u →
      (next.coupled.packet () sign).value u = (G.coupled.packet () sign).value u) :
    Nonempty (TerminalIsolation G a last earlier) := by
  obtain ⟨LG, hLG⟩ := coupled_window_start G
  obtain ⟨LN, hLN⟩ := coupled_window_start next
  refine ⟨{
    next := next
    extension := ?_
    same_path := ?_
    anchor := ?_
    lifts := ?_
    joins := ?_
    lastFree := src.lastFree
    last_free := src.last_free
    narrowing := src.narrowing
    domain_open := src.domain_open
    normalizer := src.normalizer
    normalizer_formula := src.normalizer_formula
    normalizer_holomorphic := src.normalizer_holomorphic
    value := src.value
    value_formula := src.value_formula
    smooth := src.smooth
    overlap := terminalOverlap_of_control next.control () src.narrowing
      src.normalizer src.value src.value_formula
    far := next.control.far
    left := max src.left (max LG LN)
    left_after_start := src.left_after_start.trans_le (le_max_left _ _)
    ready_forward := fun u hu => src.ready_forward u ((le_max_left _ _).trans hu)
    value_preserved := ?_
    ray_covered := fun sign u hu => src.ray_covered sign u ((le_max_left _ _).trans_lt hu)
    boundary_covered := fun sign u hu =>
      src.boundary_covered sign u ((le_max_left _ _).trans_lt hu)
    coefficient_room := src.coefficient_room
    earlier_room := src.earlier_room
    constant := src.constant
    constant_positive := src.constant_positive
    precision := src.precision
    precision_positive := src.precision_positive
    bounded := fun sign z hz hl => src.bounded sign z hz ((le_max_left _ _).trans_lt hl)
    evaluation := src.evaluation
    isolation := fun sign word hw z hz hl =>
      src.isolation sign word hw z hz ((le_max_left _ _).trans_lt hl)
    boundary_error := fun sign u hu => src.boundary_error sign u ((le_max_left _ _).trans_lt hu)
    source := src.source
    source_value := src.source_value
    source_mechanism := src.source_mechanism
    source_cost := src.source_cost
    source_precision := src.source_precision
    source_prefactor := src.source_prefactor
    exact_defect := fun sign z hz hl => src.exact_defect sign z hz ((le_max_left _ _).trans_lt hl)
  }⟩
  · change LaterRequestExtension (V.state G.history).request (V.state next.history).request
    rw [hnext]
    exact V.compatible G.history R' hr words
  · change SamePacketPath ((V.state G.history).family.test ())
      ((V.state next.history).family.test ())
    rw [hnext]
    exact V.same_path G.history R' hr words
  · change ((V.state G.history).family.test ()).workingAnchor ≤
      ((V.state next.history).family.test ()).workingAnchor
    rw [hnext]
    exact V.anchor G.history R' hr words
  · change ((V.state next.history).evaluation ()).lift =
      ((V.state G.history).evaluation ()).lift
    rw [hnext]
    exact V.lifts G.history R' hr words
  · intro sign j hj
    change ((V.state next.history).family.test ()).geometry.epsilon j =
        ((V.state G.history).family.test ()).geometry.epsilon j ∧
      (∀ u, (((V.state next.history).family.test ()).geometry.room sign j).start < u →
        (((V.state G.history).family.test ()).geometry.room sign j).start < u →
          (((V.state next.history).family.test ()).geometry.room sign j).good u =
            (((V.state G.history).family.test ()).geometry.room sign j).good u)
    rw [hnext]
    exact V.joins G.history R' hr words sign j (G.control.retained_joins j hj)
  · intro sign u hu hG
    have hw : max LG LN ≤ u := (le_max_right _ _).trans hu.le
    exact hreal sign u hG
      (src.narrowing.coupled_subset sign (src.ray_covered sign u ((le_max_left _ _).trans_lt hu)).1)
      (hLG u ((le_max_left _ _).trans hw)) (hLN u ((le_max_right _ _).trans hw))

end Hilbert16.ZeroTargets
