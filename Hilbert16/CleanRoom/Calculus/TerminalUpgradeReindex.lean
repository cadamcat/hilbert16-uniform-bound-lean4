import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.TerminalPrefixReindex
import Hilbert16.Separation.UniformFamilies
/-! # Earlier-child upgrades on a cofinal set of the same histories

The analytic estimate of an earlier child reads the exact history, its
evaluation and the threshold of the parent bounds. It can therefore
follow an exact cofinal restriction of the parent coupling.
Source: `03-separation.tex:91–112,1065–1092,1211–1287,1335–1392`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m} {c : ℝ}

/-- The earlier-child data attach to the same history and bounds threshold. -/
def EarlierChildUpgrade.onSameHistory {A B : SelectedCoupledPrefix D.pathSupply p ell}
    (U : EarlierChildUpgrade A c) (history : A.history = B.history)
    (bounds : A.coupled.bounds.threshold = B.coupled.bounds.threshold) :
    EarlierChildUpgrade B c := by
  rcases A with ⟨h, G, Q, joins⟩
  rcases B with ⟨h', G', Q', joins'⟩
  dsimp only at history
  subst h'
  let far : CoupledFarThreshold G' := {
    threshold := U.far.threshold
    expressions := U.far.expressions
    packet_ready := fun i u ready => bounds ▸ U.far.packet_ready i u ready }
  exact {
    zero := U.zero
    contourHistory := U.contourHistory
    contour_path := U.contour_path
    contour_order := U.contour_order
    contourLevel := U.contourLevel
    contour_level := U.contour_level
    selected := U.selected
    domain := U.domain
    raw := U.raw
    lift := U.lift
    constant := U.constant
    constant_positive := U.constant_positive
    precision := U.precision
    precision_positive := U.precision_positive
    far := far
    selected_ready := U.selected_ready
    covers_fringe := U.covers_fringe
    bound := U.bound }

private theorem onSameHistory_fields {A B : SelectedCoupledPrefix D.pathSupply p ell}
    (U : EarlierChildUpgrade A c) (history : A.history = B.history)
    (bounds : A.coupled.bounds.threshold = B.coupled.bounds.threshold) :
    let V := EarlierChildUpgrade.onSameHistory U history bounds
    V.constant = U.constant ∧ V.precision = U.precision ∧
    V.far.threshold = U.far.threshold ∧ V.contourHistory = U.contourHistory ∧
    HEq V.selected U.selected := by
  rcases A with ⟨h, G, Q, joins⟩
  rcases B with ⟨h', G', Q', joins'⟩
  dsimp only at history
  subst h'
  exact ⟨rfl, rfl, rfl, rfl, HEq.rfl⟩

private theorem onSameHistory_selected_geometry {A B : SelectedCoupledPrefix D.pathSupply p ell}
    (U : EarlierChildUpgrade A c) (history : A.history = B.history)
    (bounds : A.coupled.bounds.threshold = B.coupled.bounds.threshold)
    (geometry : ∀ {H : D.pathSupply.History} {l : Fin m},
      AngularNarrowing ((D.pathSupply.state H).family.test ()).geometry l → Prop)
    (prop : geometry U.selected) :
    geometry (EarlierChildUpgrade.onSameHistory U history bounds).selected := by
  rcases A with ⟨h, G, Q, joins⟩
  rcases B with ⟨h', G', Q', joins'⟩
  dsimp only at history
  subst h'
  exact prop

/-- An upgraded child retains its rate, contours and threshold under a
cofinal restriction of its original histories. -/
theorem UniformChildUpgrade.exists_on_cofinal {A B : UniformPrefixFamily D p ell}
    (U : UniformChildUpgrade A c) (index : ℕ → ℕ)
    (paths : ∀ q, (B.source.family.test q).path = (A.source.family.test (index q)).path)
    (gate : ∀ e ∈ A.source.family.threshold.comparisons, e ∈ B.source.family.threshold.comparisons)
    (history : ∀ q, (A.member (index q)).history = (B.member q).history)
    (bounds : B.coupling.coupled.bounds.threshold = A.coupling.coupled.bounds.threshold) :
    ∃ V : UniformChildUpgrade B c, V.precision = U.precision ∧ V.epsilon = U.epsilon ∧ V.far = U.far := by
  have th q : (A.member (index q)).coupled.bounds.threshold = (B.member q).coupled.bounds.threshold :=
    (A.coupling.threshold (index q)).trans (bounds.symm.trans (B.coupling.threshold q).symm)
  let each q := EarlierChildUpgrade.onSameHistory (U.upgrade (index q)) (history q) (th q)
  have old q := onSameHistory_fields (U.upgrade (index q)) (history q) (th q)
  have geo q (P : ∀ {H : D.pathSupply.History} {l : Fin m},
      AngularNarrowing ((D.pathSupply.state H).family.test ()).geometry l → Prop)
      (h : P (U.upgrade (index q)).selected) : P (each q).selected :=
    onSameHistory_selected_geometry (U.upgrade (index q)) (history q) (th q) P h
  refine ⟨{
    upgrade := each
    constant := U.constant
    constant_bound := fun q => (old q).1.trans_le (U.constant_bound (index q))
    precision := U.precision
    precision_positive := U.precision_positive
    precision_bound := fun q => (U.precision_bound (index q)).trans_eq (old q).2.1.symm
    epsilon := U.epsilon
    epsilon_positive := U.epsilon_positive
    epsilon_bound := fun q => geo q (fun N => U.epsilon ≤ N.geometry.epsilon p) (U.epsilon_bound (index q))
    epsilon_inner := fun q j below => geo q (fun N => U.epsilon ≤ N.geometry.epsilon j) (U.epsilon_inner (index q) j below)
    far := U.far
    far_gate := fun e used => by
      obtain ⟨t, mem, eq⟩ := U.far_gate e used
      exact ⟨t, gate t mem, eq⟩
    far_ready := fun q u ready => by
      change (each q).far.threshold.Ready (B.member q).test.path u
      rw [(old q).2.2.1]
      have readyA : U.far.Ready (A.source.family.test (index q)).path u := (paths q) ▸ ready
      have samePath : (B.member q).test.path = (A.member (index q)).test.path :=
        congrArg (fun h => ((D.pathSupply.state h).family.test ()).path) (history q).symm
      rw [samePath]
      exact U.far_ready (index q) u readyA
    contourRequest := U.contourRequest
    contour := U.contour.reindex index
    contour_request := fun q => by
      change (D.pathSupply.state (each q).contourHistory).request = U.contourRequest
      rw [(old q).2.2.2.1]
      exact U.contour_request (index q)
    contour_test := fun q => by
      change HEq ((D.pathSupply.state (each q).contourHistory).family.test ()) (U.contour.test (index q))
      rw [(old q).2.2.2.1]
      exact U.contour_test (index q)
    selectedError := U.selectedError
    selected_error := fun q u => geo q (fun N => N.geometry.commonStart < u → N.geometry.error.value u ≤ U.selectedError.value u)
      (U.selected_error (index q) u)
    selectedBound := U.selectedBound
    selected_bound := fun q => geo q (fun N => N.geometry.constant ≤ U.selectedBound) (U.selected_bound (index q))
    selected_weight := fun q => geo q (fun N => N.geometry.sideWeight ≤ U.selectedBound) (U.selected_weight (index q))
    selectedPolylog := U.selectedPolylog
    selected_polylog := fun q => geo q (fun N => N.geometry.polylogPower ≤ U.selectedPolylog) (U.selected_polylog (index q))
    selectedBuffer := U.selectedBuffer
    selected_buffer := fun q => geo q (fun N => N.geometry.bufferPower ≤ U.selectedBuffer) (U.selected_buffer (index q)) },
    rfl, rfl, rfl⟩

#print axioms UniformChildUpgrade.exists_on_cofinal

end Hilbert16.CleanRoom
