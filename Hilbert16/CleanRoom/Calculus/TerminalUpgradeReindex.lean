import Hilbert16.CleanRoom.Calculus.TerminalPrefixReindex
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

end Hilbert16.CleanRoom
