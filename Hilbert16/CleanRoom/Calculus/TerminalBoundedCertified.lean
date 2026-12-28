import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedPoints
import Hilbert16.CleanRoom.Calculus.TerminalBoundedWindows
import Hilbert16.CleanRoom.Calculus.TerminalLocalLimits
/-! # Terminal comparison for a family carried by bounded certified strips -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}

/-- A terminal family on the same paths as the bounded certified strips
can read their derivative bounds on the short intervals about the
terminal anchors.
Source: `03-separation.tex:1168–1209,1335–1392`. -/
theorem terminalLocalLimits_of_boundedTestStrips (T : ControlledTerminalFamily V p ell a last)
    (B : TerminalCauchyWindows T) (t : Space n) (room : (fun l => (t l : ℂ)) ∈ T.ordinaryCompact)
    (anchorLimit : Tendsto (fun q => (T.isolated q).next.test.ordinary.value (T.anchor q : ℂ))
      atTop (𝓝 (fun l => (t l : ℂ))))
    {R : PacketRequest m n k b} (test : ℕ → PacketTest F n b R)
    (strip : BoundedTestStrips test)
    (same : ∀ q, SamePacketPath (test q) (T.isolated q).next.test)
    (behind : ∀ q, (test q).workingAnchor - R.backstep ≤ T.anchor q - T.backstep) :
    TerminalLocalOrdinaryWindow T t ∧ TerminalWindowLimits T t := by
  obtain ⟨width, M, width0, M0, atStrip⟩ := strip
  have bounded : ∀ᶠ q in atTop, ∀ z : ℂ, T.anchor q - T.backstep ≤ z.re → |z.im| < width →
      DifferentiableAt ℂ (T.isolated q).next.test.ordinary.value z ∧
        ‖deriv (T.isolated q).next.test.ordinary.value z‖ ≤ M := by
    filter_upwards with q z past thin
    obtain ⟨domain, bound⟩ := atStrip q z ((behind q).trans past) thin
    rw [← (same q).2.2.2.2.2]
    exact ⟨((test q).ordinary.holomorphic z domain).differentiableAt, bound⟩
  have window := terminalLocalOrdinaryWindow_of_boundedStrip T t room anchorLimit width0 M0 bounded
  exact ⟨window, terminalLocal_window_limits T B t window⟩

#print axioms terminalLocalLimits_of_boundedTestStrips

end Hilbert16.CleanRoom
