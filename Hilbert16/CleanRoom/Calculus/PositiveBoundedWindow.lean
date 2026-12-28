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
import Hilbert16.CleanRoom.Calculus.PositiveInsideWindow
import Hilbert16.CleanRoom.Calculus.PositiveTerminalShift
import Hilbert16.CleanRoom.Calculus.TerminalBoundedCertified
import Hilbert16.Separation.Pending.ConvergentRealSubsequence
import Hilbert16.Separation.Pending.TerminalCauchyWindowsExist
import Hilbert16.Separation.TerminalComparisonPackage
/-! # Local ordinary windows at terminal columns with bounded jets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Topology Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
  {T : ControlledTerminalFamily V p ell a last}

/-- The terminal tests share the ordinary functions of tests bounded on a strip through the terminal backstep. -/
def BoundedWindowCarried (T : ControlledTerminalFamily V p ell a last) : Prop :=
  ∃ (R : PacketRequest m n k b) (test : ℕ → PacketTest F n b R),
    BoundedTestStrips test ∧
    (∀ q, SamePacketPath (test q) (T.isolated q).next.test) ∧
    (∀ q, (test q).workingAnchor - R.backstep ≤ T.anchor q - T.backstep)

/-- A reindexing at a cofinal subsequence keeps the strip and its bound. -/
theorem BoundedWindowCarried.reindex (h : BoundedWindowCarried T) {σ : ℕ → ℕ}
    (hσ : Tendsto σ atTop atTop) : BoundedWindowCarried (ControlledTerminalFamily.reindex T σ hσ) := by
  obtain ⟨R, test, ⟨width, M, width_pos, M_nonneg, strip⟩, same, behind⟩ := h
  exact ⟨R, fun q => test (σ q),
    ⟨width, M, width_pos, M_nonneg, fun q => strip (σ q)⟩,
    fun q => same (σ q), fun q => behind (σ q)⟩

/-- After passing to a subsequence the ordinary values at the real columns converge in the compact ordinary box.
The uniform derivative bound gives a local window at that limit for each prescribed accuracy.
Source: `03-separation.tex:1128–1209,1288–1299,1335–1392`; `04-calculus.tex:46–57`. -/
theorem BoundedWindowCarried.exists_localWindow (h : BoundedWindowCarried T) :
    ∃ (σ : ℕ → ℕ) (hσ : StrictMono σ) (t : Space n),
      TerminalLocalOrdinaryWindow (ControlledTerminalFamily.reindex T σ hσ.tendsto_atTop) t ∧
      TerminalWindowLimits (ControlledTerminalFamily.reindex T σ hσ.tendsto_atTop) t := by
  obtain ⟨R, test, strip, same, behind⟩ := h
  obtain ⟨width, M, width_pos, M_nonneg, atStrip⟩ := strip
  obtain ⟨B⟩ := exists_terminalCauchyWindows T
  let x : ℕ → Space n := fun q => (test q).ordinary.real_reference (T.anchor q)
  have anchorValue (q : ℕ) :
      (T.isolated q).next.test.ordinary.value (T.anchor q : ℂ) = fun j => (x q j : ℂ) := by
    have past : (test q).workingAnchor - R.backstep ≤ ((T.anchor q : ℝ) : ℂ).re := by
      simpa only [Complex.ofReal_re] using (behind q).trans
        (sub_le_self (T.anchor q) T.backstep_positive.le)
    have thin : |((T.anchor q : ℝ) : ℂ).im| < width := by
      simpa only [Complex.ofReal_im, abs_zero] using width_pos
    rw [← (same q).2.2.2.2.2]
    exact (test q).ordinary.real_agreement _ (atStrip q _ past thin).1
  have anchorRoom (q : ℕ) : (fun j => (x q j : ℂ)) ∈ T.ordinaryCompact := by
    rw [← anchorValue q]
    have left : T.left q < T.anchor q := by linarith [T.window_room q]
    obtain ⟨⟨sign, side⟩, past⟩ := B.ray_covered q (T.anchor q) left
    exact T.ordinary_range q sign _ (subset_closure side) past
  obtain ⟨σ, t, mono, room, limit⟩ :=
    exists_convergent_real_subsequence x T.ordinaryCompact T.ordinary_compact anchorRoom
  let T' := ControlledTerminalFamily.reindex T σ mono.tendsto_atTop
  have anchorLimit : Tendsto (fun q => (T'.isolated q).next.test.ordinary.value (T'.anchor q : ℂ))
      atTop (𝓝 (fun j => (t j : ℂ))) :=
    limit.congr fun q => (anchorValue (σ q)).symm
  obtain ⟨B'⟩ := exists_terminalCauchyWindows T'
  exact ⟨σ, mono, t, terminalLocalLimits_of_boundedTestStrips T' B' t room anchorLimit
    (fun q => test (σ q)) ⟨width, M, width_pos, M_nonneg, fun q => atStrip (σ q)⟩
    (fun q => same (σ q)) (fun q => behind (σ q))⟩

#print axioms BoundedWindowCarried.exists_localWindow

end Hilbert16.CleanRoom
