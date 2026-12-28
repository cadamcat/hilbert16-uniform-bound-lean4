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
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Domains
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.ZeroTargets.Pending.TerminalInputsBasic
import Hilbert16.ZeroTargets.Pending.TerminalSourceExists
import Hilbert16.ZeroTargets.TerminalSourceInputs
/-!
# The covering fields of the terminal source

The terminal domains are open, the normalizer is holomorphic on the path domain, the normalized
value is C¹, and past the left edge the far threshold is ready and the real ray and the good contour
of the last band lie in the terminal domain (or its closure).
Source: 03-separation.tex:435–500,1065–1147,1226–1238.
-/

noncomputable section

namespace Hilbert16.ZeroTargets

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

namespace TerminalSourceInputs

variable {p : Fin m} {ell : Space m} {G : SelectedCoupledPrefix V p ell} {a : ℝ}
  {last : p.val + 1 = m}

/-- The covering fields of the terminal source built from the inputs.
Source: 03-separation.tex:435–500,1065–1147,1226–1238. -/
theorem covering (I : TerminalSourceInputs G a last) :
    (∀ sign, IsOpen (terminalCoupledDomain I.windowNarrowing.geometry sign p)) ∧
    AnalyticOnNhd ℂ I.normalizer G.test.path.domain ∧
    (∀ sign, ContDiffOn ℝ 1 (I.value sign) (terminalCoupledDomain I.windowNarrowing.geometry sign p)) ∧
    G.test.path.start < I.fieldLeft ∧
    (∀ u, I.fieldLeft ≤ u → G.control.far.threshold.Ready G.test.path u) ∧
    (∀ sign (u : ℝ), I.fieldLeft < u →
      (u : ℂ) ∈ terminalCoupledDomain I.windowNarrowing.geometry sign p) ∧
    (∀ sign u, I.fieldLeft < u →
      atHeight sign u ((I.windowNarrowing.geometry.room sign p).good u) ∈
        closure (terminalCoupledDomain I.windowNarrowing.geometry sign p)) := by
  have hnormalizer : AnalyticOnNhd ℂ I.normalizer G.test.path.domain := by
    show AnalyticOnNhd ℂ
      (fun z => Complex.exp ((a : ℂ) * Complex.exp (G.test.path.freeLog z I.lastFree)))
      G.test.path.domain
    exact terminalNormalizer_analytic (P := G.test.path) I.lastFree a
  have hl := I.left_le_leftEdge.trans I.leftEdge_le_fieldLeft
  refine ⟨?_, hnormalizer, ?_, I.start_lt_leftEdge.trans_le I.leftEdge_le_fieldLeft,
    fun u hu => I.left_ready u (hl.trans hu), ?_, ?_⟩
  · intro sign
    rw [I.windowDomain]
    exact (isOpen_terminalCoupledDomain_narrowing G.test.geometry p last sign
      (G.control.domains_open () sign)).inter (isOpen_lt continuous_const Complex.continuous_re)
  · intro sign z hz
    have hu : I.fieldLeft < z.re := ((I.windowDomain sign).subset hz).2
    exact (Hilbert16.PackageProofs.TerminalIsolation.normalized_coupled_smooth G.coupled ()
      sign I.lastFree a z (I.windowNarrowing.coupled_subset sign hz.1)
        (I.inWindow_of_leftEdge (I.leftEdge_le_fieldLeft.trans hu.le))).contDiffWithinAt
  · intro sign u hu
    exact Hilbert16.PackageProofs.TerminalIsolation.terminal_ray_mem_inner
      I.windowNarrowing.geometry sign p hu
  · intro sign u hu
    exact subset_closure (Hilbert16.PackageProofs.TerminalIsolation.goodContour_mem_terminalDomain
      I.windowNarrowing.geometry sign p hu)

end TerminalSourceInputs

end Hilbert16.ZeroTargets
