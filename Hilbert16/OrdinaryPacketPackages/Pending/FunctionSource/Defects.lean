import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.SourceDefects
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SourceDefects
import Hilbert16.PacketCalculus.CoveredSourceDomain
/-! # Vanishing source defects of ordinary function raws -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every raw prefix is holomorphic on its cut domain. -/
theorem Input.raw_analytic (A : Input n b) (P : RealPacketField Tag F n b)
    (sign : Bool) (α : PacketLabel m) (r : (A.raw P sign α).Representative) :
    AnalyticOnNhd ℂ ((A.raw P sign α).value r) ((A.raw P sign α).domain r) := by
  classical
  change AnalyticOnNhd ℂ
    (fun x : ComplexSpace (n + k) => if α.2 = 0 then A.liftedValue k x else 0) _
  by_cases hα : α.2 = 0
  · simp only [if_pos hα]
    exact A.liftedValue_analytic.mono inter_subset_right
  · simp only [if_neg hα]
    exact analyticOnNhd_const

/-- Every requested main raw has the empty source decomposition on its
covered region. Use the actual open domain for the path derivative.
Source: 03-separation.tex:91–147,174–205 and 04-calculus.tex:101–127,407–415. -/
theorem Input.raw_sourceDecomposition (A : Input n b) (P : RealPacketField Tag F n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (A.core P) T) (sign : Bool) (j : Fin m)
    (s : Bool) (α : PacketLabel m)
    (hreq : RequestedSourceObject R sign j (.raw s α : PacketAtom (A.core P)))
    (word : List (ComplexDerivativeSlot (n + k))) (dir : DefectDirection (n + k))
    (H : RateThreshold m)
    (cover : ∀ z, T.InWindow H z.re → T.CoverAt E.domain E.backgroundRawDomain z) :
    ∃ D : SourceDecomposition E sign j (.raw s α) word dir H, D.count = 0 := by
  obtain ⟨opened, within⟩ := requestedSource_open_domain E hreq cover
  refine ⟨sourceDecompositionOfZeroOn E sign j (.raw s α) word dir H within ?_, rfl⟩
  intro z hz
  exact Hilbert16.TerminalAtlas.InitialChartData.holomorphicLifted_defect_zero (E.raw s α)
    (A.raw_analytic P s α) _ ((T.geometry.room sign j).isOpen_domain.inter opened)
    inter_subset_right
    (fun w hw => Hilbert16.TerminalAtlas.InitialChartData.band_input_analytic T sign j w hw.1)
    word dir ⟨hz.1.1.1, within hz⟩

end Hilbert16.OrdinaryPacketPackages.FunctionSource
