import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
/-! # Actual independent evaluations on the affine source chart -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- The independent input is continuous wherever both original source
functions are defined. Source: 04-calculus.tex:95–127. -/
theorem PacketTest.input_continuousOn {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) :
    ContinuousOn T.input (T.ordinary.domain ∩ T.path.domain) := by
  have ho := T.ordinary.holomorphic.continuousOn.mono (inter_subset_left :
    T.ordinary.domain ∩ T.path.domain ⊆ T.ordinary.domain)
  have hf := T.path.freeLog_analytic.continuousOn.mono (inter_subset_right :
    T.ordinary.domain ∩ T.path.domain ⊆ T.path.domain)
  apply continuousOn_pi.mpr
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simpa only [PacketTest.input, Fin.append_left, Function.comp_def] using
      (continuous_apply i).comp_continuousOn ho
  · intro i
    simpa only [PacketTest.input, Fin.append_right, Function.comp_def] using
      Complex.continuous_exp.comp_continuousOn ((continuous_apply i).comp_continuousOn hf)

end Hilbert16.Blueprint
