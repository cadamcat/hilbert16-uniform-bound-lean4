import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

/- Proof sketch. For `u > c`, `z ↦ E.background (f z) l` is complex analytic at `(u : ℂ)`
(`(E.background_analytic l _ (hf u hu).1).comp (hf u hu).2`), hence `ContDiffAt ℂ ⊤` and, by
`ContDiffAt.restrict_scalars ℝ`, `ContDiffAt ℝ ⊤`; compose with `Complex.ofRealCLM` (smooth) and
`Complex.reCLM` (smooth). `ContDiffAt` at every point of the open `Ioi c` gives `ContDiffOn`
(`ContDiffAt.contDiffWithinAt`). -/
/-- Real parts of chart backgrounds along an ordinary function analytic near the real
points of a forward ray are smooth on that ray. -/
theorem chartBackground_re_contDiffOn {n m k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C) {f : ℂ → ComplexSpace n} {c : ℝ}
    (hf : ∀ u : ℝ, c < u → f u ∈ E.domain ∧ AnalyticAt ℂ f u) (l : Fin m) :
    ContDiffOn ℝ ⊤ (fun u : ℝ => (E.background (f u) l).re) (Ioi c) := by
  rw [isOpen_Ioi.contDiffOn_iff]
  intro u hu
  have hbackground : AnalyticAt ℂ (fun z : ℂ => E.background (f z) l) (u : ℂ) :=
    (E.background_analytic l (f u) (hf u hu).1).comp (hf u hu).2
  have hcont : ContDiffAt ℝ ⊤ (fun z : ℂ => E.background (f z) l) (u : ℂ) :=
    hbackground.contDiffAt.restrict_scalars ℝ
  have hofReal : ContDiffAt ℝ ⊤ (fun x : ℝ => (x : ℂ)) u := by
    change ContDiffAt ℝ ⊤ (Complex.ofRealCLM : ℝ → ℂ) u
    exact Complex.ofRealCLM.contDiff.contDiffAt
  have hreal : ContDiffAt ℝ ⊤ (fun z : ℂ => Complex.reCLM z)
      (E.background (f u) l) := by
    fun_prop
  convert hreal.comp u (hcont.comp u hofReal) using 1
  ext x
  simp only [Function.comp_apply, Complex.reCLM_apply]

end Hilbert16.OneRateLayers.PathSupply
