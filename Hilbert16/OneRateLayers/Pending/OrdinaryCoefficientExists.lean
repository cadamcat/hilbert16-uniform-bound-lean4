import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.OneRateLayers.Pending.CompactComplexExtension
/-!
# Holomorphic representatives of ordinary coefficient germs
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {n : ℕ} {b : Space n}

/- Proof sketch. `c` has a representative `f : Space n → ℂ` analytic at `b` (membership in `complexAnalyticGermSubring`). Real and imaginary parts `Complex.re ∘ f`, `Complex.im ∘ f` are analytic at `b`, hence on a ball `U` around `b` (`AnalyticAt.eventually_analyticAt`, `Metric.isOpen_ball`). Apply `exists_complexExtension_near_compact` with `K = {b}` to both, intersect the domains, value `V₁ + I • V₂`; its real restriction equals `f` on the real points of the domain, a neighborhood of `b`, so the germs agree (`Germ.coe_eq`). -/
/-- Every complex-valued real-analytic ordinary germ has a holomorphic representative near the germ point. -/
theorem nonempty_ordinaryCoefficient (c : ComplexOrdinaryGerm b) :
    Nonempty (OrdinaryCoefficient n b c) := by
  rcases c.property with ⟨f, hfgerm, hfan⟩
  have hfre : AnalyticAt ℝ (Complex.re ∘ f) b :=
    (Complex.reCLM.analyticAt _).comp hfan
  have hfim : AnalyticAt ℝ (Complex.im ∘ f) b :=
    (Complex.imCLM.analyticAt _).comp hfan
  have hparts : ∀ᶠ x in 𝓝 b,
      AnalyticAt ℝ (Complex.re ∘ f) x ∧ AnalyticAt ℝ (Complex.im ∘ f) x :=
    hfre.eventually_analyticAt.and hfim.eventually_analyticAt
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hparts
  let U : Set (Space n) := Metric.ball b r
  have hU : IsOpen U := Metric.isOpen_ball
  have hfr : AnalyticOnNhd ℝ (Complex.re ∘ f) U := by
    intro x hx
    exact (hball hx).1
  have hfi : AnalyticOnNhd ℝ (Complex.im ∘ f) U := by
    intro x hx
    exact (hball hx).2
  have hbU : b ∈ U := Metric.mem_ball_self hr
  have hKU : ({b} : Set (Space n)) ⊆ U := Set.singleton_subset_iff.mpr hbU
  obtain ⟨Wr, vr, hWro, hKWr, hvr, hvrreal⟩ :=
    exists_complexExtension_near_compact hU hfr
      (isCompact_singleton : IsCompact ({b} : Set (Space n))) hKU
  obtain ⟨Wi, vi, hWio, hKWi, hvi, hvireal⟩ :=
    exists_complexExtension_near_compact hU hfi
      (isCompact_singleton : IsCompact ({b} : Set (Space n))) hKU
  have hbWr : Hilbert16.ComplexExtension.realIntoComplex b ∈ Wr := hKWr b (by simp)
  have hbWi : Hilbert16.ComplexExtension.realIntoComplex b ∈ Wi := hKWi b (by simp)
  let W : Set (ComplexSpace n) := Wr ∩ Wi
  have hWo : IsOpen W := hWro.inter hWio
  have hbW : Hilbert16.ComplexExtension.realIntoComplex b ∈ W := ⟨hbWr, hbWi⟩
  let V : ComplexSpace n → ℂ := fun z => vr z + Complex.I * vi z
  have hV : AnalyticOnNhd ℂ V W := by
    intro z hz
    change AnalyticAt ℂ (fun w => vr w + Complex.I * vi w) z
    have hI : AnalyticAt ℂ (fun _ : ComplexSpace n => (Complex.I : ℂ)) z := analyticAt_const
    exact (hvr z hz.1).add (hI.mul (hvi z hz.2))
  have hVreal (x : Space n) (hx : Hilbert16.ComplexExtension.realIntoComplex x ∈ W) :
      V (Hilbert16.ComplexExtension.realIntoComplex x) = (f x : ℂ) := by
    have hre := (hvrreal x hx.1).2
    have him := (hvireal x hx.2).2
    change vr (Hilbert16.ComplexExtension.realIntoComplex x) +
      Complex.I * vi (Hilbert16.ComplexExtension.realIntoComplex x) = f x
    rw [hre, him]
    calc
      _ = (Complex.re (f x) : ℂ) + Complex.I * (Complex.im (f x) : ℂ) := rfl
      _ = (Complex.re (f x) : ℂ) + (Complex.im (f x) : ℂ) * Complex.I := by
        rw [mul_comm]
      _ = f x := Complex.re_add_im (f x)
  have hcomplexify_cont :
      Continuous (Hilbert16.ComplexExtension.realIntoComplex : Space n → ComplexSpace n) := by
    exact continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  have hWnear : ∀ᶠ x in 𝓝 b,
      Hilbert16.ComplexExtension.realIntoComplex x ∈ W :=
    hcomplexify_cont.continuousAt.eventually (hWo.mem_nhds hbW)
  have hVnear :
      (fun x : Space n => V (Hilbert16.ComplexExtension.realIntoComplex x)) =ᶠ[𝓝 b] f := by
    filter_upwards [hWnear] with x hx
    exact hVreal x hx
  refine ⟨⟨W, hWo, ?_, V, hV, ?_⟩⟩
  · change Hilbert16.ComplexExtension.realIntoComplex b ∈ W
    exact hbW
  · change
      ((fun t : Space n => V (Hilbert16.ComplexExtension.realIntoComplex t)) :
        Germ (𝓝 b) ℂ) = c.val
    calc
      ((fun t : Space n => V (Hilbert16.ComplexExtension.realIntoComplex t)) :
          Germ (𝓝 b) ℂ) = (f : Germ (𝓝 b) ℂ) := Germ.coe_eq.mpr hVnear
      _ = c.val := hfgerm

end Hilbert16.OneRateLayers
