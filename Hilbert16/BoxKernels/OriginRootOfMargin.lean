import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.OriginDoubledDrift
import Hilbert16.BoxKernels.PowerFactorSlice
import Hilbert16.ScalarSubdivision.RealRootMargins
/-!
# Origin root from an explicit small value and margin

Given a realized region point with profile `X`, state `z`, and an approximate
root `zc` of the realized slice, a small value of the origin slice at `zc`
plus a uniform margin on an interval around `zc` yields an exact origin root
`z₀` in the doubled slice with the margin retained. Domain on the interval
and membership of `z₀` both come from the drift lemma; the root itself is
1D real persistence. The uniform small-value/margin hypotheses are the only
remaining analytic inputs (Cauchy bounds).
Source: 10-terminal.tex:199–218; 09-subdivision.tex:365–401.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision Set Metric Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- An exact origin root from small value + margin on an interval. -/
theorem exists_origin_root_of_margin_and_small_value
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (F : TerminalAnalyticFrame)
    (hF : N.factor.FitsFrame F)
    {x : Space (a + 2)} (hx : x ∈ P.region)
    (zc : ℝ) (r m δ : ℝ) (hr : 0 < r) (hm : 0 < m)
    (hδ0 : 0 ≤ δ) (hδroom : δ ≤ F.room)
    (hX : ∀ j, |N.profiles.value (fun j => x (Fin.castAdd 2 j))
      (P.coordinate x).1 1 j| ≤ δ)
    (hrε : r + |(P.coordinate x).2 - zc| ≤ δ)
    (hsmall : |N.factor.value (fun j => x (Fin.castAdd 2 j)) 0 zc| < m * r)
    (hg : (∀ t ∈ Icc (zc - r) (zc + r),
      m ≤ deriv (N.factor.value (fun j => x (Fin.castAdd 2 j)) 0) t) ∨
      (∀ t ∈ Icc (zc - r) (zc + r),
      deriv (N.factor.value (fun j => x (Fin.castAdd 2 j)) 0) t ≤ -m)) :
    ∃ z₀, z₀ ∈ Ioo (zc - r) (zc + r) ∧
      N.factor.value (fun j => x (Fin.castAdd 2 j)) 0 z₀ = 0 ∧
      m ≤ |deriv (N.factor.value (fun j => x (Fin.castAdd 2 j)) 0) z₀| ∧
      m * |z₀ - zc| ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j)) 0 zc| ∧
      ((0 : Space N.profiles.count), z₀) ∈ powerFactorSlice N
        (fun j => x (Fin.castAdd 2 j)) := by
  set p : Space a := fun j => x (Fin.castAdd 2 j) with hp
  set z : ℝ := (P.coordinate x).2 with hzdef
  set f : ℝ → ℝ := N.factor.value p 0 with hfdef
  have hf : ∀ t ∈ Icc (zc - r) (zc + r),
      HasDerivAt f (deriv f t) t := by
    intro t ht
    have htz : |t - z| ≤ δ := by
      have h1 : |t - zc| ≤ r := by
        rw [abs_le]
        constructor <;> linarith [ht.1, ht.2]
      calc |t - z| ≤ |t - zc| + |zc - z| := abs_sub_le _ _ _
        _ = |t - zc| + |z - zc| := by rw [abs_sub_comm zc z]
        _ ≤ r + |z - zc| := by linarith
        _ ≤ δ := by linarith [hrε]
    have hmem : ((0 : Space N.profiles.count), t) ∈ powerFactorSlice N p := by
      have hz' : |t - z| ≤ δ := htz
      have hX' : ∀ j, |N.profiles.value p (P.coordinate x).1 1 j| ≤ δ := by
        intro j
        have := hX j
        simpa [hp] using this
      exact origin_doubled_mem_of_near N F hF hx t δ hδ0 hδroom hX' hz'
    have han : AnalyticAt ℝ f t := by
      have hAn := (powerFactorSlice_analytic N p) _ hmem
      have hline : AnalyticAt ℝ (fun s : ℝ => ((0 : Space N.profiles.count), s)) t :=
        analyticAt_const.prod analyticAt_id
      have hcomp : AnalyticAt ℝ
          ((fun Y : Space N.profiles.count × ℝ => N.factor.value p Y.1 Y.2) ∘
            (fun s : ℝ => ((0 : Space N.profiles.count), s))) t :=
        hAn.comp hline
      simpa [f, hfdef, Function.comp_def] using hcomp
    exact han.differentiableAt.hasDerivAt
  obtain ⟨z₀, hz₀mem, hzero, hmargin, hdist, _huniq⟩ :=
    exists_unique_root_of_derivative_margin hr hm hf hg hsmall
  refine ⟨z₀, hz₀mem, hzero, hmargin, hdist, ?_⟩
  have htz₀ : |z₀ - z| ≤ δ := le_of_lt (by
    have h1 : |z₀ - zc| < r := by
      rw [abs_lt]
      constructor <;> linarith [hz₀mem.1, hz₀mem.2]
    calc |z₀ - z| ≤ |z₀ - zc| + |zc - z| := abs_sub_le _ _ _
      _ = |z₀ - zc| + |z - zc| := by rw [abs_sub_comm zc z]
      _ < r + |z - zc| := by linarith
      _ ≤ δ := by linarith [hrε])
  have hX' : ∀ j, |N.profiles.value p (P.coordinate x).1 1 j| ≤ δ := by
    intro j
    have := hX j
    simpa [hp] using this
  exact origin_doubled_mem_of_near N F hF hx z₀ δ hδ0 hδroom hX' htz₀

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.exists_origin_root_of_margin_and_small_value
