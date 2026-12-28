import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.AnalyticInputs
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.PieceValues
/-!
# The full product and exponential defects of a coupled piece

Differentiate the actual normalization and raw value before estimating.
All comparisons are identities on the original band room.
Source: 03-separation.tex:174–205,270–294,379–411; 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem coupledFactor_differentiableAt {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (sign : Bool) (j p : Fin m) (ell : Space m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) :
    DifferentiableAt ℝ (coupledFactor T sign j p ell) z := by
  have hscale (l : Fin m) :
      DifferentiableAt ℝ ((T.geometry.determination sign j).scale l) z :=
    (band_logarithm_differentiableAt T.geometry hz l).cexp
  have hterm (l : Fin m) : DifferentiableAt ℝ
      (fun w => (((if j ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) *
        (T.geometry.determination sign j).scale l w) z :=
    (hscale l).const_mul _
  have hsum : DifferentiableAt ℝ (fun w => ∑ l : Fin m,
      (((if j ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) *
        (T.geometry.determination sign j).scale l w) z :=
    DifferentiableAt.fun_sum (fun l _ => hterm l)
  exact hsum.cexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => rfl)

theorem pathDefect_coupledFactor {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (sign : Bool) (j p : Fin m) (ell : Space m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) :
    pathDefect (coupledFactor T sign j p ell) z =
      coupledFactor T sign j p ell z *
        ∑ l : Fin m, (((if j ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) *
          (T.geometry.determination sign j).scale l z *
          pathDefect ((T.geometry.determination sign j).logarithm l) z := by
  let coeff : Fin m → ℂ := fun l =>
    (((if j ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ)
  let terms : Fin m → ℂ → ℂ := fun l w =>
    coeff l * (T.geometry.determination sign j).scale l w
  have hscale (l : Fin m) :
      DifferentiableAt ℝ ((T.geometry.determination sign j).scale l) z :=
    (band_logarithm_differentiableAt T.geometry hz l).cexp
  have hterms (l : Fin m) : DifferentiableAt ℝ (terms l) z :=
    (hscale l).const_mul (coeff l)
  have hsum : DifferentiableAt ℝ (fun w => ∑ l : Fin m, terms l w) z :=
    DifferentiableAt.fun_sum (fun l _ => hterms l)
  have hfactorVal : coupledFactor T sign j p ell z =
      Complex.exp ((∑ l : Fin m, terms l) z) := by
    unfold coupledFactor
    congr 1
    rw [Finset.sum_apply]
  have hterm (l : Fin m) : pathDefect (terms l) z =
      coeff l * (T.geometry.determination sign j).scale l z *
        pathDefect ((T.geometry.determination sign j).logarithm l) z := by
    rw [pathDefect_const_mul (hscale l) (coeff l), band_scale_defect T.geometry hz l]
    ring
  calc
    pathDefect (coupledFactor T sign j p ell) z =
        Complex.exp (∑ l : Fin m, terms l z) *
          pathDefect (fun w => ∑ l : Fin m, terms l w) z := by
      change pathDefect (fun w => Complex.exp (∑ l : Fin m, terms l w)) z = _
      exact pathDefect_exp hsum
    _ = Complex.exp ((∑ l : Fin m, terms l) z) *
          ∑ l : Fin m, coeff l * (T.geometry.determination sign j).scale l z *
            pathDefect ((T.geometry.determination sign j).logarithm l) z := by
      congr 1
      rw [pathDefect_sum hterms]
      exact Finset.sum_congr rfl fun l _ => hterm l
    _ = _ := by
      rw [← hfactorVal]

theorem coupled_piece_pathDefect {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (evaluation : PacketEvaluation C T) (sign : Bool)
    (j p : Fin m) (ell : Space m)
    (V : FormulaEvaluation evaluation (coupledFormula sign j p ell)
      ((T.geometry.room sign j).domain ∩
        evaluation.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (_hraw : (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain ∩
      evaluation.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩) :
    pathDefect (V.jet []) z =
      (coupledFactor T sign j p ell z) *
          pathDefect ((evaluation.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet []) z +
        ((evaluation.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z) *
          (coupledFactor T sign j p ell z *
            ∑ l : Fin m, (((if j ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) *
              (T.geometry.determination sign j).scale l z *
              pathDefect ((T.geometry.determination sign j).logarithm l) z) := by
  have hroomOpen : IsOpen ( (T.geometry.room sign j).domain ∩
      evaluation.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩) :=
    (
    bandRoom_domain_isOpen (T.geometry.room sign j)).inter (evaluation.domain_open sign _)
  have hrawDomain := hz.2
  have hord := (T.room_ordinary_range hz.1).1
  have hpath := T.geometry.path_domain sign j hz.1
  have hrawDiff := lifted_jet_nil_differentiableAt (evaluation.raw sign
    ⟨j.castSucc, prefixCoefficients ell j⟩) (evaluation.domain_open sign
      ⟨j.castSucc, prefixCoefficients ell j⟩) hrawDomain hord hpath
  have hfactorDiff := coupledFactor_differentiableAt sign j p ell hz.1
  have hlocal : (V.jet []) =ᶠ[𝓝 z]
      (fun w => ((evaluation.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] w) *
        coupledFactor T sign j p ell w) := by
    filter_upwards [hroomOpen.mem_nhds hz] with w hw
    exact coupled_formula_jet_nil evaluation sign j p ell V (fun _ hz' => hz'.1) hw
  rw [pathDefect_congr hlocal, pathDefect_mul hrawDiff hfactorDiff,
    pathDefect_coupledFactor sign j p ell hz.1]
  ring


end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
