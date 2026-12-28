import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.MixedCoordinates
/-!
# Analyticity of the mixed projections

Every mixed coordinate is one fixed ambient coordinate: each projection is a
continuous linear projection, hence analytic on the whole space.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

theorem mixedLength_analytic (e h p : ℕ) :
    AnalyticOnNhd ℝ (mixedLength e h p) univ := by
  have heq : mixedLength e h p = fun x : Space (1 + (1 + (e + (h + (1 + p))))) =>
    x (Fin.castAdd (1 + (e + (h + (1 + p)))) (0 : Fin 1)) := rfl
  rw [heq]
  exact ((ContinuousLinearMap.proj _) : Space (1 + (1 + (e + (h + (1 + p))))) →L[ℝ] ℝ).analyticOnNhd univ

theorem mixedSlope_analytic (e h p : ℕ) :
    AnalyticOnNhd ℝ (mixedSlope e h p) univ := by
  have heq : mixedSlope e h p = fun x : Space (1 + (1 + (e + (h + (1 + p))))) =>
    x (Fin.natAdd 1 (Fin.castAdd (e + (h + (1 + p))) (0 : Fin 1))) := rfl
  rw [heq]
  exact ((ContinuousLinearMap.proj _) : Space (1 + (1 + (e + (h + (1 + p))))) →L[ℝ] ℝ).analyticOnNhd univ

theorem mixedLeft_coord_analytic (e h p : ℕ) (j : Fin e) :
    AnalyticOnNhd ℝ (fun x : Space (1 + (1 + (e + (h + (1 + p))))) =>
      mixedLeft e h p x j) univ := by
  have heq : (fun x : Space (1 + (1 + (e + (h + (1 + p))))) => mixedLeft e h p x j) =
    fun x => x (Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd (h + (1 + p)) j))) := rfl
  rw [heq]
  exact ((ContinuousLinearMap.proj _) : Space (1 + (1 + (e + (h + (1 + p))))) →L[ℝ] ℝ).analyticOnNhd univ

theorem mixedRight_coord_analytic (e h p : ℕ) (j : Fin h) :
    AnalyticOnNhd ℝ (fun x : Space (1 + (1 + (e + (h + (1 + p))))) =>
      mixedRight e h p x j) univ := by
  have heq : (fun x : Space (1 + (1 + (e + (h + (1 + p))))) => mixedRight e h p x j) =
    fun x => x (Fin.natAdd 1 (Fin.natAdd 1
      (Fin.natAdd e (Fin.castAdd (1 + p) j)))) := rfl
  rw [heq]
  exact ((ContinuousLinearMap.proj _) : Space (1 + (1 + (e + (h + (1 + p))))) →L[ℝ] ℝ).analyticOnNhd univ

theorem mixedInput_analytic (e h p : ℕ) :
    AnalyticOnNhd ℝ (mixedInput e h p) univ := by
  have heq : mixedInput e h p = fun x : Space (1 + (1 + (e + (h + (1 + p))))) =>
    x (Fin.natAdd 1 (Fin.natAdd 1
      (Fin.natAdd e (Fin.natAdd h (Fin.castAdd p (0 : Fin 1)))))) := rfl
  rw [heq]
  exact ((ContinuousLinearMap.proj _) : Space (1 + (1 + (e + (h + (1 + p))))) →L[ℝ] ℝ).analyticOnNhd univ

theorem mixedParam_coord_analytic (e h p : ℕ) (k : Fin p) :
    AnalyticOnNhd ℝ (fun x : Space (1 + (1 + (e + (h + (1 + p))))) =>
      mixedParam e h p x k) univ := by
  have heq : (fun x : Space (1 + (1 + (e + (h + (1 + p))))) => mixedParam e h p x k) =
    fun x => x (Fin.natAdd 1 (Fin.natAdd 1
      (Fin.natAdd e (Fin.natAdd h (Fin.natAdd 1 k))))) := rfl
  rw [heq]
  exact ((ContinuousLinearMap.proj _) : Space (1 + (1 + (e + (h + (1 + p))))) →L[ℝ] ℝ).analyticOnNhd univ

#print axioms mixedLength_analytic
#print axioms mixedLeft_coord_analytic
#print axioms mixedParam_coord_analytic

end Hilbert16.TerminalAnnuli
