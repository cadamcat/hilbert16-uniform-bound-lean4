import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.GeneratorJets.SplitStatements
/-!
# Regular graph pullbacks, products and root graphs.

A regular graph can be pulled back along a continuous linear map, finitely
many graphs over one base multiply to a regular product graph, and positive
B-th roots form regular graphs. These supply the exact enlarged graphs of
the bounded terminal compiler; all branches are explicit, so no implicit
function theorem is invoked.
-/

noncomputable section

namespace Hilbert16.GeneratorJets

open Hilbert16.Blueprint Filter
open scoped Topology

/-- Appending two analytic functions on one set is analytic. -/
theorem analyticOnNhd_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p k : ℕ} {s : Set E} {f : E → Blueprint.Space p} {g : E → Blueprint.Space k}
    (hf : AnalyticOnNhd ℝ f s) (hg : AnalyticOnNhd ℝ g s) :
    AnalyticOnNhd ℝ (fun x => Fin.append (f x) (g x)) s := by
  apply AnalyticOnNhd.pi
  intro l
  by_cases hl : l.val < p
  · have hcast : Fin.castAdd k ⟨l.val, hl⟩ = l := Fin.ext (by simp [Fin.val_castAdd])
    have hfun : (fun x : E => Fin.append (f x) (g x) l) =
        (fun x => f x ⟨l.val, hl⟩) := by
      funext x
      have e : Fin.append (f x) (g x) (Fin.castAdd k ⟨l.val, hl⟩) = f x ⟨l.val, hl⟩ :=
        Fin.append_left _ _ _
      rwa [hcast] at e
    rw [hfun]
    exact (ContinuousLinearMap.proj ⟨l.val, hl⟩).comp_analyticOnNhd hf
  · push Not at hl
    have hj : l.val - p < k := by
      have hlt := l.isLt
      omega
    have hnat : Fin.natAdd p ⟨l.val - p, hj⟩ = l := by
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega
    have hfun : (fun x : E => Fin.append (f x) (g x) l) =
        (fun x => g x ⟨l.val - p, hj⟩) := by
      funext x
      have e : Fin.append (f x) (g x) (Fin.natAdd p ⟨l.val - p, hj⟩) =
          g x ⟨l.val - p, hj⟩ :=
        Fin.append_right _ _ _
      rwa [hnat] at e
    rw [hfun]
    exact (ContinuousLinearMap.proj ⟨l.val - p, hj⟩).comp_analyticOnNhd hg

namespace PullbackGraph

variable {N p k : ℕ}

end PullbackGraph

namespace ProductGraph

variable {N k₁ k₂ : ℕ}

/-- Append as a continuous linear map on pairs. -/
private def appendCLM : (Blueprint.Space k₁ × Blueprint.Space k₂) →L[ℝ]
    Blueprint.Space (k₁ + k₂) where
  toFun p := Fin.append p.1 p.2
  map_add' p q := by
    show Fin.append (p + q).1 (p + q).2 = Fin.append p.1 p.2 + Fin.append q.1 q.2
    funext l
    by_cases hl : l.val < k₁
    · have hcast : Fin.castAdd k₂ ⟨l.val, hl⟩ = l := Fin.ext (by simp [Fin.val_castAdd])
      rw [← hcast, Pi.add_apply, Fin.append_left, Fin.append_left, Fin.append_left]
      rfl
    · push Not at hl
      have hj : l.val - k₁ < k₂ := by
        have hlt := l.isLt
        omega
      have hnat : Fin.natAdd k₁ ⟨l.val - k₁, hj⟩ = l := by
        apply Fin.ext
        simp only [Fin.val_natAdd]
        omega
      rw [← hnat, Pi.add_apply, Fin.append_right, Fin.append_right, Fin.append_right]
      rfl
  map_smul' c p := by
    show Fin.append (c • p).1 (c • p).2 = c • Fin.append p.1 p.2
    funext l
    by_cases hl : l.val < k₁
    · have hcast : Fin.castAdd k₂ ⟨l.val, hl⟩ = l := Fin.ext (by simp [Fin.val_castAdd])
      rw [← hcast, Pi.smul_apply, Fin.append_left, Fin.append_left]
      simp [Pi.smul_apply, smul_eq_mul]
    · push Not at hl
      have hj : l.val - k₁ < k₂ := by
        have hlt := l.isLt
        omega
      have hnat : Fin.natAdd k₁ ⟨l.val - k₁, hj⟩ = l := by
        apply Fin.ext
        simp only [Fin.val_natAdd]
        omega
      rw [← hnat, Pi.smul_apply, Fin.append_right, Fin.append_right]
      simp [Pi.smul_apply, smul_eq_mul]
  cont := (Fin.continuous_append k₁ k₂).comp
    (continuous_fst.prodMk continuous_snd)

/-- A constant left block adjoined to a variable right block is analytic. -/
theorem analyticAt_append_left_const {M r : ℕ} (x : Blueprint.Space M)
    (v₀ : Blueprint.Space r) :
    AnalyticAt ℝ (fun v : Blueprint.Space r => Fin.append x v) v₀ := by
  apply AnalyticAt.pi
  intro l
  by_cases hl : l.val < M
  · have hcast : Fin.castAdd r ⟨l.val, hl⟩ = l := Fin.ext (by simp [Fin.val_castAdd])
    have hfun : (fun v : Blueprint.Space r => Fin.append x v l) = fun _ => x ⟨l.val, hl⟩ := by
      funext v
      have e : Fin.append x v (Fin.castAdd r ⟨l.val, hl⟩) = x ⟨l.val, hl⟩ :=
        Fin.append_left _ _ _
      rwa [hcast] at e
    rw [hfun]
    exact analyticAt_const
  · push Not at hl
    have hj : l.val - M < r := by
      have hlt := l.isLt
      omega
    have hnat : Fin.natAdd M (⟨l.val - M, hj⟩ : Fin r) = l := by
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega
    have hfun : (fun v : Blueprint.Space r => Fin.append x v l) =
        (fun v => v (⟨l.val - M, hj⟩ : Fin r)) := by
      funext v
      have e : Fin.append x v (Fin.natAdd M (⟨l.val - M, hj⟩ : Fin r)) =
          v (⟨l.val - M, hj⟩ : Fin r) :=
        Fin.append_right _ _ _
      rwa [hnat] at e
    rw [hfun]
    exact ((ContinuousLinearMap.proj (⟨l.val - M, hj⟩ : Fin r)) :
      Blueprint.Space r →L[ℝ] ℝ).analyticAt _

end ProductGraph

end Hilbert16.GeneratorJets
