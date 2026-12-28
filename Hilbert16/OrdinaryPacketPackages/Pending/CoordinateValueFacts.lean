import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Values
/-! # Value facts of the ordinary coordinate leaf -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- The coordinate leaf values are smooth, the coordinate is complex
analytic, the values depend only on the ordinary inputs, and the root, child
and leaf values are the coordinate, zero and the terminal coefficient.
Source: 04-calculus.tex:95–109,210–285. -/
theorem coordinateValueFacts (m n k : ℕ) (j : Fin n) : CoordinateValueFacts m n k j := by
  let complexCoord : ComplexSpace (n + k) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (Fin.castAdd k j)
  let complexAnalyticCoord : ComplexSpace (n + k) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (Fin.castAdd k j)
  let realCoord : Space (n + k) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (Fin.castAdd k j)
  have hcomplexFn : (complexCoord : ComplexSpace (n + k) → ℂ) =
      fun x => x (Fin.castAdd k j) := by
    funext x
    simp [complexCoord, ContinuousLinearMap.proj_apply]
  have hcomplexAnalyticFn : (complexAnalyticCoord : ComplexSpace (n + k) → ℂ) =
      fun x => x (Fin.castAdd k j) := by
    funext x
    simp [complexAnalyticCoord, ContinuousLinearMap.proj_apply]
  constructor
  · intro α s
    change ContDiffOn ℝ ⊤
      (fun x : ComplexSpace (n + k) =>
        if α.2 = 0 then x (Fin.castAdd k j) else 0) s
    by_cases hα : α.2 = 0
    · simp only [if_pos hα]
      simpa only [hcomplexFn] using (complexCoord.contDiff.contDiffOn (s := s))
    · simp only [if_neg hα]
      exact contDiffOn_const
  · intro s
    change ContDiffOn ℝ ⊤ (fun x : ComplexSpace (n + k) => x (Fin.castAdd k j)) s
    simpa only [hcomplexFn] using (complexCoord.contDiff.contDiffOn (s := s))
  · intro s
    change AnalyticOnNhd ℂ
      (fun x : ComplexSpace (n + k) => x (Fin.castAdd k j)) s
    have hcoord : AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) => x (Fin.castAdd k j))
        Set.univ := by
      simpa only [hcomplexAnalyticFn] using complexAnalyticCoord.analyticOnNhd Set.univ
    exact hcoord.mono (Set.subset_univ _)
  · intro α x y hxy
    by_cases hα : α.2 = 0 <;> simp [coordinateValue, hα, hxy j]
  · intro x
    change (if (Fin.elim0 : Space 0) = (0 : Space 0) then
      x (Fin.castAdd k j) else 0) = x (Fin.castAdd k j)
    have hroot : (Fin.elim0 : Space 0) = (0 : Space 0) := by
      funext i
      exact Fin.elim0 i
    rw [if_pos hroot]
  · intro i α a ha x
    have ha' : a ≠ 0 := by simpa using ha
    have hsnoc : Fin.snoc α a ≠ (0 : Space (i.val + 1)) := by
      intro h
      have hlast := congrFun h (Fin.last i.val)
      exact ha' (by simpa using hlast)
    change (if Fin.snoc α a = (0 : Space (i.val + 1)) then
      x (Fin.castAdd k j) else 0) = 0
    rw [if_neg hsnoc]
  · intro ν x
    rfl
  · let realEmbedding : Space (n + k) →L[ℝ] ℂ := Complex.ofRealCLM.comp realCoord
    have hreal : AnalyticOnNhd ℝ (fun x : Space (n + k) => realEmbedding x) Set.univ := by
      exact realEmbedding.analyticOnNhd Set.univ
    simpa [realEmbedding, realCoord, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply] using hreal

end Hilbert16.OrdinaryPacketPackages
