import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.PrimitiveSaturationComposition
import Hilbert16.FlagSequences.FlagOperations
/-! # Preserving the actual earlier analytic flag chart

The numerical composition retains background values on its selected
sequence. To retain their analytic formulas as well, intersect the
further chart with the pullback of the earlier flag chart and use
that pullback for old rows. Newly inserted rows retain their original
formulas. Source: `02-flags.tex:94–130`, `04-calculus.tex:1121–1137`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint.FlagSaturation

open Filter Set Hilbert16.FlagSequences

variable {m n k : ℕ} {F : FlagSignature m k} {A : OrdinaryFlag F n}
  (S : FlagSaturation A) {B : OrdinaryFlag S.signature S.ordinaryCount}
  (t : ℕ → ℕ)
  (scales : ∀ a i, B.sequence.scale a i = S.flag.sequence.scale (t a) i)
  (ordinary : ∀ a i, B.ordinary a i = S.flag.ordinary (t a) i)
  (W : FlagSaturation B)
  (next : Fin S.freeCount ↪o Fin W.freeCount)
  (keep : ∀ i, W.oldNode (S.signature.freeNode i) = W.signature.freeNode (next i))

/-- The pullback reads both blocks of the actual earlier flag. -/
def priorChartProjection : Space (W.ordinaryCount+W.scaleCount) →L[ℝ] Space (S.ordinaryCount+S.scaleCount) :=
  coordinatePullback W.retainedOrdinary W.oldNode

include scales ordinary in
theorem priorChartProjection_anchor (a : ℕ) :
    S.priorChartProjection W (Fin.append (W.flag.ordinary a) (W.flag.sequence.scale a)) =
      Fin.append (S.flag.ordinary (t (W.subsequence a))) (S.flag.sequence.scale (t (W.subsequence a))) := by
  rw [priorChartProjection,coordinatePullback_append]
  congr 1
  · funext i
    exact (W.retained_values a i).trans (ordinary _ i)
  · funext i
    exact (W.old_scale a i).trans (scales _ i)

include t scales ordinary next keep in
/-- Restore the actual earlier analytic formulas while preserving all
selected scale and ordinary inputs of the further numerical flag. -/
def retainingPriorChart : FlagSaturation B := by
  classical
  let π := S.priorChartProjection W
  let chart := W.flag.chart ∩ π ⁻¹' S.flag.chart
  let G : OrdinaryFlag W.signature W.ordinaryCount := { W.flag with
    chart := chart
    chart_open := W.flag.chart_open.inter (S.flag.chart_open.preimage π.continuous)
    selected_inside := fun a => ⟨W.flag.selected_inside a,by
      change S.priorChartProjection W _ ∈ S.flag.chart
      rw [S.priorChartProjection_anchor t scales ordinary W]
      exact S.flag.selected_inside _⟩
    backgroundValue := fun i x => if h : i ∈ range W.oldNode then S.flag.backgroundValue h.choose (π x) else W.flag.backgroundValue i x
    background_analytic := by
      intro i x hx
      split
      · exact (S.flag.background_analytic _ (π x) hx.2).comp (π.analyticAt x)
      · exact W.flag.background_analytic i x hx.1
    background_identity := by
      intro a i dep
      split
      · rename_i h
        have jdep : h.choose ∉ range S.signature.freeNode := by
          rintro ⟨j,hj⟩
          exact dep ⟨next j,(keep j).symm.trans ((congrArg W.oldNode hj).trans h.choose_spec)⟩
        rw [S.priorChartProjection_anchor t scales ordinary W,← S.flag.background_identity _ _ jdep]
        have old := B.sequence.exact_dependency (W.subsequence a) h.choose jdep
        have prior := S.flag.sequence.exact_dependency (t (W.subsequence a)) h.choose jdep
        simp only [scales] at old
        have bg : B.sequence.background (W.subsequence a) h.choose = S.flag.sequence.background (t (W.subsequence a)) h.choose := by linarith
        exact (congrArg (W.flag.sequence.background a) h.choose_spec.symm).trans
          ((W.old_background a h.choose jdep).trans bg)
      · exact W.flag.background_identity a i dep }
  exact { W with flag := G }

/-- The restored analytic chart has precisely the old selected numeric
inputs and old retained indices of the further extension. -/
theorem retainingPriorChart_numerics :
    (S.retainingPriorChart t scales ordinary W next keep).flag.sequence = W.flag.sequence ∧
    (S.retainingPriorChart t scales ordinary W next keep).flag.ordinary = W.flag.ordinary ∧
    (S.retainingPriorChart t scales ordinary W next keep).subsequence = W.subsequence := ⟨rfl,rfl,rfl⟩

theorem retainingPriorChart_domain : (S.retainingPriorChart t scales ordinary W next keep).flag.chart =
    W.flag.chart ∩ (S.priorChartProjection W) ⁻¹' S.flag.chart := rfl

/-- Each earlier row is read literally on the pulled back chart. -/
theorem retainingPriorChart_old (i : Fin S.scaleCount) (x : Space (W.ordinaryCount+W.scaleCount)) :
    (S.retainingPriorChart t scales ordinary W next keep).flag.backgroundValue (W.oldNode i) x =
      S.flag.backgroundValue i (S.priorChartProjection W x) := by
  classical
  have h : W.oldNode i ∈ range W.oldNode := ⟨i,rfl⟩
  change (if h : W.oldNode i ∈ range W.oldNode then S.flag.backgroundValue h.choose (S.priorChartProjection W x)
    else W.flag.backgroundValue (W.oldNode i) x) = _
  rw [dite_eq_left h,W.oldNode.injective h.choose_spec]

/-- Every further inserted row keeps its analytic formula. -/
theorem retainingPriorChart_new (i : Fin W.scaleCount) (fresh : i ∉ range W.oldNode)
    (x : Space (W.ordinaryCount+W.scaleCount)) :
    (S.retainingPriorChart t scales ordinary W next keep).flag.backgroundValue i x = W.flag.backgroundValue i x := by
  classical
  change (if h : i ∈ range W.oldNode then S.flag.backgroundValue h.choose (S.priorChartProjection W x)
    else W.flag.backgroundValue i x) = _
  rw [dite_eq_right fresh]

#print axioms retainingPriorChart
#print axioms retainingPriorChart_numerics
#print axioms retainingPriorChart_old
#print axioms retainingPriorChart_new

end Hilbert16.Blueprint.FlagSaturation
