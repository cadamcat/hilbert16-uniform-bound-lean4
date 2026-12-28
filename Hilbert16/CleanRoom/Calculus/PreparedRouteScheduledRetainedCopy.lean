import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteBalancedFloor
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.FlagSequences.FlagOperations
/-! # Restoring the retained background functions on an eligible extension -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {O : OrdinaryFlag F n}
  {W : FlagSaturation O} {g : Fin k ↪o Fin W.freeCount}

namespace PreparedRetainedFlagChart

private theorem projected_sample (W : FlagSaturation O) (a : ℕ) :
    coordinatePullback W.retainedOrdinary W.oldNode (Fin.append (W.flag.ordinary a) (W.flag.sequence.scale a)) =
      Fin.append (O.ordinary (W.subsequence a)) (O.sequence.scale (W.subsequence a)) := by
  rw [coordinatePullback_append]
  exact congrArg₂ Fin.append (funext (W.retained_values a)) (funext (W.old_scale a))

/-- Keep the flag sequence and all added functions. On the common
open chart use the literal pullbacks for the old rows. Their values
at the samples are already prescribed by the extension.
Source: `02-flags.tex:120–130`, `04-calculus.tex:1107–1137`. -/
def retainedCopy (legal : FloorPlan.eligible W g) : FlagSaturation O := by
  classical
  let π := coordinatePullback W.retainedOrdinary W.oldNode
  let G : OrdinaryFlag W.signature W.ordinaryCount := {
    W.flag with
    chart := W.flag.chart ∩ π ⁻¹' O.chart
    chart_open := W.flag.chart_open.inter (O.chart_open.preimage π.continuous)
    selected_inside := fun a => ⟨W.flag.selected_inside a, by
      change π _ ∈ O.chart
      rw [show π = coordinatePullback W.retainedOrdinary W.oldNode from rfl, projected_sample]
      exact O.selected_inside _⟩
    backgroundValue := fun i x => if h : i ∈ range W.oldNode then O.backgroundValue h.choose (π x)
      else W.flag.backgroundValue i x
    background_analytic := by
      intro i x hx
      split
      · exact (O.background_analytic _ (π x) hx.2).comp (π.analyticAt x)
      · exact W.flag.background_analytic _ x hx.1
    background_identity := by
      intro a i dep
      split
      · rename_i h
        have oldDep : h.choose ∉ range F.freeNode := by
          rintro ⟨j, hj⟩
          apply dep
          exact ⟨g j, by rw [← legal.1, hj, h.choose_spec]⟩
        rw [show π = coordinatePullback W.retainedOrdinary W.oldNode from rfl,
          projected_sample, ← O.background_identity _ _ oldDep]
        exact (congrArg (W.flag.sequence.background a) h.choose_spec.symm).trans
          (W.old_background _ _ oldDep)
      · exact W.flag.background_identity a i dep }
  exact { W with flag := G }

theorem retainedCopy_retained (legal : FloorPlan.eligible W g) :
    PreparedRetainedFlagChart (retainedCopy legal) := by
  classical
  refine ⟨fun _ h => h.2, fun i x => ?_⟩
  have kept : W.oldNode i ∈ range W.oldNode := ⟨i, rfl⟩
  change (if h : W.oldNode i ∈ range W.oldNode then O.backgroundValue h.choose
    (coordinatePullback W.retainedOrdinary W.oldNode x) else W.flag.backgroundValue (W.oldNode i) x) = _
  rw [dite_eq_left kept, W.oldNode.injective kept.choose_spec]
  rfl

theorem retainedCopy_fresh (legal : FloorPlan.eligible W g) (i : Fin W.scaleCount)
    (fresh : i ∉ range W.oldNode) (x : Space (W.ordinaryCount + W.scaleCount)) :
    (retainedCopy legal).flag.backgroundValue i x = W.flag.backgroundValue i x := by
  classical
  change (if h : i ∈ range W.oldNode then O.backgroundValue h.choose
    (coordinatePullback W.retainedOrdinary W.oldNode x) else W.flag.backgroundValue i x) = _
  exact dite_eq_right fresh

theorem retainedCopy_eligible (legal : FloorPlan.eligible W g) :
    FloorPlan.eligible (retainedCopy legal) g := by
  refine ⟨legal.1, ?_, legal.2.2.1, legal.2.2.2.1, ?_⟩
  · obtain ⟨U, openU, mem, rows⟩ := legal.2.1
    refine ⟨U, openU, mem, fun i fresh dep => ?_⟩
    obtain ⟨f, an, eq⟩ := rows i fresh dep
    exact ⟨f, an, fun x hx near => (retainedCopy_fresh legal i fresh x).trans (eq x hx.1 near)⟩
  · intro i fresh dep
    obtain ⟨f, an, eq, _⟩ := legal.2.2.2.2 i fresh dep
    refine ⟨f, an, ?_, trivial⟩
    filter_upwards [eq] with x test z hz
    exact (retainedCopy_fresh legal i fresh _).trans (test z hz.1)

#print axioms retainedCopy_retained
#print axioms retainedCopy_eligible

end PreparedRetainedFlagChart
end Hilbert16.CleanRoom.Route
