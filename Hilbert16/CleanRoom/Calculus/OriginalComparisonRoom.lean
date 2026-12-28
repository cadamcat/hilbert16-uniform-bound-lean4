import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.GraphCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.HistoryComparison
import Hilbert16.CleanRoom.Calculus.OldTubeEquation
import Hilbert16.CleanRoom.Calculus.RetainedBandPath
/-! # The old comparison equation on an open product tube -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  (P : OrdinaryImplicitProblem Tag F n q b u)
  {sign : Bool} {band : Fin m} {mark : Tag}
  {U : Set (ComplexSpace (n + k))} {V : Set (ComplexSpace q)}

/-- On a product tube the old comparison equation is independent of
the discarded free inputs. The local raw marks are the same along
the intervening segment. Source: `04-calculus.tex:839–855,998–1004`. -/
theorem originalComparisonEquation_retained (convex : Convex ℝ U)
    (covered : ∀ y ∈ U, ∀ x ∈ V, ∀ i,
      Nonempty (RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) mark (ordinaryGraphInput y x)))
    {y z : ComplexSpace (n + k)} (hy : y ∈ U) (hz : z ∈ U) {x : ComplexSpace q} (hx : x ∈ V)
    (ordinary : ∀ i : Fin n, y (Fin.castAdd k i) = z (Fin.castAdd k i))
    (free : ∀ i : Fin k, band ≤ F.freeNode i → y (Fin.natAdd n i) = z (Fin.natAdd n i)) :
    originalComparisonEquation P sign band mark (z, x) = originalComparisonEquation P sign band mark (y, x) := by
  let path : Icc (0 : ℝ) 1 → ComplexSpace (n + k) :=
    fun a => (1 - (a : ℝ)) • y + (a : ℝ) • z
  have inside (a : Icc (0 : ℝ) 1) : path a ∈ U :=
    convex hy hz (sub_nonneg.mpr a.property.2) a.property.1 (sub_add_cancel _ _)
  let placed := fun a => ordinaryGraphInput (path a) x
  have hpath : Continuous path := by
    exact (continuous_const.sub continuous_subtype_val).smul continuous_const |>.add
      (continuous_subtype_val.smul continuous_const)
  have hc : Continuous placed := by
    have pairing : Continuous (fun t => (path t, x)) := hpath.prodMk continuous_const
    simpa only [placed, Function.comp_def, ordinaryGraphEquiv_apply] using
      (ordinaryGraphEquiv n k q).continuous.comp pairing
  have coordinate (a : Icc (0 : ℝ) 1) (j : Fin (n + k)) (same : y j = z j) : path a j = y j := by
    simp only [path, Pi.add_apply, Pi.smul_apply, ← same, ← add_smul, sub_add_cancel, one_smul]
  have ord (a c : Icc (0 : ℝ) 1) (j : Fin (n + q)) :
      placed a (Fin.castAdd k j) = placed c (Fin.castAdd k j) := by
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simp only [placed, ordinaryGraphInput, Fin.append_left,
        coordinate _ _ (ordinary l)]
    · simp only [placed, ordinaryGraphInput, Fin.append_left, Fin.append_right]
  have kept (a c : Icc (0 : ℝ) 1) (j : Fin k) (late : band.val ≤ (F.freeNode j).val) :
      placed a (Fin.natAdd (n + q) j) = placed c (Fin.natAdd (n + q) j) := by
    simp only [placed, ordinaryGraphInput, Fin.append_right, coordinate _ _ (free j late)]
  let bot : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let top : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have atZero : path bot = y := by simp [path, bot]
  have atOne : path top = z := by simp [path, top]
  funext i
  have sampled (t : Icc (0 : ℝ) 1) := covered (path t) (inside t) x hx i
  let r := (sampled top).some
  let s := (sampled bot).some
  have eq := retainedBandPath_constant ((P.equation i).raw_independent sign ⟨band.castSucc, 0⟩)
    placed hc sampled ord kept r s
  calc
    _ = originalComparisonEquation P sign band mark (path top, x) i := by rw [atOne]
    _ = r.value := originalComparisonEquation_value (P := P) i r
    _ = s.value := eq
    _ = originalComparisonEquation P sign band mark (path bot, x) i :=
      (originalComparisonEquation_value (P := P) i s).symm
    _ = _ := by rw [atZero]

/-- An open product of the original readings forms the numerical
comparison equation as soon as the real unknown derivative satisfies
the uniform regularity test. The first-band equation uses the actual
holomorphic representatives. Source: `04-calculus.tex:839–855,889–925`. -/
theorem originalComparisonRoom (openU : IsOpen U) (y : ComplexSpace (n + k)) (hy : y ∈ U)
    (openV : IsOpen V) (convexU : Convex ℝ U) (convexV : Convex ℝ V)
    (covered : ∀ w ∈ U, ∀ x ∈ V, ∀ i,
      Nonempty (RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) mark (ordinaryGraphInput w x)))
    (J : ComplexSpace q ≃L[ℝ] ComplexSpace q)
    (regular : ∀ w ∈ U, ∀ x ∈ V,
      ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - J.symm.toContinuousLinearMap.comp
        (fderiv ℝ (fun v => originalComparisonEquation P sign band mark (w, v)) x)‖ ≤ (1 / 2 : ℝ)) :
    ∃ (E : ComplexTubeEquation (n + k) q)
      (chart : OriginalTubeChart F band (fun i => (P.equation i).raw sign ⟨band.castSucc, 0⟩) E),
      E.sourceDomain = U ∧ E.sourcePoint = y ∧ E.tube = U ×ˢ V ∧ E.linearization = J ∧ chart.lift = mark := by
  classical
  let first := if band.val = 0 then U else ∅
  have both (z : ComplexSpace (n + k) × ComplexSpace q) (hz : z ∈ U ×ˢ V) :=
    covered z.1 hz.1 z.2 hz.2
  let E : ComplexTubeEquation (n + k) q := {
    sourceDomain := U
    source_open := openU
    sourcePoint := y
    source_contains := hy
    tube := U ×ˢ V
    tube_open := openU.prod openV
    fiber_convex := by
      intro w hw
      simpa only [mem_prod, hw, true_and, setOf_mem_eq] using convexV
    equation := originalComparisonEquation P sign band mark
    smooth := originalComparisonEquation_smooth (P := P) both
    firstDomain := first
    first_open := by by_cases h : band.val = 0 <;> simp [first, h, openU]
    first_source := by by_cases h : band.val = 0 <;> simp [first, h]
    holomorphic := by
      by_cases h : band.val = 0
      · intro w hw
        exact originalComparisonEquation_first_analytic (P := P) h both w hw.1
      · simp [first, h]
    linearization := J
    derivative_close := fun w hw x hx => regular w hw x hx.2
  }
  refine ⟨E, { lift := mark, represented := ?_, first_domain := ?_, retained_room := ?_ }, rfl, rfl, rfl, rfl, rfl⟩
  · intro w x hw i
    obtain ⟨r⟩ := both (w, x) hw i
    exact ⟨r, originalComparisonEquation_value (P := P) i r⟩
  · intro h
    simp [E, first, h]
  · intro w z hw hz hord hfree x hx
    exact ⟨⟨hz, hx.2⟩, originalComparisonEquation_retained P convexU covered hw hz hx.2 hord hfree⟩

#print axioms originalComparisonEquation_retained
#print axioms originalComparisonRoom

end Hilbert16.CleanRoom
