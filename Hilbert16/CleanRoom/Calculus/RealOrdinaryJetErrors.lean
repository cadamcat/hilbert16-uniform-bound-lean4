import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RealOrdinaryDerivative
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.EliminationCenterPackages.Pending.IteratedFDerivPartials
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.ImplicitRoots.Contraction
/-! # Comparison of full ordinary jets through actual first partials -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots
open scoped Topology ContDiff

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem realAppend_analytic (w : Space k) (t : Space n) :
    AnalyticAt ℝ (fun u : Space n => Fin.append u w) t := by
  let L := appendL ℝ ℝ n k
  let place : Space n → Space n × Space k := fun u => (u, w)
  have analytic : AnalyticAt ℝ place t := analyticAt_id.prod analyticAt_const
  have h := (L.analyticAt (place t)).comp analytic
  simpa only [L, place, Function.comp_def, appendL_apply] using h

private theorem fixedFreePartial (f : Space (n + k) → ℝ) (w : Space k) (t : Space n)
    (diff : DifferentiableAt ℝ f (Fin.append t w)) (j : Fin n) :
    ambientJet [j] (fun u => f (Fin.append u w)) t =
      fderiv ℝ f (Fin.append t w) (Pi.single (Fin.castAdd k j) 1) := by
  let inject : Space n →L[ℝ] Space (n + k) :=
    (appendL ℝ ℝ n k).comp (ContinuousLinearMap.inl ℝ _ _)
  have appendDerivative : HasFDerivAt (fun u => Fin.append u w) inject t := by
    simpa only [inject, Function.comp_def, appendL_apply] using
      (appendL ℝ ℝ n k).hasFDerivAt.comp t (hasFDerivAt_prodMk_left t w)
  have chain := (diff.hasFDerivAt.comp t appendDerivative).fderiv
  have hdir : inject (Pi.single j (1 : ℝ)) = Pi.single (Fin.castAdd k j) 1 := by
    change appendL ℝ ℝ n k (Pi.single j 1, 0) = _
    rw [appendL_apply]
    funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · by_cases eq : i = j <;> simp [eq, Pi.single_apply]
    · have h : Fin.natAdd n i ≠ Fin.castAdd k j := by
        intro same
        have val := congrArg Fin.val same
        simp only [Fin.val_natAdd, Fin.val_castAdd] at val
        omega
      simp [Pi.single_apply, h]
  change fderiv ℝ (f ∘ fun u => Fin.append u w) t (Pi.single j 1) = _
  rw [chain, ContinuousLinearMap.comp_apply, hdir]

/-- At fixed independent free inputs, the error of one higher ordinary
jet is bounded by the errors of the actual first derivative fields.
Source: `04-calculus.tex:356–402,561–586`. -/
theorem ordinaryJetError_succ (P : RealPacketField Tag F n b) (order : ℕ)
    (D : Fin n → RealPacketField Tag F n b)
    (restrict : ∀ j, (D j).core.realDomain ⊆ P.core.realDomain)
    (values : ∀ j x, x ∈ (D j).core.realDomain →
      (D j).value x = fderiv ℝ P.value x (Pi.single (Fin.castAdd k j) 1))
    (limit : Space n → ℝ) (x : Space (n + k)) (old : x ∈ P.core.realDomain)
    (actual : ∀ j, x ∈ (D j).core.realDomain) (analytic : AnalyticAt ℝ limit (P.ordinaryInput x)) :
    ‖P.ordinaryJet (order + 1) x - iteratedFDeriv ℝ (order + 1) limit (P.ordinaryInput x)‖ ≤
      ∑ j : Fin n, ‖(D j).ordinaryJet order x -
        iteratedFDeriv ℝ order (ambientJet [j] limit) (P.ordinaryInput x)‖ := by
  let t := P.ordinaryInput x
  let w := P.freeInput x
  let slice := fun u => P.value (Fin.append u w)
  have placed : Fin.append t w = x := Fin.append_castAdd_natAdd
  have sliceAnalytic : AnalyticAt ℝ slice t := by
    have oldAnalytic : AnalyticAt ℝ P.value (Fin.append t w) := by
      simpa only [placed] using P.analytic x old
    exact AnalyticAt.comp oldAnalytic (realAppend_analytic w t)
  have fieldJet (j : Fin n) : (D j).ordinaryJet order x =
      iteratedFDeriv ℝ order (ambientJet [j] slice) t := by
    change iteratedFDeriv ℝ order (fun u => (D j).value (Fin.append u w)) t = _
    have atPoint : Fin.append t w ∈ (D j).core.realDomain := by
      simpa only [placed] using actual j
    have near := (realAppend_analytic w t).continuousAt.eventually
      ((D j).core.realDomain_open.mem_nhds atPoint)
    have same : (fun u => (D j).value (Fin.append u w)) =ᶠ[𝓝 t] ambientJet [j] slice := by
      filter_upwards [near] with a ha
      rw [values j _ ha]
      exact (fixedFreePartial P.value w a (P.analytic _ (restrict j ha)).differentiableAt j).symm
    exact (same.iteratedFDeriv ℝ order).eq_of_nhds
  let error := slice - limit
  have errorJet : P.ordinaryJet (order + 1) x - iteratedFDeriv ℝ (order + 1) limit t =
      iteratedFDeriv ℝ (order + 1) error t := by
    change iteratedFDeriv ℝ (order + 1) slice t - iteratedFDeriv ℝ (order + 1) limit t = _
    exact (iteratedFDeriv_sub_apply (i := order + 1) sliceAnalytic.contDiffAt analytic.contDiffAt).symm
  have partialError (j : Fin n) :
      iteratedFDeriv ℝ order (ambientJet [j] error) t =
        (D j).ordinaryJet order x - iteratedFDeriv ℝ order (ambientJet [j] limit) t := by
    have eq : ambientJet [j] error =ᶠ[𝓝 t] fun u => ambientJet [j] slice u - ambientJet [j] limit u := by
      filter_upwards [sliceAnalytic.eventually_analyticAt, analytic.eventually_analyticAt] with u hu hv
      change fderiv ℝ (slice - limit) u (Pi.single j 1) =
        fderiv ℝ slice u (Pi.single j 1) - fderiv ℝ limit u (Pi.single j 1)
      rw [fderiv_sub hu.differentiableAt hv.differentiableAt]
      rfl
    rw [(eq.iteratedFDeriv ℝ order).eq_of_nhds, fieldJet]
    exact iteratedFDeriv_sub_apply (i := order)
      (Hilbert16.EliminationCharts.analyticAt_ambientJet sliceAnalytic [j]).contDiffAt
      (Hilbert16.EliminationCharts.analyticAt_ambientJet analytic [j]).contDiffAt
  rw [errorJet]
  have bound : ‖iteratedFDeriv ℝ (order + 1) error t‖ ≤
      ∑ j : Fin n, ‖iteratedFDeriv ℝ order (ambientJet [j] error) t‖ :=
    Hilbert16.EliminationCenterPackages.norm_iteratedFDeriv_succ_le_partials
      (sliceAnalytic.sub analytic) order
  simpa only [partialError] using bound

#print axioms ordinaryJetError_succ

end Hilbert16.CleanRoom
