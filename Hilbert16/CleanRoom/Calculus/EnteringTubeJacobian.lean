import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTrialResidualBound
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.LocalTubeSheets
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagCalculus.TubeComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.LimitingComplexJacobian
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.SegmentTrials
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SheetService
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TubeRootWith
import Hilbert16.TerminalModels.RealFactorCharts
/-! # The common Jacobian bound on a served sheet segment

In the comparison tube the old marked raws are the actual equation.
Its derivative in the unknowns gives the Jacobian bound at the
points of both sheets and of the segment between them.
Source: `04-calculus.tex:825–855,889–939,943–977,1060–1084`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

/-- A complex linearization extending the real limiting one is the
fixed complexified limiting Jacobian. -/
theorem eq_limitingJacobian (J : ComplexSpace q ≃L[ℂ] ComplexSpace q)
    (real : ∀ v : Space q, J (fun j => (v j : ℂ)) = fun j => (squareRealLinearization P v j : ℂ)) :
    J = limitingComplexJacobian (squareRealLinearization P) := by
  ext x j
  let a : Space q := fun i => (x i).re
  let b : Space q := fun i => (x i).im
  have split : (fun i => (a i : ℂ)) + Complex.I • (fun i => (b i : ℂ)) = x := by
    funext l
    change (↑(x l).re : ℂ) + Complex.I * (↑(x l).im : ℂ) = x l
    rw [mul_comm Complex.I]
    exact Complex.re_add_im (x l)
  have realEq (v : Space q) : J (fun i => (v i : ℂ)) =
      limitingComplexJacobian (squareRealLinearization P) (fun i => (v i : ℂ)) := by
    rw [real v]
    exact (limitingComplexJacobian_real (squareRealLinearization P) v).symm
  have ra := realEq a
  have rb := realEq b
  have same : J x = limitingComplexJacobian (squareRealLinearization P) x := by
    calc
      J x = J ((fun i => (a i : ℂ)) + Complex.I • (fun i => (b i : ℂ))) := congrArg J split.symm
      _ = limitingComplexJacobian (squareRealLinearization P) ((fun i => (a i : ℂ)) + Complex.I • (fun i => (b i : ℂ))) := by
        rw [map_add, map_smul, ra, rb, map_add, map_smul]
      _ = limitingComplexJacobian (squareRealLinearization P) x :=
        congrArg (limitingComplexJacobian (squareRealLinearization P)) split
  exact congrFun same j

/-- At every point of the old comparison tube, the equation in the
unknowns has the same derivative as the actual marked raw germs. -/
theorem equationsClose_of_localTube {E : ComplexTubeEquation (n + k) q} {sign : Bool} {j : Fin m}
    (L : LocalTubeChart P sign j E) {y : ComplexSpace (n + k)} {x : ComplexSpace q}
    (source : y ∈ E.sourceDomain) (room : (y, x) ∈ E.tube)
    (linear : E.linearization = limitJacobian P) :
    EquationsClose P (limitJacobian P) sign j L.lift (ordinaryGraphInput y x) := by
  intro r
  let f : ComplexSpace ((n + q) + k) → ComplexSpace q := fun w i =>
    ((P.equation i).raw sign ⟨j.castSucc, 0⟩).value (r i).representative w
  have plane : HasFDerivAt (ordinaryGraphInput y) (unknownInclusion n k q) x := by
    simpa only [inclusions_add] using ((unknownInclusion n k q).hasFDerivAt (x := x)).const_add (sourceInclusion n k q y)
  have fDiff : DifferentiableAt ℝ f (ordinaryGraphInput y x) := differentiableAt_pi.mpr fun i =>
    (LiftedBound.smooth_value _ (r i)).differentiableAt (by simp)
  have within : ∀ᶠ v in 𝓝 x, (y, v) ∈ E.tube :=
    (E.tube_open.preimage (continuous_const.prodMk continuous_id)).mem_nhds room
  have domain (i : Fin q) : ∀ᶠ v in 𝓝 x,
      ordinaryGraphInput y v ∈ ((P.equation i).raw sign ⟨j.castSucc, 0⟩).domain (r i).representative :=
    plane.continuousAt.eventually_mem
      ((((P.equation i).raw sign ⟨j.castSucc, 0⟩).domain_open (r i).representative).mem_nhds (r i).contains)

  have agree : (fun v => E.equation (y, v)) =ᶠ[𝓝 x] fun v => f (ordinaryGraphInput y v) := by
    filter_upwards [within, Filter.eventually_all.mpr domain] with v hv dom
    funext i
    exact L.representative_value i (r i).representative (r i).same_lift hv (dom i)
  have derivative :
      fderiv ℝ (fun v => E.equation (y, v)) x =
        (fderiv ℝ f (ordinaryGraphInput y x)).comp (unknownInclusion n k q) :=
    ((fDiff.hasFDerivAt.comp x plane).congr_of_eventuallyEq agree).fderiv
  simpa only [linear, derivative] using E.derivative_close y source x room

/-- The higher Taylor ball supplied by the tube certificate pays
the limiting Jacobian bound at the exact old mark on all its points. -/
theorem equationsClose_of_tubeRoot {W : PacketRequest m n k b}
    {branch : Space (n + k) → Space q} {test : PacketTest F n b W} {sign : Bool} {j : Fin m} {z : ℂ}
    {mark : Tag} {N broad : ℕ} {broadRadius C : ℝ} {value : ComplexSpace (n + k) → ComplexSpace q}
    (h : TubeRootWith S branch (squareRealLinearization P) test sign j z mark N broad broadRadius C value)
    {x : ComplexSpace q} (inside : ‖x - branchTaylor branch test (N - 1) z‖ ≤ |z.im| ^ broad) :
    EquationsClose P (limitJacobian P) sign j mark (ordinaryGraphInput (test.input z) x) := by
  obtain ⟨E, jacobian, trial, residual, root, chart, source, ball_, linear, real, reference, anchor, height,
    size, small, germ, ⟨L, lift⟩, wide⟩ := h
  have same : E.linearization = limitJacobian P := by
    rw [linear, eq_limitingJacobian jacobian real, limitJacobian]
  rw [← lift]
  exact equationsClose_of_localTube L source (wide x inside) same

/-- Once both values lie in the same higher Taylor ball, the Jacobian
bound holds along their entire interpolation segment. -/
theorem equationsClose_on_tube_segment {W : PacketRequest m n k b}
    {branch : Space (n + k) → Space q} {test : PacketTest F n b W} {sign : Bool} {j : Fin m} {z : ℂ}
    {mark : Tag} {N broad : ℕ} {broadRadius C : ℝ} {value : ComplexSpace (n + k) → ComplexSpace q}
    (h : TubeRootWith S branch (squareRealLinearization P) test sign j z mark N broad broadRadius C value)
    {x₀ x₁ : ComplexSpace q} (first : ‖x₀ - branchTaylor branch test (N - 1) z‖ ≤ |z.im| ^ broad)
    (last : ‖x₁ - branchTaylor branch test (N - 1) z‖ ≤ |z.im| ^ broad)
    {t : ℝ} (between : t ∈ Icc (0 : ℝ) 1) :
    EquationsClose P (limitJacobian P) sign j mark (ordinaryGraphInput (test.input z) (segmentAt x₀ x₁ t)) := by
  let center := branchTaylor branch test (N - 1) z
  have simplex : segmentAt x₀ x₁ t - center = (1 - t) • (x₀ - center) + t • (x₁ - center) := by
    simp only [segmentAt, sub_smul, one_smul, smul_sub]
    abel
  have sum : ‖segmentAt x₀ x₁ t - center‖ ≤ |z.im| ^ broad := calc
    _ ≤ (1 - t) * ‖x₀ - center‖ + t * ‖x₁ - center‖ := by
      rw [simplex]
      exact (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr between.2), Real.norm_of_nonneg between.1])
    _ ≤ (1 - t) * |z.im| ^ broad + t * |z.im| ^ broad :=
      add_le_add (mul_le_mul_of_nonneg_left first (sub_nonneg.mpr between.2)) (mul_le_mul_of_nonneg_left last between.1)
    _ = _ := by ring
  exact equationsClose_of_tubeRoot h sum

#print axioms eq_limitingJacobian
#print axioms equationsClose_of_localTube
#print axioms equationsClose_of_tubeRoot
#print axioms equationsClose_on_tube_segment

end Hilbert16.CleanRoom.Series
