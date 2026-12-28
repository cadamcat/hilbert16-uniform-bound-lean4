import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Analytic state dependence of the field rows
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/- Proof sketch. In the damped model `S.stateCenter = 0` (`S.damped_center h`). On the open set
where `‖E‖, ‖H‖ < S.profileRadius`, `‖v‖ < S.stateRadius` (and `η` fixed in the parameter ball)
the map `(E, H, v) ↦ S.field.value (Fin.append (Fin.append (Fin.append E H) (fun _ => v)) η)`
is analytic (`S.field` is analytic on its open domain; `S.larger_room`; composition with a
continuous affine map). A profile jet `complexProfileJet` is an iterated `fderiv` in the fast
directions applied to constant vectors, hence analytic on that open set
(`AnalyticOnNhd.fderiv`, iterated; compare `Pending/TreeWeightAnalytic.lean` and
`Pending/FieldTaylorAnalytic.lean`). Evaluate at zero fast profiles and divide by
`∏ (κ i)!`. -/

private theorem mixedAppendSliceContinuous (n p : ℕ) (η : ComplexSpace p) :
    Continuous (fun x : ComplexSpace n => Fin.append x η) := by
  let L : ComplexSpace n →L[ℂ] ComplexSpace (n + p) :=
    ContinuousLinearMap.pi (Fin.addCases
      (fun i => (ContinuousLinearMap.proj i : ComplexSpace n →L[ℂ] ℂ))
      (fun _ => 0))
  have happend (x : ComplexSpace n) : Fin.append x η = L x + Fin.append 0 η := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [Fin.append_left, Fin.append_right, L]
  have heq : (fun x : ComplexSpace n => Fin.append x η) =
      fun x => L x + Fin.append 0 η := funext happend
  rw [heq]
  exact L.continuous.add continuous_const

private theorem mixedAppendSliceAnalytic (n p : ℕ) (η : ComplexSpace p) :
    AnalyticOnNhd ℂ (fun x : ComplexSpace n => Fin.append x η) Set.univ := by
  intro x _
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [Fin.append_left]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) a).analyticAt x
  · simp only [Fin.append_right]
    exact analyticAt_const

private theorem mixedFderivAppendFixed {n p : ℕ}
    {f : ComplexSpace (n + p) → ℂ} (η : ComplexSpace p) (x : ComplexSpace n)
    (i : Fin n) (hf : DifferentiableAt ℂ f (Fin.append x η)) :
    fderiv ℂ (fun y => f (Fin.append y η)) x (Pi.single i (1 : ℂ)) =
      fderiv ℂ f (Fin.append x η) (Pi.single (Fin.castAdd p i) 1) := by
  let L : ComplexSpace n →L[ℂ] ComplexSpace (n + p) :=
    ContinuousLinearMap.pi (Fin.addCases
      (fun j => (ContinuousLinearMap.proj j : ComplexSpace n →L[ℂ] ℂ))
      (fun _ => 0))
  have happend (y : ComplexSpace n) : Fin.append y η = L y + Fin.append 0 η := by
    ext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;>
      simp [Fin.append_left, Fin.append_right, L]
  have hmap : HasFDerivAt (fun y : ComplexSpace n => Fin.append y η) L x := by
    have heq : (fun y : ComplexSpace n => Fin.append y η) =
        fun y => L y + Fin.append 0 η := funext happend
    rw [heq]
    exact L.hasFDerivAt.add_const (Fin.append 0 η)
  have hcomp := hf.hasFDerivAt.comp x hmap
  rw [show (fun y => f (Fin.append y η)) = f ∘ (fun y => Fin.append y η) from rfl,
    hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hsingle : L (Pi.single i (1 : ℂ)) = Pi.single (Fin.castAdd p i) 1 := by
    ext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · by_cases hik : k = i
      · subst k
        simp [L, Fin.append_left]
      · have hne : Fin.castAdd p k ≠ Fin.castAdd p i :=
          fun heq => hik (Fin.castAdd_inj.mp heq)
        simp [L, Fin.append_left, hik, hne]
    · have hne : Fin.natAdd n k ≠ Fin.castAdd p i := by
        intro heq
        have hv := congrArg Fin.val heq
        simp at hv
        omega
      simp [L, Fin.append_right, hne]
  rw [hsingle]

private theorem mixedComplexProfileJetAnalytic {n : ℕ} {U : Set (ComplexSpace n)}
    {f : ComplexSpace n → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ word : List (Fin n), AnalyticOnNhd ℂ (complexProfileJet word f) U := by
  intro word
  induction word with
  | nil => exact hf
  | cons i word ih =>
      have hderiv : AnalyticOnNhd ℂ (fderiv ℂ (complexProfileJet word f)) U := ih.fderiv
      exact (ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ))).comp_analyticOnNhd hderiv

private theorem mixedComplexProfileJetAppendSlice {n p : ℕ}
    {f : ComplexSpace (n + p) → ℂ} {U : Set (ComplexSpace (n + p))}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (η : ComplexSpace p) :
    ∀ (word : List (Fin n)) (x : ComplexSpace n), Fin.append x η ∈ U →
      complexProfileJet word (fun y => f (Fin.append y η)) x =
        complexProfileJet (word.map (Fin.castAdd p)) f (Fin.append x η) := by
  intro word
  induction word with
  | nil => intro x hx; rfl
  | cons i word ih =>
      intro x hx
      let V : Set (ComplexSpace n) := {y | Fin.append y η ∈ U}
      have hV : IsOpen V := hU.preimage (mixedAppendSliceContinuous n p η)
      have htail : AnalyticOnNhd ℂ
          (complexProfileJet (word.map (Fin.castAdd p)) f) U :=
        mixedComplexProfileJetAnalytic hf (word.map (Fin.castAdd p))
      have hev : complexProfileJet word (fun y => f (Fin.append y η)) =ᶠ[𝓝 x]
          fun y => complexProfileJet (word.map (Fin.castAdd p)) f (Fin.append y η) := by
        filter_upwards [hV.mem_nhds hx] with y hy
        exact ih y hy
      change fderiv ℂ (complexProfileJet word (fun y => f (Fin.append y η))) x
          (Pi.single i (1 : ℂ)) =
        fderiv ℂ (complexProfileJet (word.map (Fin.castAdd p)) f)
          (Fin.append x η) (Pi.single (Fin.castAdd p i) (1 : ℂ))
      rw [hev.fderiv_eq]
      exact mixedFderivAppendFixed η x i
        ((htail (Fin.append x η) hx).differentiableAt)

private theorem mixedAppendZeroRight (n : ℕ) (x : ComplexSpace n) :
    Fin.append x (0 : ComplexSpace 0) = x := by
  have h0 : (0 : ComplexSpace 0) = Fin.elim0 := Subsingleton.elim _ _
  rw [h0, Fin.append_elim0]
  funext i
  simp

private theorem mixedProfileTaylorCoefficientZero {n : ℕ} (μ : Fin n → ℕ)
    (f : ComplexSpace n → ℂ) :
    profileTaylorCoefficient (p := 0) μ f 0 =
      complexProfileJet ((List.finRange n).flatMap fun i => List.replicate (μ i) i) f 0 /
        ∏ i : Fin n, ((μ i).factorial : ℂ) := by
  unfold profileTaylorCoefficient
  have hslice : (fun x : ComplexSpace n => f (Fin.append x (0 : ComplexSpace 0))) = f := by
    funext x
    rw [mixedAppendZeroRight n x]
  rw [hslice]

private theorem mixedFastCoordinatesAppend {l r : ℕ} (x : ComplexSpace (l + r)) :
    Fin.append (fun i : Fin l => x (Fin.castAdd r i))
      (fun i : Fin r => x (Fin.natAdd l i)) = x := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]

private theorem mixedFastZeroAppend {l r : ℕ} :
    Fin.append (0 : ComplexSpace l) (0 : ComplexSpace r) =
      (0 : ComplexSpace (l + r)) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]

/-- In the damped model every field row is analytic in the state on the state disc. -/
theorem mixedChartField_state_analytic (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) (κ : MixedFastIndex S) :
    AnalyticOnNhd ℂ (mixedChartField S η κ) (Metric.ball 0 S.stateRadius) := by
  let n := S.left.count + S.right.count
  let word := (List.finRange n).flatMap fun i => List.replicate (κ i) i
  let fullWord := word.map (Fin.castAdd 1)
  let denominator := ∏ i : Fin n, ((κ i).factorial : ℂ)
  let slice : ComplexSpace (n + 1) → ℂ := fun y => S.field.value (Fin.append y η)
  let U : Set (ComplexSpace (n + 1)) := {y | Fin.append y η ∈ S.field.domain}
  let statePoint : ℂ → ComplexSpace (n + 1) :=
    fun v => Fin.append (0 : ComplexSpace n) (fun _ : Fin 1 => v)
  let profileSlice : ℂ → ComplexSpace n → ℂ := fun v E =>
    S.field.value (Fin.append (Fin.append
      (Fin.append (fun i => E (Fin.castAdd S.right.count i))
        (fun i => E (Fin.natAdd S.left.count i)))
      (fun _ : Fin 1 => v)) η)
  have hUopen : IsOpen U := by
    exact S.field.domain_open.preimage
      (mixedAppendSliceContinuous (n + 1) S.ordinaryDimension η)
  have hsliceAnalytic : AnalyticOnNhd ℂ slice U := by
    exact S.field.analytic.comp
      ((mixedAppendSliceAnalytic (n + 1) S.ordinaryDimension η).mono (Set.subset_univ _))
      (by intro y hy; exact hy)
  have hjetAnalytic : AnalyticOnNhd ℂ (complexProfileJet fullWord slice) U :=
    mixedComplexProfileJetAnalytic hsliceAnalytic fullWord
  have hstatePointAnalytic : AnalyticOnNhd ℂ statePoint (Metric.ball 0 S.stateRadius) := by
    intro v hv
    refine AnalyticAt.pi fun i => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact analyticAt_const
    · simp only [Fin.append_right]
      exact analyticAt_id
  have hstatePointMem : ∀ v ∈ Metric.ball (0 : ℂ) S.stateRadius, statePoint v ∈ U := by
    intro v hv
    have hv' : ‖v - (S.stateCenter : ℂ)‖ < S.stateRadius := by
      have hc : S.stateCenter = 0 := S.damped_center h
      simpa [hc, Metric.mem_ball, dist_eq_norm] using hv
    have hroom := S.larger_room (0 : ComplexSpace S.left.count)
      (0 : ComplexSpace S.right.count) v η
      (by simpa using S.profileRadius_positive)
      (by simpa using S.profileRadius_positive) hv' hη
    have hzero := mixedFastZeroAppend (l := S.left.count) (r := S.right.count)
    have hpoint : Fin.append (Fin.append (Fin.append (0 : ComplexSpace S.left.count)
        (0 : ComplexSpace S.right.count)) (fun _ : Fin 1 => v)) η =
      Fin.append (statePoint v) η := by
      rw [hzero]
    change Fin.append (statePoint v) η ∈ S.field.domain
    rw [← hpoint]
    exact hroom
  have hcomposed : AnalyticOnNhd ℂ
      (fun v => complexProfileJet fullWord slice (statePoint v))
      (Metric.ball 0 S.stateRadius) := hjetAnalytic.comp hstatePointAnalytic hstatePointMem
  have hresult : AnalyticOnNhd ℂ
      (fun v => complexProfileJet fullWord slice (statePoint v) / denominator)
      (Metric.ball 0 S.stateRadius) := hcomposed.div_const (c := denominator)
  apply hresult.congr Metric.isOpen_ball
  intro v hv
  have hjet := mixedComplexProfileJetAppendSlice hUopen hsliceAnalytic
      (fun _ : Fin 1 => v) word (0 : ComplexSpace n) (hstatePointMem v hv)
  have hprofileSlice : profileSlice v =
      (fun E : ComplexSpace n => slice (Fin.append E (fun _ : Fin 1 => v))) := by
    funext E
    dsimp [profileSlice, slice]
    rw [mixedFastCoordinatesAppend E]
  have hcoeff : mixedChartField S η κ v =
      complexProfileJet fullWord slice (statePoint v) / denominator := by
    change profileTaylorCoefficient (p := 0) κ (profileSlice v) 0 = _
    rw [mixedProfileTaylorCoefficientZero]
    rw [hprofileSlice]
    simpa [word, fullWord, denominator, statePoint] using
      congrArg (fun z : ℂ => z / denominator) hjet
  exact hcoeff.symm

end Hilbert16.MixedLayers
