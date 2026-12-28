import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.InputCount
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedEventCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.TreeMajorant
/-!
# Analyticity of ordered tree weights
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Filter
open scoped Topology

private def mixedAppendLeftCLM (n p : ℕ) :
    ComplexSpace n →L[ℂ] ComplexSpace (n + p) :=
  ContinuousLinearMap.pi (Fin.addCases
    (fun i => (ContinuousLinearMap.proj i : ComplexSpace n →L[ℂ] ℂ))
    (fun _ => 0))

private theorem mixedAppendLeftCLM_apply (n p : ℕ) (x : ComplexSpace n) :
    mixedAppendLeftCLM n p x = Fin.append x 0 := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [mixedAppendLeftCLM]

private theorem mixedAppendLeftCLM_single (n p : ℕ) (i : Fin n) :
    mixedAppendLeftCLM n p (Pi.single i (1 : ℂ)) =
      Pi.single (Fin.castAdd p i) 1 := by
  rw [mixedAppendLeftCLM_apply]
  ext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · by_cases h : k = i
    · subst k
      simp [Fin.append_left]
    · have hne : Fin.castAdd p k ≠ Fin.castAdd p i :=
        fun heq => h (Fin.castAdd_inj.mp heq)
      simp [Fin.append_left, h, hne]
  · have hne : Fin.natAdd n k ≠ Fin.castAdd p i := by
      intro heq
      have hv := congrArg Fin.val heq
      simp at hv
      omega
    simp [Fin.append_right, hne]

private theorem mixed_append_slice_continuous (n p : ℕ) (η : ComplexSpace p) :
    Continuous (fun x : ComplexSpace n => Fin.append x η) := by
  have heq : (fun x : ComplexSpace n => Fin.append x η) =
      fun x => mixedAppendLeftCLM n p x + Fin.append 0 η := by
    funext x
    rw [mixedAppendLeftCLM_apply]
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]
  rw [heq]
  exact (mixedAppendLeftCLM n p).continuous.add continuous_const

private theorem mixed_append_slice_analytic (n p : ℕ) (η : ComplexSpace p) :
    AnalyticOnNhd ℂ (fun x : ComplexSpace n => Fin.append x η) Set.univ := by
  intro x _
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [Fin.append_left]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) a).analyticAt x
  · simp only [Fin.append_right]
    exact analyticAt_const

private theorem mixed_fderiv_append_fixed {n p : ℕ}
    {f : ComplexSpace (n + p) → ℂ} (η : ComplexSpace p) (x : ComplexSpace n)
    (i : Fin n) (hf : DifferentiableAt ℂ f (Fin.append x η)) :
    fderiv ℂ (fun y => f (Fin.append y η)) x (Pi.single i 1) =
      fderiv ℂ f (Fin.append x η) (Pi.single (Fin.castAdd p i) 1) := by
  let L := mixedAppendLeftCLM n p
  have happend (y : ComplexSpace n) : Fin.append y η = L y + Fin.append 0 η := by
    rw [show L = mixedAppendLeftCLM n p from rfl, mixedAppendLeftCLM_apply]
    ext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;>
      simp [Fin.append_left, Fin.append_right]
  have hmap : HasFDerivAt (fun y : ComplexSpace n => Fin.append y η) L x := by
    have heq : (fun y : ComplexSpace n => Fin.append y η) = fun y => L y + Fin.append 0 η :=
      funext happend
    rw [heq]
    exact L.hasFDerivAt.add_const (Fin.append 0 η)
  have hcomp := hf.hasFDerivAt.comp x hmap
  rw [show (fun y => f (Fin.append y η)) = f ∘ (fun y => Fin.append y η) from rfl,
    hcomp.fderiv, ContinuousLinearMap.comp_apply, mixedAppendLeftCLM_single]

private theorem mixed_fderiv_translate {n : ℕ} {f : ComplexSpace n → ℂ}
    (c x : ComplexSpace n) (i : Fin n)
    (hf : DifferentiableAt ℂ f (x + c)) :
    fderiv ℂ (fun y => f (y + c)) x (Pi.single i 1) =
      fderiv ℂ f (x + c) (Pi.single i 1) := by
  have hmap : HasFDerivAt (fun y : ComplexSpace n => y + c)
      (ContinuousLinearMap.id ℂ (ComplexSpace n)) x := by
    simpa using (ContinuousLinearMap.id ℂ (ComplexSpace n)).hasFDerivAt.add_const c
  have hcomp := hf.hasFDerivAt.comp x hmap
  rw [show (fun y => f (y + c)) = f ∘ (fun y => y + c) from rfl,
    hcomp.fderiv, ContinuousLinearMap.comp_apply]
  simp

private theorem mixed_complexProfileJet_analytic {n : ℕ} {U : Set (ComplexSpace n)}
    {f : ComplexSpace n → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ word : List (Fin n), AnalyticOnNhd ℂ (complexProfileJet word f) U := by
  intro word
  induction word with
  | nil => exact hf
  | cons i word ih =>
      have hderiv : AnalyticOnNhd ℂ (fderiv ℂ (complexProfileJet word f)) U := ih.fderiv
      have hpartial :=
        (ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ))).comp_analyticOnNhd hderiv
      exact hpartial

private theorem mixed_complexProfileJet_translate {n : ℕ} {f : ComplexSpace n → ℂ}
    {U : Set (ComplexSpace n)} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (c : ComplexSpace n) :
    ∀ (word : List (Fin n)) (x : ComplexSpace n), x + c ∈ U →
      complexProfileJet word (fun y => f (y + c)) x = complexProfileJet word f (x + c) := by
  intro word
  induction word with
  | nil => intro x hx; rfl
  | cons i word ih =>
      intro x hx
      let V : Set (ComplexSpace n) := {y | y + c ∈ U}
      have hV : IsOpen V := hU.preimage (continuous_id.add continuous_const)
      have hxV : x ∈ V := hx
      have htail : AnalyticOnNhd ℂ (complexProfileJet word f) U :=
        mixed_complexProfileJet_analytic hf word
      have hev : complexProfileJet word (fun y => f (y + c)) =ᶠ[𝓝 x]
          fun y => complexProfileJet word f (y + c) := by
        filter_upwards [hV.mem_nhds hxV] with y hy
        exact ih y hy
      change fderiv ℂ (complexProfileJet word (fun y => f (y + c))) x
          (Pi.single i (1 : ℂ)) =
        fderiv ℂ (complexProfileJet word f) (x + c) (Pi.single i (1 : ℂ))
      rw [hev.fderiv_eq]
      exact mixed_fderiv_translate c x i
        ((htail (x + c) hx).differentiableAt)

private theorem mixed_complexProfileJet_append_slice {n p : ℕ}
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
      have hV : IsOpen V := hU.preimage (mixed_append_slice_continuous n p η)
      have htail : AnalyticOnNhd ℂ
          (complexProfileJet (word.map (Fin.castAdd p)) f) U :=
        mixed_complexProfileJet_analytic hf (word.map (Fin.castAdd p))
      have hev : complexProfileJet word (fun y => f (Fin.append y η)) =ᶠ[𝓝 x]
          fun y => complexProfileJet (word.map (Fin.castAdd p)) f (Fin.append y η) := by
        filter_upwards [hV.mem_nhds hx] with y hy
        exact ih y hy
      change fderiv ℂ (complexProfileJet word (fun y => f (Fin.append y η))) x
          (Pi.single i (1 : ℂ)) =
        fderiv ℂ (complexProfileJet (word.map (Fin.castAdd p)) f)
          (Fin.append x η) (Pi.single (Fin.castAdd p i) (1 : ℂ))
      rw [hev.fderiv_eq]
      exact mixed_fderiv_append_fixed η x i
        ((htail (Fin.append x η) hx).differentiableAt)

private theorem mixed_state_analyticAt (S : MixedSpec) (x : MixedCoefficientPoint S) :
    AnalyticAt ℂ (fun y : MixedCoefficientPoint S => y.2.2.1) x := by
  let L₁ : MixedCoefficientPoint S →L[ℂ]
      (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension)) :=
    ContinuousLinearMap.snd ℂ _ _
  let L₂ : (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension)) →L[ℂ]
      (ℂ × ComplexSpace S.ordinaryDimension) := ContinuousLinearMap.snd ℂ _ _
  let L₃ : (ℂ × ComplexSpace S.ordinaryDimension) →L[ℂ] ℂ :=
    ContinuousLinearMap.fst ℂ _ _
  have h := (L₃.comp (L₂.comp L₁)).analyticAt x
  convert h using 1 <;> rfl

private theorem mixed_parameter_coordinate_analyticAt (S : MixedSpec)
    (j : Fin S.ordinaryDimension) (x : MixedCoefficientPoint S) :
    AnalyticAt ℂ (fun y : MixedCoefficientPoint S => y.2.2.2 j) x := by
  let L₁ : MixedCoefficientPoint S →L[ℂ]
      (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension)) :=
    ContinuousLinearMap.snd ℂ _ _
  let L₂ : (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension)) →L[ℂ]
      (ℂ × ComplexSpace S.ordinaryDimension) := ContinuousLinearMap.snd ℂ _ _
  let L₃ : (ℂ × ComplexSpace S.ordinaryDimension) →L[ℂ]
      ComplexSpace S.ordinaryDimension := ContinuousLinearMap.snd ℂ _ _
  let L₄ : ComplexSpace S.ordinaryDimension →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have h := (L₄.comp (L₃.comp (L₂.comp L₁))).analyticAt x
  convert h using 1 <;> rfl

private theorem mixed_fast_coordinate_analyticAt (S : MixedSpec)
    (i : Fin (S.left.count + S.right.count)) (x : MixedCoefficientPoint S) :
    AnalyticAt ℂ (fun y : MixedCoefficientPoint S => Fin.append y.1 y.2.1 i) x := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have h₂ : AnalyticAt ℂ (fun y : MixedCoefficientPoint S => y.1 j) x :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin S.left.count => ℂ) j).comp
        (ContinuousLinearMap.fst ℂ _ _)).analyticAt x
    simpa [Fin.append_left] using h₂
  · have h₂ : AnalyticAt ℂ (fun y : MixedCoefficientPoint S => y.2.1 j) x :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin S.right.count => ℂ) j).comp
        ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt x
    simpa [Fin.append_right] using h₂

private theorem mixed_append_zero_right (n : ℕ) (y : ComplexSpace n) :
    Fin.append y (0 : ComplexSpace 0) = y := by
  have h0 : (0 : ComplexSpace 0) = Fin.elim0 := Subsingleton.elim _ _
  rw [h0, Fin.append_elim0]
  funext i
  simp

private theorem mixed_profileTaylorCoefficient_zero {n : ℕ} (μ : Fin n → ℕ)
    (f : ComplexSpace n → ℂ) :
    profileTaylorCoefficient (p := 0) μ f 0 =
      complexProfileJet ((List.finRange n).flatMap fun i => List.replicate (μ i) i) f 0 /
        ∏ i : Fin n, ((μ i).factorial : ℂ) := by
  unfold profileTaylorCoefficient
  have hslice : (fun X : ComplexSpace n => f (Fin.append X (0 : ComplexSpace 0))) = f := by
    funext X
    rw [mixed_append_zero_right]
  rw [hslice]

private def mixedEventProfileBase (S : MixedSpec) (state : ℂ) :
    ComplexSpace (S.left.count + S.right.count + 1) :=
  Fin.append (0 : ComplexSpace (S.left.count + S.right.count))
    (fun _ : Fin 1 => state)

private def mixedEventProfileArgument (S : MixedSpec) (state : ℂ)
    (y : ComplexSpace (S.left.count + S.right.count + 1)) :
    ComplexSpace (S.left.count + S.right.count + 1) :=
  Fin.append
    (Fin.append
      (fun i => y (Fin.castAdd 1 (Fin.castAdd S.right.count i)))
      (fun i => y (Fin.castAdd 1 (Fin.natAdd S.left.count i))))
    (fun _ : Fin 1 => state + y (Fin.last (S.left.count + S.right.count)))

private def mixedEventBasePoint (S : MixedSpec) (x : MixedCoefficientPoint S) :
    ComplexSpace (S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append (mixedEventProfileBase S
    (if S.damped then 0 else x.2.2.1)) x.2.2.2

private theorem mixedEventProfileArgument_eq (S : MixedSpec) (state : ℂ)
    (y : ComplexSpace (S.left.count + S.right.count + 1)) :
    mixedEventProfileArgument S state y = y + mixedEventProfileBase S state := by
  unfold mixedEventProfileArgument mixedEventProfileBase
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  · have hj : j = 0 := Fin.eq_zero j
    subst j
    have hlast : Fin.last (S.left.count + S.right.count) =
        Fin.natAdd (S.left.count + S.right.count) (0 : Fin 1) := by
      ext
      simp [Fin.last]
    rw [hlast]
    simp [Fin.append_right, add_comm]

private theorem mixedEventBasePoint_analytic (S : MixedSpec) :
    AnalyticOnNhd ℂ (mixedEventBasePoint S) Set.univ := by
  intro x _
  unfold mixedEventBasePoint mixedEventProfileBase
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · refine Fin.addCases (fun _ => ?_) (fun _ => ?_) k
      · simp only [Fin.append_left]
        exact analyticAt_const
      · simpa [Fin.append_left, Fin.append_right] using
          (analyticAt_const : AnalyticAt ℂ (fun _ : MixedCoefficientPoint S => (0 : ℂ)) x)
    · by_cases hd : S.damped
      · simpa [hd, Fin.append_right] using
          (analyticAt_const : AnalyticAt ℂ (fun _ : MixedCoefficientPoint S => (0 : ℂ)) x)
      · simpa [hd, Fin.append_right] using mixed_state_analyticAt S x
  · simpa [Fin.append_right] using mixed_parameter_coordinate_analyticAt S j x

private theorem mixedEventBasePoint_mem (S : MixedSpec)
    {amplitude inputRadius parameterRadius : ℝ}
    (ha : 0 < amplitude) (ha' : 16 * amplitude < S.profileRadius)
    (hi : 0 < inputRadius) (hi' : 16 * inputRadius < S.stateRadius)
    (hp : 0 < parameterRadius) (hp' : 16 * parameterRadius < S.parameterRadius)
    {x : MixedCoefficientPoint S}
    (hx : x ∈ mixedCoefficientBox S (4 * amplitude) (4 * inputRadius)
      (4 * parameterRadius)) :
    mixedEventBasePoint S x ∈ S.field.domain := by
  rcases hx with ⟨_, _, hstate, hparameter⟩
  have hprofile : 0 < S.profileRadius := S.profileRadius_positive
  have hstateRoom :
      ‖(if S.damped then (0 : ℂ) else x.2.2.1) - (S.stateCenter : ℂ)‖ < S.stateRadius := by
    by_cases hd : S.damped
    · have hc := S.damped_center hd
      simp [hd, hc, S.stateRadius_positive]
    · simpa [hd] using lt_trans hstate (by linarith [hi'])
  have hparameterRoom : 4 * parameterRadius < S.parameterRadius := by linarith [hp']
  have hroom := S.larger_room
    (0 : ComplexSpace S.left.count) (0 : ComplexSpace S.right.count)
    (if S.damped then (0 : ℂ) else x.2.2.1) x.2.2.2
    (by simpa using hprofile)
    (by simpa using hprofile)
    hstateRoom
    (lt_trans hparameter hparameterRoom)
  have hzeroFast : Fin.append (0 : ComplexSpace S.left.count)
      (0 : ComplexSpace S.right.count) =
        (0 : ComplexSpace (S.left.count + S.right.count)) := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  simpa [mixedEventBasePoint, mixedEventProfileBase, hzeroFast] using hroom

private theorem mixedCoefficientBox_isOpen (S : MixedSpec)
    (amplitude inputRadius parameterRadius : ℝ) :
    IsOpen (mixedCoefficientBox S amplitude inputRadius parameterRadius) := by
  have hstate : Continuous (fun x : MixedCoefficientPoint S => x.2.2.1) := by fun_prop
  have hparameter : Continuous (fun x : MixedCoefficientPoint S => x.2.2.2) := by fun_prop
  have h1 : IsOpen ((fun x : MixedCoefficientPoint S => x.1) ⁻¹'
      Metric.ball (0 : ComplexSpace S.left.count) amplitude) :=
    Metric.isOpen_ball.preimage continuous_fst
  have h2 : IsOpen ((fun x : MixedCoefficientPoint S => x.2.1) ⁻¹'
      Metric.ball (0 : ComplexSpace S.right.count) amplitude) :=
    Metric.isOpen_ball.preimage (continuous_fst.comp continuous_snd)
  have h3 : IsOpen ((fun x : MixedCoefficientPoint S => x.2.2.1) ⁻¹'
      Metric.ball (S.stateCenter : ℂ) inputRadius) :=
    Metric.isOpen_ball.preimage hstate
  have h4 : IsOpen ((fun x : MixedCoefficientPoint S => x.2.2.2) ⁻¹'
      Metric.ball (complexify S.parameterCenter) parameterRadius) :=
    Metric.isOpen_ball.preimage hparameter
  have hopen := h1.inter (h2.inter (h3.inter h4))
  have hset : mixedCoefficientBox S amplitude inputRadius parameterRadius =
      ((fun x : MixedCoefficientPoint S => x.1) ⁻¹' Metric.ball 0 amplitude ∩
        ((fun x => x.2.1) ⁻¹' Metric.ball 0 amplitude ∩
          ((fun x => x.2.2.1) ⁻¹' Metric.ball (S.stateCenter : ℂ) inputRadius ∩
            (fun x => x.2.2.2) ⁻¹' Metric.ball (complexify S.parameterCenter) parameterRadius))) := by
    ext x
    simp [mixedCoefficientBox, Metric.mem_ball, dist_eq_norm]
  rw [hset]
  exact hopen

set_option maxHeartbeats 1000000 in
private theorem mixedEventCoefficient_analytic (S : MixedSpec)
    {amplitude inputRadius parameterRadius : ℝ}
    (ha : 0 < amplitude) (ha' : 16 * amplitude < S.profileRadius)
    (hi : 0 < inputRadius) (hi' : 16 * inputRadius < S.stateRadius)
    (hp : 0 < parameterRadius) (hp' : 16 * parameterRadius < S.parameterRadius)
    (μ : MixedFastIndex S) (arity : ℕ) :
    AnalyticOnNhd ℂ (mixedEventCoefficient S μ arity)
      (mixedCoefficientBox S (4 * amplitude) (4 * inputRadius) (4 * parameterRadius)) := by
  let n := S.left.count + S.right.count + 1
  let word := (List.finRange n).flatMap (fun i =>
    List.replicate (Fin.append μ (fun _ : Fin 1 => arity) i) i)
  let fullWord := word.map (Fin.castAdd S.ordinaryDimension)
  let denominator := ∏ i : Fin n,
    ((Fin.append μ (fun _ : Fin 1 => arity) i).factorial : ℂ)
  have hpointAnalytic : AnalyticOnNhd ℂ (mixedEventBasePoint S)
      (mixedCoefficientBox S (4 * amplitude) (4 * inputRadius) (4 * parameterRadius)) :=
    (mixedEventBasePoint_analytic S).mono (Set.subset_univ _)
  have hpointMaps : ∀ x ∈ mixedCoefficientBox S (4 * amplitude) (4 * inputRadius)
      (4 * parameterRadius), mixedEventBasePoint S x ∈ S.field.domain := by
    intro x hx
    exact mixedEventBasePoint_mem S ha ha' hi hi' hp hp' hx
  have hfullJet : AnalyticOnNhd ℂ
      (complexProfileJet fullWord S.field.value) S.field.domain :=
    mixed_complexProfileJet_analytic S.field.analytic fullWord
  have hcomposed : AnalyticOnNhd ℂ
      (fun x => complexProfileJet fullWord S.field.value (mixedEventBasePoint S x))
      (mixedCoefficientBox S (4 * amplitude) (4 * inputRadius) (4 * parameterRadius)) :=
    hfullJet.comp hpointAnalytic hpointMaps
  have hrepresentation : ∀ x ∈ mixedCoefficientBox S (4 * amplitude) (4 * inputRadius)
      (4 * parameterRadius), mixedEventCoefficient S μ arity x =
        complexProfileJet fullWord S.field.value (mixedEventBasePoint S x) / denominator := by
    intro x hx
    let state : ℂ := if S.damped then 0 else x.2.2.1
    let η : ComplexSpace S.ordinaryDimension := x.2.2.2
    let base := mixedEventProfileBase S state
    let raw : ComplexSpace n → ℂ := fun y => S.field.value
      (Fin.append (mixedEventProfileArgument S state y) η)
    have hraw : (fun y : ComplexSpace n => S.field.value
        (Fin.append (mixedEventProfileArgument S state y) η)) = raw := rfl
    have hsliceOpen : IsOpen {v : ComplexSpace n | Fin.append v η ∈ S.field.domain} :=
      S.field.domain_open.preimage (mixed_append_slice_continuous n S.ordinaryDimension η)
    have hsliceAnalytic : AnalyticOnNhd ℂ
        (fun v : ComplexSpace n => S.field.value (Fin.append v η))
        {v | Fin.append v η ∈ S.field.domain} := by
      exact S.field.analytic.comp
        ((mixed_append_slice_analytic n S.ordinaryDimension η).mono (Set.subset_univ _))
        (by intro v hv; exact hv)
    have hbaseMem : Fin.append base η ∈ S.field.domain := by
      have hm := mixedEventBasePoint_mem S ha ha' hi hi' hp hp' hx
      simpa [base, state, mixedEventBasePoint] using hm
    have htranslated := mixed_complexProfileJet_translate hsliceOpen hsliceAnalytic base word 0
      (by simpa [base] using hbaseMem)
    have happended := mixed_complexProfileJet_append_slice S.field.domain_open
      S.field.analytic η word base hbaseMem
    have hcoef : complexProfileJet word
        (fun y => S.field.value (Fin.append (y + base) η)) 0 =
          complexProfileJet word (fun y => S.field.value (Fin.append y η)) base :=
      by simpa using htranslated
    have hbaseJet : complexProfileJet word (fun y => S.field.value (Fin.append y η)) base =
        complexProfileJet fullWord S.field.value (Fin.append base η) := happended
    unfold mixedEventCoefficient
    rw [mixed_profileTaylorCoefficient_zero]
    have hshift : complexProfileJet word (fun y => S.field.value
        (Fin.append (mixedEventProfileArgument S state y) η)) 0 =
      complexProfileJet word (fun y => S.field.value (Fin.append (y + base) η)) 0 := by
        apply congrArg (fun g => complexProfileJet word g 0)
        funext y
        rw [mixedEventProfileArgument_eq]
    unfold mixedEventProfileArgument at hshift
    rw [hshift, hcoef, hbaseJet]
    congr 1
  apply (hcomposed.div_const).congr (mixedCoefficientBox_isOpen S
    (4 * amplitude) (4 * inputRadius) (4 * parameterRadius))
  intro x hx
  exact (hrepresentation x hx).symm

/- Proof sketch. The weight is a finite product of the input power, amplitude
monomials (polynomials in `x.1, x.2.1`) and event coefficients. Each event
coefficient is a profile Taylor coefficient at zero of
`y ↦ S.field.value (...)`, whose expansion state is `x.2.2.1` (undamped) or `0`
(damped) and whose parameter is `x.2.2.2`. On a neighborhood of the box point
the map `(x, y) ↦ S.field.value (...)` is analytic for `y` in a fixed polydisk
(`S.larger_room`, radii as in the Cauchy bound), so its iterated `y`-derivatives
at `0` are analytic in `x` (`AnalyticOnNhd.fderiv` iterated, evaluated at fixed
directions, composed with the analytic slice map). -/
/-- Every ordered tree weight is analytic on the room.
Source: `08-mixed.tex:306–325`. -/
theorem mixedTree_weight_analytic (S : MixedSpec) {amplitude inputRadius parameterRadius : ℝ}
    (ha : 0 < amplitude) (ha' : 16 * amplitude < S.profileRadius)
    (hi : 0 < inputRadius) (hi' : 16 * inputRadius < S.stateRadius)
    (hp : 0 < parameterRadius) (hp' : 16 * parameterRadius < S.parameterRadius)
    (T : OrderedMixedTree S) :
    AnalyticOnNhd ℂ T.weight
      (mixedCoefficientBox S (4 * amplitude) (4 * inputRadius) (4 * parameterRadius)) := by
  let U := mixedCoefficientBox S (4 * amplitude) (4 * inputRadius) (4 * parameterRadius)
  have hstate : AnalyticOnNhd ℂ (fun x : MixedCoefficientPoint S => x.2.2.1) U := by
    intro x hx
    exact mixed_state_analyticAt S x
  have hinput : AnalyticOnNhd ℂ (fun x : MixedCoefficientPoint S => x.2.2.1 ^ T.inputCount) U :=
    hstate.pow T.inputCount
  have hfast (μ : MixedFastIndex S) : AnalyticOnNhd ℂ
      (fun x : MixedCoefficientPoint S => fastMonomial (Fin.append x.1 x.2.1) μ) U := by
    unfold fastMonomial
    apply Finset.analyticOnNhd_fun_prod Finset.univ
    intro i hi
    have hcoordinate : AnalyticOnNhd ℂ
        (fun x : MixedCoefficientPoint S => (Fin.append x.1 x.2.1) i) U := by
      intro x hx
      exact mixed_fast_coordinate_analyticAt S i x
    exact hcoordinate.pow (μ i)
  have hevent (e : Fin T.eventCount) : AnalyticOnNhd ℂ
      (mixedEventCoefficient S (T.index e) (T.children e).length) U := by
    exact mixedEventCoefficient_analytic S ha ha' hi hi' hp hp' (T.index e)
      (T.children e).length
  have hproduct : AnalyticOnNhd ℂ (fun x : MixedCoefficientPoint S =>
      ∏ e : Fin T.eventCount,
        mixedEventCoefficient S (T.index e) (T.children e).length x *
          fastMonomial (Fin.append x.1 x.2.1) (T.index e)) U := by
    apply Finset.analyticOnNhd_fun_prod Finset.univ
    intro e he
    exact (hevent e).mul (hfast (T.index e))
  change AnalyticOnNhd ℂ
      (fun x : MixedCoefficientPoint S => x.2.2.1 ^ T.inputCount *
        ∏ e : Fin T.eventCount,
          mixedEventCoefficient S (T.index e) (T.children e).length x *
            fastMonomial (Fin.append x.1 x.2.1) (T.index e)) U
  exact hinput.mul hproduct

end Hilbert16.MixedLayers
