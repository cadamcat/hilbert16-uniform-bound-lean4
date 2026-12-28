import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFieldTaylor
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FormalBasics
import Hilbert16.OneRateLayers.Pending.OneRateBoxOpen
/-!
# Fast-free Taylor coefficients of the rectified field vanish
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem oneRateBox_isOpen_from_definition {p : ℕ} (stateCenter : ℝ)
    (parameterCenter : Space p) (timeRadius stateRadius parameterRadius : ℝ) :
    IsOpen (oneRateBox stateCenter parameterCenter timeRadius stateRadius parameterRadius) := by
  let timeSet : Set ℂ := ⋃ t : {t : ℝ // t ∈ Icc (0 : ℝ) 1},
    Metric.ball (t.val : ℂ) timeRadius
  let stateSet : Set ℂ := Metric.ball (stateCenter : ℂ) stateRadius
  let parameterSet : Set (ComplexSpace p) :=
    Metric.ball (complexify parameterCenter) parameterRadius
  have htime : IsOpen timeSet := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hstate : IsOpen stateSet := Metric.isOpen_ball
  have hparameter : IsOpen parameterSet := Metric.isOpen_ball
  have hbox : oneRateBox stateCenter parameterCenter timeRadius stateRadius parameterRadius =
      (Prod.fst ⁻¹' timeSet) ∩
        ((fun y : OneRatePoint p => y.2.1) ⁻¹' stateSet ∩
          ((fun y : OneRatePoint p => y.2.2) ⁻¹' parameterSet)) := by
    ext y
    simp [oneRateBox, timeSet, stateSet, parameterSet, Metric.mem_ball, dist_eq_norm]
  rw [hbox]
  exact (htime.preimage continuous_fst).inter
    ((hstate.preimage (continuous_fst.comp continuous_snd)).inter
      (hparameter.preimage (continuous_snd.comp continuous_snd)))

private lemma fderiv_last_zero_of_open_zero {n : ℕ}
    (U : Set (Fin (n + 1) → ℂ)) (hU : IsOpen U)
    (f : (Fin (n + 1) → ℂ) → ℂ) {Y : Fin (n + 1) → ℂ}
    (hY : Y ∈ U) (hfast : ∀ i : Fin n, Y (Fin.castAdd 1 i) = 0)
    (hf : ∀ Z, Z ∈ U → (∀ i : Fin n, Z (Fin.castAdd 1 i) = 0) → f Z = 0) :
    fderiv ℂ f Y (Pi.single (Fin.last n) 1) = 0 := by
  by_cases hd : DifferentiableAt ℂ f Y
  · let v : Fin (n + 1) → ℂ := Pi.single (Fin.last n) 1
    let line : ℂ → Fin (n + 1) → ℂ := fun s => Y + s • v
    have hlineContinuous : Continuous line := by fun_prop
    let V : Set ℂ := {s | line s ∈ U}
    have hV : IsOpen V := hU.preimage hlineContinuous
    have hV0 : (0 : ℂ) ∈ V := by
      change line 0 ∈ U
      simpa [line] using hY
    have hlineFast : ∀ s i, line s (Fin.castAdd 1 i) = 0 := by
      intro s i
      have hne : Fin.castAdd 1 i ≠ Fin.last n := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      simp [line, v, hfast i, hne]
    have hEq : EqOn (fun s => f (line s)) (fun _ : ℂ => (0 : ℂ)) V := by
      intro s hs
      exact hf (line s) hs (hlineFast s)
    have hderivZero : deriv (fun s => f (line s)) 0 = 0 := by
      rw [← derivWithin_of_isOpen hV hV0]
      rw [derivWithin_congr hEq (hEq hV0)]
      simp
    let L : ℂ →L[ℂ] (Fin (n + 1) → ℂ) := ContinuousLinearMap.toSpanSingleton ℂ v
    have hlineHas : HasFDerivAt line L 0 := by
      simpa [line, L, ContinuousLinearMap.toSpanSingleton_apply] using
        (L.hasFDerivAt).const_add Y
    have hd' : HasFDerivAt f (fderiv ℂ f Y) (line 0) := by
      simpa [line] using hd.hasFDerivAt
    have hcomp : HasFDerivAt (fun s => f (line s))
        ((fderiv ℂ f Y).comp L) 0 := by
      simpa [Function.comp_def] using
        (HasFDerivAt.comp (g := f) (f := line) (x := (0 : ℂ)) hd' hlineHas)
    have hformula : deriv (fun s => f (line s)) 0 =
        fderiv ℂ f Y (Pi.single (Fin.last n) 1) := by
      rw [deriv, hcomp.fderiv]
      simp [L, v]
    rw [hformula] at hderivZero
    exact hderivZero
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simp

private theorem complexProfileJet_zero_of_fastZero {n : ℕ}
    (U : Set (Fin (n + 1) → ℂ)) (hU : IsOpen U)
    (w : List (Fin (n + 1))) (hw : ∀ i ∈ w, i = Fin.last n)
    (f : (Fin (n + 1) → ℂ) → ℂ)
    (hf : ∀ Y, Y ∈ U → (∀ i : Fin n, Y (Fin.castAdd 1 i) = 0) → f Y = 0)
    {Y : Fin (n + 1) → ℂ} (hY : Y ∈ U)
    (hfast : ∀ i : Fin n, Y (Fin.castAdd 1 i) = 0) :
    complexProfileJet w f Y = 0 := by
  induction w generalizing Y hY hfast with
  | nil =>
      simpa [complexProfileJet] using hf Y hY hfast
  | cons i rest ih =>
      have hi : i = Fin.last n := hw i (by simp)
      subst i
      simp only [complexProfileJet]
      apply fderiv_last_zero_of_open_zero U hU (complexProfileJet rest f) hY hfast
      intro Z hZ hZfast
      exact ih (fun j hj => hw j (List.mem_cons_of_mem _ hj)) hZ hZfast

/- Proof sketch. The Taylor word of `ν` repeats only the last (state) index.
For the field as a function of the increments, take the open set on which the
shifted base point belongs to the rectification box. It is open by continuity of
the state-coordinate map and contains zero because the half-radius box lies in
the full box. `zero_fast` makes the field vanish there whenever the fast
coordinates vanish. Each iterated last-coordinate jet also vanishes there: the
derivative is along the affine last-coordinate line, which preserves the fast
coordinates and stays in the open set for small increments; if the previous jet
is not differentiable, its `fderiv` is zero. -/
/-- Pure state-increment Taylor coefficients of the rectified field vanish at
zero fast variables. -/
theorem layerFieldTaylor_zero_fast {S : LayerSpec} (R : LayerRectification S)
    {x : OneRatePoint S.ordinaryDimension} (hx : x ∈ layerFormalRoom R)
    (ν : Fin (layerFastDimension S + 1) → ℕ)
    (hν : ∀ i : Fin (layerFastDimension S), ν (Fin.castAdd 1 i) = 0) :
    layerFieldTaylor R x ν = 0 := by
  let n := layerFastDimension S
  have hxBox : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      R.timeRadius R.stateRadius R.parameterRadius := by
    simp only [layerFormalRoom, oneRateBox, Set.mem_ofPred_eq] at hx ⊢
    rcases hx with ⟨⟨t, ht, htime⟩, hstate, hparameter⟩
    refine ⟨⟨t, ht, ?_⟩, ?_, ?_⟩
    · nlinarith [R.time_positive]
    · nlinarith [R.state_positive]
    · nlinarith [R.parameter_positive]
  let base : (Fin (n + 1) → ℂ) → OneRatePoint S.ordinaryDimension := fun Y =>
    (x.1, x.2.1 + Y (Fin.last n), x.2.2)
  let U : Set (Fin (n + 1) → ℂ) := {Y | base Y ∈
    oneRateBox S.base.stateCenter S.base.parameterCenter
      R.timeRadius R.stateRadius R.parameterRadius}
  have hU : IsOpen U := by
    apply (oneRateBox_isOpen_from_definition S.base.stateCenter S.base.parameterCenter
      R.timeRadius R.stateRadius R.parameterRadius).preimage
    fun_prop
  have h0 : (0 : Fin (n + 1) → ℂ) ∈ U := by
    simpa [U, base] using hxBox
  let g : (Fin (n + 1) → ℂ) → ℂ := fun Y => R.field
    ((x.1, x.2.1 + Y (Fin.last n), x.2.2), fun i => Y (Fin.castAdd 1 i))
  have hg : ∀ Y, Y ∈ U → (∀ i : Fin n, Y (Fin.castAdd 1 i) = 0) → g Y = 0 := by
    intro Y hY hfast
    have hfast' : (fun i : Fin n => Y (Fin.castAdd 1 i)) = 0 := by
      funext i
      exact hfast i
    change R.field (base Y, fun i : Fin n => Y (Fin.castAdd 1 i)) = 0
    rw [hfast']
    exact R.zero_fast (base Y) hY
  have hν' : ∀ i : Fin (n + 1), i ≠ Fin.last n → ν i = 0 := by
    intro i hi
    have hval : i.val ≠ n := by
      intro h
      apply hi
      exact Fin.ext (by simpa using h)
    have hlt : i.val < n := by omega
    let j : Fin n := ⟨i.val, hlt⟩
    have hj : (Fin.castAdd 1 j : Fin (n + 1)) = i := by
      apply Fin.ext
      rfl
    simpa [hj] using hν j
  let word := (List.finRange (n + 1)).flatMap (fun i => List.replicate (ν i) i)
  have hword : ∀ i, i ∈ word → i = Fin.last n := by
    intro i hi
    rcases List.mem_flatMap.mp hi with ⟨j, hj, hij⟩
    have hij' : i = j := List.eq_of_mem_replicate hij
    have hj' : j = Fin.last n := by
      by_contra hne
      have hzero := hν' j hne
      simp [hzero] at hij
    exact hij'.trans hj'
  have hjet := complexProfileJet_zero_of_fastZero U hU word hword g hg h0
    (by intro i; simp)
  unfold layerFieldTaylor profileTaylorCoefficient
  have hprofile : (fun Y : Fin (n + 1) → ℂ => R.field
      ((x.1, x.2.1 + (Fin.append Y (0 : Fin 0 → ℂ)) (Fin.last n), x.2.2),
        fun i => Fin.append Y (0 : Fin 0 → ℂ) (Fin.castAdd 1 i))) = g := by
    funext Y
    have heta : (0 : Fin 0 → ℂ) = Fin.elim0 := Subsingleton.elim _ _
    simp [g, heta]
  rw [hprofile, hjet]
  simp only [zero_div]

end Hilbert16.OneRateLayers
