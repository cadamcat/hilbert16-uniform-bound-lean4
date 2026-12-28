import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Endpoint
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Pending.OuterEndAnalytic
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
/-!
# The damped additive field

In the normalized time `t ∈ [0, 1]` of the damped direction, the action runs
`w = q + t (p - q)` for the sign `-1` and `w = p - t (p - q)` for the sign `+1`,
where `p` is the outer endpoint. The certificate field is
`(-σ)(p - q)(σ (1 + δ q / w) v + g(Y(w), v, η) / w)` with the slow profiles
`Y(w)` anchored at `q` (negative powers) or `Q` (positive powers). It is
analytic on the open set of admitted triples, positive actions and arguments
inside the analytic room of `g`.
Source: 06-additive.tex:28–61.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.ScalarSubdivision Set

/-- A point of the damped additive kernel of a spec. -/
abbrev APoint (S : AdditiveASpec) := Space (addDim S.slow.count S.ordinaryDimension)

variable (S : AdditiveASpec)

/-- The triple `(q, Q, δ)` of a point. -/
def addTriple (x : APoint S) : ℝ × ℝ × ℝ := (addInner x, addOuter x, addDelta x)

/-- The outer endpoint of a point. -/
def addEnd (x : APoint S) : ℝ := outerEnd (addInner x) (addOuter x) (addDelta x)

/-- The action at normalized time `t` in the damped direction. -/
def addW (x : APoint S) (t : ℝ) : ℝ :=
  if S.sign = -1 then addInner x + t * (addEnd S x - addInner x)
  else addEnd S x - t * (addEnd S x - addInner x)

/-- The argument of the spec field at time `t` and state `v`. -/
def addArg (x : APoint S) (t v : ℝ) : Space (S.slow.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (slowProfiles S.slow (addInner x) (addOuter x) (addW S x t) (addAmp x))
    (fun _ : Fin 1 => v)) (addParam x)

/-- The damped additive certificate field. -/
def addField (x : APoint S) (t v : ℝ) : ℝ :=
  (-S.sign) * (addEnd S x - addInner x) *
    (S.sign * (1 + addDelta x * addInner x / addW S x t) * v +
      S.field.realValue (addArg S x t v) / addW S x t)

/-- The open state domain of the field. -/
def addStateDomain : Set (APoint S × ℝ × ℝ) :=
  {w | addTriple S w.1 ∈ endTriples ∧ 0 < addW S w.1 w.2.1 ∧
    complexify (addArg S w.1 w.2.1 w.2.2) ∈ S.field.domain}

theorem addTriple_cont : Continuous (addTriple S) :=
  addInner_cont.prodMk (addOuter_cont.prodMk addDelta_cont)

theorem addInner_analytic (x : APoint S) : AnalyticAt ℝ addInner x := by
  have : (addInner : APoint S → ℝ) = fun x => (addEquiv _ _ x).1 := rfl
  rw [this]
  exact ((ContinuousLinearMap.fst ℝ ℝ _).comp (addEquiv _ _).toContinuousLinearMap).analyticAt x

theorem addOuter_analytic (x : APoint S) : AnalyticAt ℝ addOuter x := by
  have : (addOuter : APoint S → ℝ) = fun x => (addEquiv _ _ x).2.1 := rfl
  rw [this]
  exact ((ContinuousLinearMap.fst ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
    (addEquiv _ _).toContinuousLinearMap)).analyticAt x

theorem addDelta_analytic (x : APoint S) : AnalyticAt ℝ addDelta x := by
  have : (addDelta : APoint S → ℝ) = fun x => (addEquiv _ _ x).2.2.1 := rfl
  rw [this]
  exact ((ContinuousLinearMap.fst ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (addEquiv _ _).toContinuousLinearMap))).analyticAt x

theorem addAmp_analytic (x : APoint S) (j : Fin S.slow.count) :
    AnalyticAt ℝ (fun x : APoint S => addAmp x j) x := by
  have : (fun x : APoint S => addAmp x j) = fun x => (addEquiv _ _ x).2.2.2.1 j := rfl
  rw [this]
  exact ((ContinuousLinearMap.proj (R := ℝ) j).comp ((ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (addEquiv _ _).toContinuousLinearMap))))).analyticAt x

theorem addInput_analytic (x : APoint S) : AnalyticAt ℝ addInput x := by
  have : (addInput : APoint S → ℝ) = fun x => (addEquiv _ _ x).2.2.2.2.1 := rfl
  rw [this]
  exact ((ContinuousLinearMap.fst ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (addEquiv _ _).toContinuousLinearMap))))).analyticAt x

theorem addParam_analytic (x : APoint S) (l : Fin S.ordinaryDimension) :
    AnalyticAt ℝ (fun x : APoint S => addParam x l) x := by
  have : (fun x : APoint S => addParam x l) = fun x => (addEquiv _ _ x).2.2.2.2.2 l := rfl
  rw [this]
  exact ((ContinuousLinearMap.proj (R := ℝ) l).comp ((ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
    (addEquiv _ _).toContinuousLinearMap)))))).analyticAt x

theorem addTriple_analytic (x : APoint S) : AnalyticAt ℝ (addTriple S) x :=
  (addInner_analytic S x).prod ((addOuter_analytic S x).prod (addDelta_analytic S x))

theorem addEnd_analytic {x : APoint S} (hx : addTriple S x ∈ endTriples) :
    AnalyticAt ℝ (addEnd S) x :=
  (outerEnd_analytic _ hx).comp (addTriple_analytic S x)

/-- Analyticity of the action at a point with admitted triple. -/
theorem addW_analytic {w : APoint S × ℝ × ℝ} (hw : addTriple S w.1 ∈ endTriples) :
    AnalyticAt ℝ (fun w : APoint S × ℝ × ℝ => addW S w.1 w.2.1) w := by
  have hq : AnalyticAt ℝ (fun w : APoint S × ℝ × ℝ => addInner w.1) w :=
    (addInner_analytic S w.1).comp analyticAt_fst
  have hp : AnalyticAt ℝ (fun w : APoint S × ℝ × ℝ => addEnd S w.1) w :=
    (addEnd_analytic S hw).comp analyticAt_fst
  have ht : AnalyticAt ℝ (fun w : APoint S × ℝ × ℝ => w.2.1) w :=
    analyticAt_fst.comp analyticAt_snd
  unfold addW
  split_ifs
  · exact hq.add (ht.mul (hp.sub hq))
  · exact hp.sub (ht.mul (hp.sub hq))

theorem addArg_analytic {w : APoint S × ℝ × ℝ} (hw : addTriple S w.1 ∈ endTriples)
    (hW : 0 < addW S w.1 w.2.1) :
    AnalyticAt ℝ (fun w : APoint S × ℝ × ℝ => addArg S w.1 w.2.1 w.2.2) w := by
  obtain ⟨hq0, hqQ, hδ⟩ := hw
  have hq : AnalyticAt ℝ (fun w : APoint S × ℝ × ℝ => addInner w.1) w :=
    (addInner_analytic S w.1).comp analyticAt_fst
  have hQ : AnalyticAt ℝ (fun w : APoint S × ℝ × ℝ => addOuter w.1) w :=
    (addOuter_analytic S w.1).comp analyticAt_fst
  have hWa := addW_analytic S (w := w) ⟨hq0, hqQ, hδ⟩
  have hq0' : 0 < addInner w.1 := hq0
  have hQ0 : 0 < addOuter w.1 := hq0.trans hqQ
  refine AnalyticAt.pi fun idx => ?_
  refine Fin.addCases (fun m => ?_) (fun l => ?_) idx
  · refine Fin.addCases (fun j => ?_) (fun _ => ?_) m
    · simp only [addArg, Fin.append_left, slowProfiles]
      refine ((addAmp_analytic S w.1 j).comp analyticAt_fst).mul ?_
      split_ifs
      · exact AnalyticAt.comp (g := fun y => Real.rpow y _)
          (f := fun w : APoint S × ℝ × ℝ => addW S w.1 w.2.1 / addInner w.1)
          (rpow_analyticAt_of_pos (div_pos hW hq0') _) (hWa.div hq hq0'.ne')
      · exact AnalyticAt.comp (g := fun y => Real.rpow y _)
          (f := fun w : APoint S × ℝ × ℝ => addW S w.1 w.2.1 / addOuter w.1)
          (rpow_analyticAt_of_pos (div_pos hW hQ0) _) (hWa.div hQ hQ0.ne')
    · simp only [addArg, Fin.append_left, Fin.append_right]
      exact analyticAt_snd.comp analyticAt_snd
  · simp only [addArg, Fin.append_right]
    exact (addParam_analytic S w.1 l).comp analyticAt_fst

theorem addStateDomain_open : IsOpen (addStateDomain S) := by
  set U : Set (APoint S × ℝ × ℝ) := {w | addTriple S w.1 ∈ endTriples} with hU
  have hUo : IsOpen U := endTriples_open.preimage ((addTriple_cont S).comp continuous_fst)
  have hWc : ContinuousOn (fun w : APoint S × ℝ × ℝ => addW S w.1 w.2.1) U := fun w hw =>
    (addW_analytic S hw).continuousAt.continuousWithinAt
  have hV := hWc.isOpen_inter_preimage hUo (isOpen_Ioi (a := (0 : ℝ)))
  have hAc : ContinuousOn (fun w : APoint S × ℝ × ℝ => complexify (addArg S w.1 w.2.1 w.2.2))
      (U ∩ (fun w : APoint S × ℝ × ℝ => addW S w.1 w.2.1) ⁻¹' Ioi 0) := fun w hw =>
    ((complexify_real_analytic _ _).comp (addArg_analytic S hw.1 hw.2)).continuousAt.continuousWithinAt
  have h := hAc.isOpen_inter_preimage hV S.field.domain_open
  convert h using 1
  ext w
  simp only [addStateDomain, hU, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi]
  tauto

theorem addField_analytic :
    AnalyticOnNhd ℝ (fun w : APoint S × ℝ × ℝ => addField S w.1 w.2.1 w.2.2)
      (addStateDomain S) := by
  intro w hw
  obtain ⟨hT, hW, hD⟩ := hw
  have hq : AnalyticAt ℝ (fun w : APoint S × ℝ × ℝ => addInner w.1) w :=
    (addInner_analytic S w.1).comp analyticAt_fst
  have hd : AnalyticAt ℝ (fun w : APoint S × ℝ × ℝ => addDelta w.1) w :=
    (addDelta_analytic S w.1).comp analyticAt_fst
  have hp : AnalyticAt ℝ (fun w : APoint S × ℝ × ℝ => addEnd S w.1) w :=
    (addEnd_analytic S hT).comp analyticAt_fst
  have hWa := addW_analytic S (w := w) hT
  have hv : AnalyticAt ℝ (fun w : APoint S × ℝ × ℝ => w.2.2) w :=
    analyticAt_snd.comp analyticAt_snd
  have hg : AnalyticAt ℝ (fun w : APoint S × ℝ × ℝ => S.field.realValue (addArg S w.1 w.2.1 w.2.2))
      w :=
    AnalyticAt.comp (g := S.field.realValue)
      (f := fun w : APoint S × ℝ × ℝ => addArg S w.1 w.2.1 w.2.2)
      (boundedField_realValue_analytic S.field _ hD) (addArg_analytic S hT hW)
  unfold addField
  exact (analyticAt_const.mul (hp.sub hq)).mul
    (((analyticAt_const.mul (analyticAt_const.add ((hd.mul hq).div hWa hW.ne'))).mul hv).add
      (hg.div hWa hW.ne'))

end Hilbert16.BoxKernels
