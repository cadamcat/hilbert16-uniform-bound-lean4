import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedLayout
/-!
# Independent coordinates of the damped additive kernel

The damped additive kernel takes its six independent blocks (inner action
`q`, outer action value `Q`, logarithmic coefficient `δ`, slow amplitudes `χ`,
input state, ordinary parameters) from one finite-dimensional space; the
block-split equivalence below is the layout of its certificate.
Source: 06-additive.tex:28–61.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

/-- The argument count of the damped additive kernel. -/
abbrev addDim (s p : ℕ) : ℕ := 1 + (1 + (1 + (s + (1 + p))))

section Coordinates

variable {s p : ℕ}

/-- The inner action `q`. -/
def addInner (x : Space (addDim s p)) : ℝ := spaceOne ((blockSplit 1 _ x).1)

/-- The outer action value `Q`. -/
def addOuter (x : Space (addDim s p)) : ℝ :=
  spaceOne ((blockSplit 1 _ (blockSplit 1 _ x).2).1)

/-- The logarithmic coefficient `δ`. -/
def addDelta (x : Space (addDim s p)) : ℝ :=
  spaceOne ((blockSplit 1 _ (blockSplit 1 _ (blockSplit 1 _ x).2).2).1)

/-- The slow amplitudes `χ`. -/
def addAmp (x : Space (addDim s p)) : Space s :=
  (blockSplit s _ (blockSplit 1 _ (blockSplit 1 _ (blockSplit 1 _ x).2).2).2).1

/-- The input state. -/
def addInput (x : Space (addDim s p)) : ℝ :=
  spaceOne ((blockSplit 1 _
    (blockSplit s _ (blockSplit 1 _ (blockSplit 1 _ (blockSplit 1 _ x).2).2).2).2).1)

/-- The ordinary parameters. -/
def addParam (x : Space (addDim s p)) : Space p :=
  (blockSplit 1 _
    (blockSplit s _ (blockSplit 1 _ (blockSplit 1 _ (blockSplit 1 _ x).2).2).2).2).2

theorem addInner_cont : Continuous (addInner (s := s) (p := p)) := by
  unfold addInner; continuity

theorem addOuter_cont : Continuous (addOuter (s := s) (p := p)) := by
  unfold addOuter; continuity

theorem addDelta_cont : Continuous (addDelta (s := s) (p := p)) := by
  unfold addDelta; continuity

theorem addAmp_cont : Continuous (addAmp (s := s) (p := p)) := by
  unfold addAmp; continuity

theorem addInput_cont : Continuous (addInput (s := s) (p := p)) := by
  unfold addInput; continuity

theorem addParam_cont : Continuous (addParam (s := s) (p := p)) := by
  unfold addParam; continuity

/-- The layout equivalence (plain linear form). -/
def addEquivLin (s p : ℕ) : Space (addDim s p) ≃ₗ[ℝ] AdditiveAArguments s p where
  toFun x := (addInner x, addOuter x, addDelta x, addAmp x, addInput x, addParam x)
  invFun v := Fin.append (spaceOne.symm v.1)
    (Fin.append (spaceOne.symm v.2.1)
      (Fin.append (spaceOne.symm v.2.2.1)
        (Fin.append v.2.2.2.1
          (Fin.append (spaceOne.symm v.2.2.2.2.1) v.2.2.2.2.2))))
  left_inv := by
    intro x
    ext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · have hi : i = 0 := Subsingleton.elim _ _
      simp [addInner, addOuter, addDelta, addAmp, addInput, addParam,
        Fin.append_left, Fin.append_right, hi]
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · have hi : i = 0 := Subsingleton.elim _ _
        simp [addInner, addOuter, addDelta, addAmp, addInput, addParam,
          Fin.append_left, Fin.append_right, hi]
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · have hi : i = 0 := Subsingleton.elim _ _
          simp [addInner, addOuter, addDelta, addAmp, addInput, addParam,
            Fin.append_left, Fin.append_right, hi]
        · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
          · simp [addInner, addOuter, addDelta, addAmp, addInput, addParam,
              Fin.append_left, Fin.append_right]
          · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
            · have hi : i = 0 := Subsingleton.elim _ _
              simp [addInner, addOuter, addDelta, addAmp, addInput, addParam,
                Fin.append_left, Fin.append_right, hi]
            · simp [addInner, addOuter, addDelta, addAmp, addInput, addParam,
                Fin.append_left, Fin.append_right]
  right_inv := by
    rintro ⟨q, Q, δ, χ, v, η⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
    all_goals simp [addInner, addOuter, addDelta, addAmp, addInput, addParam,
      Fin.append_left, Fin.append_right, LinearEquiv.apply_symm_apply]
  map_add' := by
    intro x y
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
    all_goals simp [addInner, addOuter, addDelta, addAmp, addInput, addParam,
      blockSplit_fst_add, blockSplit_snd_add, map_add]
  map_smul' := by
    intro c x
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
    all_goals simp [addInner, addOuter, addDelta, addAmp, addInput, addParam,
      blockSplit_fst_smul, blockSplit_snd_smul, map_smul]

/-- The layout as a continuous equivalence, for kernel certificates. -/
def addEquiv (s p : ℕ) : Space (addDim s p) ≃L[ℝ] AdditiveAArguments s p :=
  (addEquivLin s p).toContinuousLinearEquiv

theorem addEquiv_apply (x : Space (addDim s p)) :
    addEquiv s p x = (addInner x, addOuter x, addDelta x, addAmp x, addInput x, addParam x) :=
  rfl

theorem addEquiv_symm_apply (v : AdditiveAArguments s p) :
    (addEquiv s p).symm v = Fin.append (fun _ : Fin 1 => v.1)
      (Fin.append (fun _ : Fin 1 => v.2.1)
        (Fin.append (fun _ : Fin 1 => v.2.2.1)
          (Fin.append v.2.2.2.1
            (Fin.append (fun _ : Fin 1 => v.2.2.2.2.1) v.2.2.2.2.2)))) :=
  rfl

/-- The point with the given blocks. -/
def addPoint (q Q δ : ℝ) (χ : Space s) (v : ℝ) (η : Space p) : Space (addDim s p) :=
  (addEquiv s p).symm (q, Q, δ, χ, v, η)

theorem addPoint_blocks (q Q δ : ℝ) (χ : Space s) (v : ℝ) (η : Space p) :
    addInner (addPoint q Q δ χ v η) = q ∧ addOuter (addPoint q Q δ χ v η) = Q ∧
      addDelta (addPoint q Q δ χ v η) = δ ∧ addAmp (addPoint q Q δ χ v η) = χ ∧
      addInput (addPoint q Q δ χ v η) = v ∧ addParam (addPoint q Q δ χ v η) = η := by
  have h : addEquiv s p (addPoint q Q δ χ v η) = (q, Q, δ, χ, v, η) :=
    (addEquiv s p).apply_symm_apply _
  rw [addEquiv_apply] at h
  simp only [Prod.mk.injEq] at h
  exact h

/-- Replace the input state of a point. -/
def addWithInput (x : Space (addDim s p)) (y : ℝ) : Space (addDim s p) :=
  addPoint (addInner x) (addOuter x) (addDelta x) (addAmp x) y (addParam x)

theorem addWithInput_eq (x : Space (addDim s p)) (y : ℝ) :
    addWithInput x y = addPoint (addInner x) (addOuter x) (addDelta x) (addAmp x) y (addParam x) :=
  rfl

theorem addWithInput_self (x : Space (addDim s p)) : addWithInput x (addInput x) = x := by
  apply (addEquiv s p).injective
  show addEquiv s p ((addEquiv s p).symm _) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, addEquiv_apply]

theorem addWithInput_analytic (x : Space (addDim s p)) (y : ℝ) :
    AnalyticAt ℝ (addWithInput x) y := by
  unfold addWithInput addPoint
  refine ((addEquiv s p).symm.toContinuousLinearMap.analyticAt _).comp ?_
  exact analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod
    (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))))

/-- Roles of the arguments: two clocks, the logarithmic coefficient and the
amplitudes, the input state and the field parameters. -/
def addRole (i : Fin (addDim s p)) : ArgumentRole :=
  if i.val < 2 then .clock
  else if i.val < 3 + s then .amplitude
  else if i.val = 3 + s then .inputState
  else .fieldParameter

end Coordinates

end Hilbert16.BoxKernels
