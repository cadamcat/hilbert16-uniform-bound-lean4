import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchoredMap
import Hilbert16.CleanRoom.GraphPartials
import Hilbert16.CleanRoom.MapProperties
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.SectionScale
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.CleanRoom.TrackedGraphColumns
import Hilbert16.CleanRoom.TrackedLinearSystem
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.EliminationNumerics.Blocks
/-! # Limits of ordinary columns on tracking sequences

The derivative restricted to the ordinary inputs is determined by
its columns. The free inputs are fixed in this restriction, even
when they vary along the sequence of evaluation points.
Source: `04-calculus.tex:197–221,356–402,561–586`, `05-elimination.tex:319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics

variable {T T' : Type} {m n l k : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}
  {C : PacketCore T F n b} {B : PacketRegimeWitness C} {i : Fin m}

def TrackedPartial (B : PacketRegimeWitness C) (i : Fin m) : Prop :=
  ∀ j : Fin n, ∃ d : ℝ, ∀ {y : ℕ → Space (n + k)} {s : ℕ → ℕ},
    Tracks B.point b y s → (∀ᶠ t in atTop, y t ∈ C.realDomain) →
    Tendsto (fun t => fderiv ℝ (fun x => C.realBackgroundFunction x i) (y t)
      (Pi.single (Fin.castAdd k j) 1)) atTop (𝓝 d)

theorem TrackedPartial.action (h : TrackedPartial B i) (w : Space n) :
    ∃ d : ℝ, ∀ {y : ℕ → Space (n + k)} {s : ℕ → ℕ} {v : ℕ → Space n},
      Tracks B.point b y s → (∀ᶠ t in atTop, y t ∈ C.realDomain) → Tendsto v atTop (𝓝 w) →
      Tendsto (fun t => fderiv ℝ (fun x => C.realBackgroundFunction x i) (y t)
        (srcIncl n k (v t))) atTop (𝓝 d) := by
  choose D lim using h
  let e : (Space n →L[ℝ] ℝ) ≃L[ℝ] Space n := ContinuousLinearEquiv.piRing (Fin n)
  refine ⟨e.symm D w, ?_⟩
  intro y s v track inside hv
  let L := fun t => (fderiv ℝ (fun x => C.realBackgroundFunction x i) (y t)).comp (srcIncl n k)
  apply tendsto_linear_action (A := L) _ hv
  apply tendsto_linear_columns
  intro j
  have eq : e.symm D (Pi.single j 1) = D j := congrFun (e.apply_symm_apply D) j
  simp only [eq, L, ContinuousLinearMap.comp_apply, source_single]
  exact lim j track inside

/-- Equality of the scales fixes each dependent background by the
logarithmic row identity. -/
theorem dependent_background {D : PacketCore T' F l c}
    {x : Space (n + k)} {y : Space (l + k)} (hx : x ∈ C.realDomain) (hy : y ∈ D.realDomain)
    (dep : i ∉ range F.freeNode) (same : D.realScaleFunction y = C.realScaleFunction x) :
    D.realBackgroundFunction y i = C.realBackgroundFunction x i := by
  have eq := Target.dependent D y hy i dep
  rw [same, Target.dependent C x hx i dep] at eq
  exact (add_left_cancel eq).symm

theorem Move.fixed_derivative (M : Move b c) (x : Space (l + k)) :
    fderiv ℝ (M.input k) x = fderiv ℝ (M.input k) 0 := by
  cases M with
  | affine b c L =>
    let A := ordinaryBlockLinear k L.toContinuousLinearMap
    let d : Space (n + k) := Fin.append (b - L c) 0
    exact ((A.hasFDerivAt (x := x)).const_add d).fderiv.trans
      ((A.hasFDerivAt (x := 0)).const_add d).fderiv.symm
  | @passive n q _ _ _ _ =>
    let A := passiveInputProjection (𝕜 := ℝ) n q k
    exact (A.hasFDerivAt (x := x)).fderiv.trans (A.hasFDerivAt (x := 0)).fderiv.symm
  | «section» =>
    let M := Move.section l
    apply ContinuousLinearMap.ext
    intro v
    funext j
    have entry (y : Space (l + k)) :
        fderiv ℝ (M.input k) y v j = fderiv ℝ (fun z => M.input k z j) y v := by
      rw [fderiv_apply (M.analytic y).differentiableAt]
      rfl
    rw [entry, entry]
    refine Fin.addCases (fun t => ?_) (fun t => ?_) j
    · induction t using Fin.lastCases with
      | last =>
        simp only [M, input, insert, Fin.append_left, Fin.snoc_last, fderiv_const_apply]
      | cast t =>
        simp only [M, input, insert, Fin.append_left, Fin.snoc_castSucc,
          (hasFDerivAt_apply (𝕜 := ℝ) _ _).fderiv]
    · simp only [M, input, insert, Fin.append_right, (hasFDerivAt_apply (𝕜 := ℝ) _ _).fderiv]

theorem Move.ordinary_column (M : Move b c) (k : ℕ) (j : Fin l) :
    ∃ w : Space n, ∀ x : Space (l + k),
      fderiv ℝ (M.input k) x (Pi.single (Fin.castAdd k j) 1) = srcIncl n k w := by
  let v : Space (l + k) := Pi.single (Fin.castAdd k j) 1
  refine ⟨fun i => fderiv ℝ (M.input k) 0 v (Fin.castAdd k i), ?_⟩
  intro x
  rw [M.fixed_derivative x]
  funext i
  refine Fin.addCases (fun t => ?_) (fun t => ?_) i
  · rw [srcIncl_apply, Fin.append_left]
  · have eq : (fun y => M.input k y (Fin.natAdd n t)) = fun y => y (Fin.natAdd l t) :=
      funext fun y => M.free y t
    have e := congrArg (fun f => fderiv ℝ f 0 v) eq
    rw [fderiv_apply (M.analytic 0).differentiableAt, (hasFDerivAt_apply (𝕜 := ℝ) _ _).fderiv] at e
    rw [srcIncl_apply, Fin.append_right]
    change fderiv ℝ (M.input k) 0 v (Fin.natAdd n t) = 0
    exact e.trans (Pi.single_eq_of_ne (by simp only [Ne, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]; omega) _)

#print axioms TrackedPartial.action
#print axioms dependent_background
#print axioms Move.ordinary_column

end Hilbert16.CleanRoom
