import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
/-! # Taylor backgrounds on the prescribed comparison domain -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped ContDiff

private theorem taylorBackground_smooth (N : ℕ) {f : ℝ → ℂ}
    (smooth : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => realTaylor N f z.re z.im) := by
  unfold realTaylor
  apply ContDiff.sum
  intro j _
  exact (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff)).pow j).div_const _).mul
    ((smooth.iterate_deriv j).comp Complex.reCLM.contDiff)

/-- The reference Taylor polynomial satisfies the requested comparison on its
prescribed open domain. Only real columns of that domain need a real jet bound.
Source: `02-flags.tex:352–364`; `04-calculus.tex:795–812`. -/
def ControlledBackground.ofReferenceTaylor (N : ℕ) (f : ℝ → ℂ)
    (smooth : ContDiff ℝ (⊤ : ℕ∞) f) {D : Set ℂ} (openD : IsOpen D)
    (C : ℝ) (positive : 0 < C)
    (bounded : ∀ a ≤ N + 1, ∀ u : ℝ, (∃ v : ℝ, (u : ℂ) + Complex.I * v ∈ D) →
      ‖realJet a f u‖ ≤ C) : ControlledBackground N where
  domain := D
  domain_open := openD
  reference := f
  value := fun z => realTaylor N f z.re z.im
  smooth := ((taylorBackground_smooth N smooth).of_le (by simp)).contDiffOn
  reference_smooth := smooth.of_le (by simp)
  constant := C
  constant_positive := positive
  comparison := by
    intro a _ u v _
    have vertical : (fun w : ℝ =>
        realTaylor N f ((u : ℂ) + Complex.I * (w : ℂ)).re
          ((u : ℂ) + Complex.I * (w : ℂ)).im) = realTaylor N f u := by
      funext w
      simp
    rw [vertical, sub_self, norm_zero]
    exact mul_nonneg positive.le (pow_nonneg (abs_nonneg v) _)
  real_jet_bound := bounded

variable {m k : ℕ} {F : FlagSignature m k}

private def complexBackgroundLog (P : FreePath F) (background : ℂ → ComplexSpace m)
    (i : Fin m) (z : ℂ) : ℂ :=
  if h : i ∈ range F.freeNode then P.freeLog z h.choose
  else (∑ j : Fin m, if j > i then (F.coefficient i j : ℂ) *
    Complex.exp (complexBackgroundLog P background j z) else 0) + background z i
termination_by m - i.val
decreasing_by have := Fin.lt_def.mp ‹i < _›; omega

private theorem complexBackgroundLog_free (P : FreePath F) (background : ℂ → ComplexSpace m)
    (l : Fin k) (z : ℂ) :
    complexBackgroundLog P background (F.freeNode l) z = P.freeLog z l := by
  have membership : F.freeNode l ∈ range F.freeNode := ⟨l, rfl⟩
  rw [complexBackgroundLog, dif_pos membership]
  exact congrArg (P.freeLog z) (F.freeNode.injective membership.choose_spec)

private theorem complexBackgroundLog_dependency (P : FreePath F) (background : ℂ → ComplexSpace m)
    {i : Fin m} (dependent : i ∉ range F.freeNode) (z : ℂ) :
    complexBackgroundLog P background i z =
      (∑ j : Fin m, (F.coefficient i j : ℂ) * Complex.exp (complexBackgroundLog P background j z)) +
        background z i := by
  rw [complexBackgroundLog, dif_neg dependent]
  apply congrArg (fun w : ℂ => w + background z i)
  apply Finset.sum_congr rfl
  intro j _
  by_cases later : i < j
  · simp [later]
  · simp [later, F.triangular i j (le_of_not_gt later)]

private theorem complexBackgroundLog_smooth (P : FreePath F) {background : ℂ → ComplexSpace m}
    {D : Set ℂ} (openD : IsOpen D) (smooth : ContDiffOn ℝ (⊤ : ℕ∞) background D) (inside : D ⊆ P.domain)
    (i : Fin m) : ContDiffOn ℝ (⊤ : ℕ∞) (complexBackgroundLog P background i) D := by
  suffices all : ∀ d (j : Fin m), m - j.val = d →
      ContDiffOn ℝ (⊤ : ℕ∞) (complexBackgroundLog P background j) D from all _ i rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i depth
    by_cases free : i ∈ range F.freeNode
    · obtain ⟨l, rfl⟩ := free
      have column : AnalyticOnNhd ℂ (fun z => P.freeLog z l) D := by
        intro z hz
        exact (analyticAt_pi_iff.mp (P.freeLog_analytic z (inside hz))) l
      exact ((column.restrictScalars (𝕜 := ℝ)).contDiffOn openD.uniqueDiffOn).congr
        (fun z _ => complexBackgroundLog_free P background l z)
    · have formula : complexBackgroundLog P background i = fun z =>
          (∑ j : Fin m, if i < j then (F.coefficient i j : ℂ) *
            Complex.exp (complexBackgroundLog P background j z) else 0) + background z i := by
        funext z
        rw [complexBackgroundLog, dif_neg free] <;> simp only [dite_eq_ite]
      rw [formula]
      refine (ContDiffOn.sum fun j _ => ?_).add ((contDiff_apply ℝ ℂ i).comp_contDiffOn smooth)
      by_cases later : i < j
      · have val := Fin.lt_def.mp later
        simpa only [if_pos later, Function.comp_apply] using
          contDiffOn_const.mul ((Complex.contDiff_exp (𝕜 := ℝ)).comp_contDiffOn
            (ih (m - j.val) (by omega) j rfl))
      · simpa only [if_neg later] using (contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : ℂ => (0 : ℂ)) D)

/-- The determination with a prescribed smooth background. Source: `02-flags.tex:352–364`. -/
def BandDetermination.ofBackground (P : FreePath F) (b : ℂ → ComplexSpace m) {D : Set ℂ} (openD : IsOpen D)
    (smooth : ContDiffOn ℝ (⊤ : ℕ∞) b D) (inside : D ⊆ P.domain) : BandDetermination P where
  domain := D
  domain_open := openD
  background := b
  background_smooth := smooth
  logarithm := complexBackgroundLog P b
  logarithm_smooth := complexBackgroundLog_smooth P openD smooth inside
  free_identity := fun z _ l => complexBackgroundLog_free P b l z
  dependency_identity := fun z _ _ dependent => complexBackgroundLog_dependency P b dependent z

/-- The reference angular logarithms are determined by the actual free path
and the prescribed Taylor backgrounds, before a complex root is chosen.
Source: `02-flags.tex:352–364`; `04-calculus.tex:795–812`. -/
def BandDetermination.ofReferenceTaylor (P : FreePath F) (N : ℕ) {D : Set ℂ}
    (openD : IsOpen D) (inside : D ⊆ P.domain) :
    BandDetermination P := by
  let b := fun z : ℂ => fun i =>
    realTaylor N (fun t => (P.referenceBackground t i : ℂ)) z.re z.im
  have smooth : ContDiffOn ℝ (⊤ : ℕ∞) b D :=
    (contDiff_pi.mpr fun i => taylorBackground_smooth N
      (Complex.ofRealCLM.contDiff.comp (contDiff_pi.mp P.referenceBackground_smooth i))).contDiffOn
  exact {
    domain := D
    domain_open := openD
    background := b
    background_smooth := smooth
    logarithm := complexBackgroundLog P b
    logarithm_smooth := complexBackgroundLog_smooth P openD smooth inside
    free_identity := fun z _ l => complexBackgroundLog_free P b l z
    dependency_identity := fun z _ i dependent => complexBackgroundLog_dependency P b dependent z
  }

#print axioms ControlledBackground.ofReferenceTaylor
#print axioms BandDetermination.ofReferenceTaylor

end Hilbert16.CleanRoom
