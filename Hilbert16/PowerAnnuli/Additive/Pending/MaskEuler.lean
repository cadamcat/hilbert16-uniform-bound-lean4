import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.PowerAnnuli.Additive.ResidualBase
/-!
# The rate Euler operator of a function of the pure profiles
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint
open Hilbert16.BoxKernels (argOrdC argProfC rateEuler mkArgC)
open Hilbert16.AdditivePrimitives (coordDeriv)

private theorem profA_mkArgC {k r : ℕ} (ω : ComplexSpace k) (X : ComplexSpace r) (z : ℂ) :
    argProfC (mkArgC ω X z) = X := by
  funext i; simp [argProfC, mkArgC]

private theorem profA_pureMask {k r : ℕ} (b : Fin r → ℚ) (w : ComplexSpace (k + r + 1)) :
    argProfC (pureMask b w) = fun j => if b j = 0 then argProfC w j else 0 := by
  dsimp [pureMask]
  rw [profA_mkArgC]

private def pureMaskL {k r : ℕ} (b : Fin r → ℚ) :
    ComplexSpace (k + r + 1) →L[ℂ] ComplexSpace (k + r + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := pureMask b
      map_add' := fun w w' => by
        funext i
        refine Fin.addCases (fun m => ?_) (fun m => ?_) i
        · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
          · simp [pureMask, mkArgC, argOrdC]
          · simp only [pureMask, mkArgC, argProfC, Fin.append_left, Fin.append_right,
              Pi.add_apply]
            split_ifs <;> simp
        · simp [pureMask, mkArgC]
      map_smul' := fun c w => by
        funext i
        refine Fin.addCases (fun m => ?_) (fun m => ?_) i
        · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
          · simp [pureMask, mkArgC, argOrdC]
          · simp only [pureMask, mkArgC, argProfC, Fin.append_left, Fin.append_right,
              Pi.smul_apply, RingHom.id_apply]
            split_ifs <;> simp
        · simp [pureMask, mkArgC] }

private theorem pureMaskL_apply {k r : ℕ} (b : Fin r → ℚ) (w : ComplexSpace (k + r + 1)) :
    pureMaskL b w = pureMask b w := rfl

private def singleProf {k r : ℕ} (j : Fin r) : ComplexSpace (k + r + 1) :=
  Pi.single (Fin.castAdd 1 (Fin.natAdd k j)) 1

private theorem mkArgC_zero {k r : ℕ} :
    mkArgC (0 : ComplexSpace k) (0 : ComplexSpace r) (0 : ℂ) = 0 := by
  funext m
  refine Fin.addCases (fun m => ?_) (fun m => ?_) m
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp [mkArgC]
    · simp [mkArgC]
  · simp [mkArgC]

private theorem argOrdC_singleProf {k r : ℕ} (j : Fin r) :
    argOrdC (singleProf (k := k) j) = 0 := by
  funext l
  simp only [argOrdC, singleProf, Pi.single_apply, Pi.zero_apply]
  have : Fin.castAdd 1 (Fin.castAdd r l) ≠ Fin.castAdd 1 (Fin.natAdd k j) := by
    intro h
    have hval := congr_arg Fin.val h
    dsimp at hval
    have hl := l.isLt
    omega
  simp [this]

private theorem last_singleProf {k r : ℕ} (j : Fin r) :
    singleProf (k := k) j (Fin.last (k + r)) = 0 := by
  simp only [singleProf, Pi.single_apply]
  have : (Fin.last (k + r) : Fin (k + r + 1)) ≠ Fin.castAdd 1 (Fin.natAdd k j) := by
    intro h
    have hval := congr_arg Fin.val h
    dsimp [Fin.last] at hval
    have hj := j.isLt
    omega
  simp [this]

private theorem argProfC_singleProf {k r : ℕ} (j : Fin r) :
    argProfC (singleProf (k := k) j) = (Pi.single j 1 : ComplexSpace r) := by
  funext j'
  simp only [argProfC, singleProf, Pi.single_apply]
  by_cases hj : j' = j
  · subst hj; simp
  · have : Fin.castAdd 1 (Fin.natAdd k j') ≠ Fin.castAdd 1 (Fin.natAdd k j) := by
      intro h
      have hval := congr_arg Fin.val h
      dsimp at hval
      exact hj (Fin.ext (by omega))
    simp [hj, this]

private theorem mkArgC_singleProf {k r : ℕ} (j : Fin r) :
    mkArgC (0 : ComplexSpace k) (Pi.single j (1 : ℂ)) (0 : ℂ) =
      singleProf (k := k) j := by
  funext m
  refine Fin.addCases (fun m => ?_) (fun m => ?_) m
  · refine Fin.addCases (fun l => ?_) (fun j' => ?_) m
    · simp only [mkArgC, singleProf, Fin.append_left, Pi.zero_apply, Pi.single_apply]
      have : Fin.castAdd 1 (Fin.castAdd r l) ≠ Fin.castAdd 1 (Fin.natAdd k j) := by
        intro h
        have hval := congr_arg Fin.val h
        dsimp at hval
        have hl := l.isLt
        omega
      simp [this]
    · simp only [mkArgC, singleProf, Fin.append_left, Fin.append_right, Pi.single_apply]
      by_cases hj : j' = j
      · subst hj; simp
      · have : Fin.castAdd 1 (Fin.natAdd k j') ≠ Fin.castAdd 1 (Fin.natAdd k j) := by
          intro h
          have hval := congr_arg Fin.val h
          dsimp at hval
          exact hj (Fin.ext (by omega))
        simp [hj, this]
  · have hm : m = 0 := Subsingleton.elim _ _
    subst hm
    simp only [mkArgC, singleProf, Fin.append_right, Pi.single_apply]
    have : (Fin.natAdd (k + r) (0 : Fin 1) : Fin (k + r + 1)) ≠
        Fin.castAdd 1 (Fin.natAdd k j) := by
      intro h
      have hval := congr_arg Fin.val h
      dsimp at hval
      have hj := j.isLt
      omega
    simp [this]

private theorem pureMask_singleProf {k r : ℕ} (b : Fin r → ℚ) (j : Fin r) :
    pureMask b (singleProf (k := k) j) =
      if b j = 0 then singleProf (k := k) j else 0 := by
  dsimp [pureMask]
  rw [argOrdC_singleProf, last_singleProf, argProfC_singleProf]
  by_cases hb : b j = 0
  · simp only [hb, ite_true]
    have hprof : (fun j' : Fin r => if b j' = 0 then (Pi.single j (1 : ℂ) : ComplexSpace r) j' else 0) =
        (Pi.single j (1 : ℂ) : ComplexSpace r) := by
      funext j'
      by_cases hj : j' = j
      · subst hj; simp [hb]
      · simp [hj]
    rw [hprof, mkArgC_singleProf]
  · simp only [hb, ite_false]
    have hprof : (fun j' : Fin r => if b j' = 0 then (Pi.single j (1 : ℂ) : ComplexSpace r) j' else 0) =
        (0 : ComplexSpace r) := by
      funext j'
      by_cases hj : j' = j
      · subst hj; simp [hb]
      · simp [hj]
    rw [hprof, mkArgC_zero]

private theorem coordDeriv_comp_pureMask {k r : ℕ} (b : Fin r → ℚ)
    (g : ComplexSpace (k + r + 1) → ℂ) (w : ComplexSpace (k + r + 1))
    (hg : DifferentiableAt ℂ g (pureMask b w)) (i : Fin (k + r + 1)) :
    coordDeriv i (fun w => g (pureMask b w)) w =
      fderiv ℂ g (pureMask b w) (pureMask b (Pi.single i 1)) := by
  have hdiff : DifferentiableAt ℂ (pureMaskL b) w := (pureMaskL b).differentiableAt
  have hg' : DifferentiableAt ℂ g (pureMaskL b w) := by rw [pureMaskL_apply]; exact hg
  have hfd : fderiv ℂ (g ∘ ⇑(pureMaskL b)) w =
      (fderiv ℂ g (pureMaskL b w)).comp (fderiv ℂ (⇑(pureMaskL b)) w) :=
    fderiv_comp w hg' hdiff
  have hcomp : (fun w => g (pureMask b w)) = g ∘ ⇑(pureMaskL b) := rfl
  rw [coordDeriv, hcomp, hfd, (pureMaskL b).fderiv, ContinuousLinearMap.comp_apply,
    pureMaskL_apply, pureMaskL_apply]

/- Proof sketch. `pureMask b` is complex linear (continuous linear map `P`), so by the chain rule
`coordDeriv i (g ∘ P) w = fderiv ℂ g (P w) (P (Pi.single i 1))`. For a profile index
`i = Fin.castAdd 1 (Fin.natAdd k j)`: if `b j = 0`, `P (Pi.single i 1) = Pi.single i 1`, so the
term is `coordDeriv i g (P w)` and `argProfC w j = argProfC (P w) j`; if `b j ≠ 0`,
`P (Pi.single i 1) = 0` and also `argProfC (P w) j = 0`, so both terms of the sums vanish.
Sum termwise (`Finset.sum_congr`). -/
/-- For `g` differentiable at the masked point, the rate Euler operator of
`g ∘ pureMask b` at `w` equals that of `g` at `pureMask b w`, for rates that
equal anything on the fast profiles. -/
theorem rateEuler_pureMask {k r : ℕ} (rt : Fin r → ℚ) (b : Fin r → ℚ)
    (g : ComplexSpace (k + r + 1) → ℂ) (w : ComplexSpace (k + r + 1))
    (hg : DifferentiableAt ℂ g (pureMask b w)) :
    rateEuler rt (fun w => g (pureMask b w)) w = rateEuler rt g (pureMask b w) := by
  unfold rateEuler
  refine Finset.sum_congr rfl fun j _ => ?_
  set i : Fin (k + r + 1) := Fin.castAdd 1 (Fin.natAdd k j)
  have hsingle : (Pi.single i (1 : ℂ) : ComplexSpace (k + r + 1)) = singleProf (k := k) j := rfl
  rw [coordDeriv_comp_pureMask b g w hg i, hsingle, pureMask_singleProf]
  have hprof := congr_fun (profA_pureMask b w) j
  by_cases hb : b j = 0
  · simp only [hb, ite_true] at hprof ⊢
    rw [hprof, coordDeriv, hsingle]
  · simp only [hb, ite_false] at hprof ⊢
    rw [hprof, map_zero]
    ring

end Hilbert16.PowerAnnuli

