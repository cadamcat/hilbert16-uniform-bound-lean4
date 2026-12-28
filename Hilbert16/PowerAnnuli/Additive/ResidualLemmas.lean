import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.AnnularDiagonal
/-!
# Elementary facts on the residual arguments

Blocks of assembled arguments, the pure mask (idempotent, norm-decreasing,
reading only the ordinary block and the profiles), base boxes, and the rate
Euler operator at zero profiles.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint
open Hilbert16.BoxKernels (argOrdC argProfC baseBoxC polyC rateEuler mkArgC conjC)

variable {k r : ℕ}

theorem ordA_mkArgC (ω : ComplexSpace k) (X : ComplexSpace r) (z : ℂ) :
    argOrdC (mkArgC ω X z) = ω := by
  funext i; simp [argOrdC, mkArgC]

theorem profA_mkArgC (ω : ComplexSpace k) (X : ComplexSpace r) (z : ℂ) :
    argProfC (mkArgC ω X z) = X := by
  funext i; simp [argProfC, mkArgC]

theorem lastA_mkArgC (ω : ComplexSpace k) (X : ComplexSpace r) (z : ℂ) :
    mkArgC ω X z (Fin.last _) = z := by
  have : (Fin.last (k + r) : Fin (k + r + 1)) = Fin.natAdd (k + r) (0 : Fin 1) := rfl
  rw [this]; simp [mkArgC]

theorem mkArgC_eta (w : ComplexSpace (k + r + 1)) :
    mkArgC (argOrdC w) (argProfC w) (w (Fin.last _)) = w := by
  funext i
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp [mkArgC, argOrdC]
    · simp [mkArgC, argProfC]
  · have hm : m = 0 := Subsingleton.elim _ _
    subst hm
    simp [mkArgC]
    rfl

theorem baseBoxA_mono {ω₀ : ComplexSpace k} {s t : ℝ} (h : s ≤ t) :
    baseBoxC (r := r) ω₀ s ⊆ baseBoxC ω₀ t :=
  fun _ hw => ⟨hw.1.trans_le h, hw.2.trans_le h⟩

/-- The masked profile block. -/
def maskProf (b : Fin r → ℚ) (X : ComplexSpace r) : ComplexSpace r :=
  fun j => if b j = 0 then X j else 0

theorem norm_maskProf_le (b : Fin r → ℚ) (X : ComplexSpace r) : ‖maskProf b X‖ ≤ ‖X‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  unfold maskProf
  split_ifs
  · exact norm_le_pi_norm X j
  · simp

theorem maskProf_maskProf (b : Fin r → ℚ) (X : ComplexSpace r) :
    maskProf b (maskProf b X) = maskProf b X := by
  funext j; unfold maskProf; split_ifs <;> rfl

theorem pureMask_eq (b : Fin r → ℚ) (w : ComplexSpace (k + r + 1)) :
    pureMask b w = mkArgC (argOrdC w) (maskProf b (argProfC w)) (w (Fin.last _)) := rfl

theorem ordA_pureMask (b : Fin r → ℚ) (w : ComplexSpace (k + r + 1)) :
    argOrdC (pureMask b w) = argOrdC w := by
  rw [pureMask_eq, ordA_mkArgC]

theorem profA_pureMask (b : Fin r → ℚ) (w : ComplexSpace (k + r + 1)) :
    argProfC (pureMask b w) = maskProf b (argProfC w) := by
  rw [pureMask_eq, profA_mkArgC]

theorem lastA_pureMask (b : Fin r → ℚ) (w : ComplexSpace (k + r + 1)) :
    pureMask b w (Fin.last _) = w (Fin.last _) := by
  rw [pureMask_eq, lastA_mkArgC]

theorem pureMask_pureMask (b : Fin r → ℚ) (w : ComplexSpace (k + r + 1)) :
    pureMask b (pureMask b w) = pureMask b w := by
  rw [pureMask_eq (w := pureMask b w), ordA_pureMask, profA_pureMask, lastA_pureMask,
    maskProf_maskProf, ← pureMask_eq]

theorem pureMask_mem_baseBox (b : Fin r → ℚ) {ω₀ : ComplexSpace k} {ρ : ℝ}
    {w : ComplexSpace (k + r + 1)} (hw : w ∈ baseBoxC ω₀ ρ) : pureMask b w ∈ baseBoxC ω₀ ρ := by
  refine ⟨?_, ?_⟩
  · rw [ordA_pureMask]; exact hw.1
  · rw [profA_pureMask]; exact (norm_maskProf_le b _).trans_lt hw.2

/-- A function reading only the ordinary block and the profiles, composed with
the mask, again reads only them. -/
theorem read_comp_pureMask (b : Fin r → ℚ) {g : ComplexSpace (k + r + 1) → ℂ}
    (hg : ∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → g w = g w')
    (w w' : ComplexSpace (k + r + 1)) (h1 : argOrdC w = argOrdC w')
    (h2 : argProfC w = argProfC w') : g (pureMask b w) = g (pureMask b w') := by
  refine hg _ _ ?_ ?_
  · rw [ordA_pureMask, ordA_pureMask, h1]
  · rw [profA_pureMask, profA_pureMask, h2]

/-- The mask as a continuous complex-linear map. -/
def pureMaskL (b : Fin r → ℚ) : ComplexSpace (k + r + 1) →L[ℂ] ComplexSpace (k + r + 1) :=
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

theorem pureMaskL_apply (b : Fin r → ℚ) (w : ComplexSpace (k + r + 1)) :
    pureMaskL b w = pureMask b w := rfl

theorem pureMask_complexify (b : Fin r → ℚ) (x : Space (k + r + 1)) :
    pureMask b (complexify x) =
      complexify (fun i => (pureMask b (complexify x) i).re) := by
  funext i
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp [pureMask, mkArgC, argOrdC, complexify]
    · simp only [pureMask, mkArgC, argProfC, Fin.append_left, Fin.append_right, complexify]
      split_ifs <;> simp
  · simp [pureMask, mkArgC, complexify]

theorem zeroProfA_mem {ω₀ : ComplexSpace k} {ρ : ℝ} (hρ : 0 < ρ) {w : ComplexSpace (k + r + 1)}
    (hw : w ∈ baseBoxC ω₀ ρ) : zeroProfA w ∈ baseBoxC ω₀ ρ := by
  refine ⟨?_, ?_⟩
  · rw [zeroProfA, ordA_mkArgC]; exact hw.1
  · rw [zeroProfA, profA_mkArgC, norm_zero]; exact hρ

theorem pureMask_zeroProfA (b : Fin r → ℚ) (w : ComplexSpace (k + r + 1)) :
    pureMask b (zeroProfA w) = zeroProfA (pureMask b w) := by
  rw [pureMask_eq, zeroProfA, zeroProfA, ordA_mkArgC, profA_mkArgC, lastA_mkArgC, ordA_pureMask,
    lastA_pureMask]
  congr 1
  funext j; simp [maskProf]

/-- The rate Euler operator vanishes at zero profiles. -/
theorem rateEuler_zeroProfA (rt : Fin r → ℚ) (F : ComplexSpace (k + r + 1) → ℂ)
    (w : ComplexSpace (k + r + 1)) : rateEuler rt F (zeroProfA w) = 0 := by
  unfold rateEuler
  refine Finset.sum_eq_zero fun j _ => ?_
  have : argProfC (zeroProfA w) j = 0 := by rw [zeroProfA, profA_mkArgC]; rfl
  rw [this, mul_zero, zero_mul]

/-- The pure part reads only the ordinary block and the profiles, and does
not see the fast profiles. -/
theorem diagInput_read (f : ComplexSpace (k + r + 1) → ℂ) (b : Fin r → ℚ)
    (w w' : ComplexSpace (k + r + 1)) (h1 : argOrdC w = argOrdC w')
    (h2 : argProfC w = argProfC w') : diagInput f b w = diagInput f b w' := by
  unfold diagInput factorAt
  rw [ordA_pureMask, ordA_pureMask, profA_pureMask, profA_pureMask, h1, h2]

theorem diagInput_pureMask (f : ComplexSpace (k + r + 1) → ℂ) (b : Fin r → ℚ)
    (w : ComplexSpace (k + r + 1)) : diagInput f b (pureMask b w) = diagInput f b w := by
  unfold diagInput; rw [pureMask_pureMask]

end Hilbert16.PowerAnnuli
