import Hilbert16.Blueprint.FlagCalculus.GraphCoordinates
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientGerms
/-!
# Smooth unknown jets with independent source coordinates

Unknown derivatives are taken before any root graph is substituted.
Their ambient product-coordinate version is smooth on the original open
room and agrees with differentiation at fixed independent source input.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {p q : ℕ}

/-- The complex unknown derivative inside the full independent product
space. Source: 04-calculus.tex:1012–1031,1068–1073. -/
def jointUnknownWirtingerJet : List (Fin q) →
    ((ComplexSpace p × ComplexSpace q) → ℂ) → (ComplexSpace p × ComplexSpace q) → ℂ
  | [], f => f
  | i :: word, f => fun z => (1 / 2 : ℂ) *
      (fderiv ℝ (jointUnknownWirtingerJet word f) z (0, Pi.single i 1) -
        Complex.I * fderiv ℝ (jointUnknownWirtingerJet word f) z (0, Pi.single i Complex.I))

theorem jointUnknownWirtingerJet_smooth {D : Set (ComplexSpace p × ComplexSpace q)}
    (hD : IsOpen D) {f : (ComplexSpace p × ComplexSpace q) → ℂ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f D) (word : List (Fin q)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (jointUnknownWirtingerJet word f) D := by
  induction word with
  | nil => exact hf
  | cons i word ih =>
      have hd := ih.fderiv_of_isOpen hD (m := (⊤ : ℕ∞)) (by simp)
      exact contDiffOn_const.mul ((hd.clm_apply contDiffOn_const).sub
        (contDiffOn_const.mul (hd.clm_apply contDiffOn_const)))

/-- Equal original germs give equal actual ambient unknown-jet germs,
including all mixed source derivatives taken subsequently. -/
theorem jointUnknownWirtingerJet_eventuallyEq
    {f g : (ComplexSpace p × ComplexSpace q) → ℂ} {z : ComplexSpace p × ComplexSpace q}
    (h : f =ᶠ[𝓝 z] g) (word : List (Fin q)) :
    jointUnknownWirtingerJet word f =ᶠ[𝓝 z] jointUnknownWirtingerJet word g := by
  induction word with
  | nil => exact h
  | cons i word ih =>
      have hd := ih.fderiv (𝕜 := ℝ)
      filter_upwards [hd] with v hv
      simp only [jointUnknownWirtingerJet, hv]

/-- A fixed original scalar representative supplies a smooth unknown
jet in the original independent input ordering. -/
def originalUnknownJet {Tag : Type} {n k : ℕ}
    (f : LiftedFunction Tag ((n + q) + k)) (r : f.Representative) (word : List (Fin q)) :
    ComplexSpace ((n + q) + k) → ℂ := fun v =>
  jointUnknownWirtingerJet word (fun z => f.value r (ordinaryGraphEquiv n k q z))
    ((ordinaryGraphEquiv n k q).symm v)

theorem originalUnknownJet_smooth {Tag : Type} {n k : ℕ}
    (f : LiftedFunction Tag ((n + q) + k)) (r : f.Representative) (word : List (Fin q)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (originalUnknownJet f r word) (f.domain r) := by
  have hD : IsOpen ((ordinaryGraphEquiv n k q) ⁻¹' f.domain r) :=
    (f.domain_open r).preimage (ordinaryGraphEquiv n k q).continuous
  have hf := (f.smooth r).comp_continuousLinearMap
    ((ordinaryGraphEquiv n k q).toContinuousLinearMap.restrictScalars ℝ)
  have h := (jointUnknownWirtingerJet_smooth hD hf word).comp_continuousLinearMap
    ((ordinaryGraphEquiv n k q).symm.toContinuousLinearMap.restrictScalars ℝ)
  change ContDiffOn ℝ (⊤ : ℕ∞) (originalUnknownJet f r word)
    ((ordinaryGraphEquiv n k q).symm ⁻¹' ((ordinaryGraphEquiv n k q) ⁻¹' f.domain r)) at h
  have hroom : (ordinaryGraphEquiv n k q).symm ⁻¹'
      ((ordinaryGraphEquiv n k q) ⁻¹' f.domain r) = f.domain r := by
    ext v
    simp only [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
  rwa [hroom] at h

/-- Equal retained lifts identify the original unknown-jet functions
on their genuine common independent room. -/
theorem originalUnknownJet_overlap {Tag : Type} {n k : ℕ}
    (f : LiftedFunction Tag ((n + q) + k)) (r s : f.Representative)
    (htag : f.tag r = f.tag s) (word : List (Fin q)) :
    Set.EqOn (originalUnknownJet f r word) (originalUnknownJet f s word)
      (f.domain r ∩ f.domain s) := by
  intro v hv
  let z := (ordinaryGraphEquiv n k q).symm v
  have hroom : IsOpen ((ordinaryGraphEquiv n k q) ⁻¹' (f.domain r ∩ f.domain s)) :=
    ((f.domain_open r).inter (f.domain_open s)).preimage (ordinaryGraphEquiv n k q).continuous
  have hmem : z ∈ (ordinaryGraphEquiv n k q) ⁻¹' (f.domain r ∩ f.domain s) := by
    simpa only [z, Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hv
  have heq : (fun w => f.value r (ordinaryGraphEquiv n k q w)) =ᶠ[𝓝 z]
      (fun w => f.value s (ordinaryGraphEquiv n k q w)) := by
    filter_upwards [hroom.mem_nhds hmem] with w hw
    exact f.overlap r s htag hw
  exact (jointUnknownWirtingerJet_eventuallyEq heq word).self_of_nhds

end Hilbert16.Blueprint
