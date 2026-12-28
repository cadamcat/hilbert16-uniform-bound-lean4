import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalFlagSeed
import Hilbert16.CleanRoom.Calculus.CanonicalNativeChartTest
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
/-! # The backgrounds of the initial chart

The backgrounds of the initial chart are the holomorphic backgrounds of its extension at the ordinary part of the
input. On the compact box of the trials, inside the domain of the extension, their first derivatives are bounded.
Source: `02-flags.tex:17–49,289–407`; `04-calculus.tex:90–127,141–173,197–213,663–694,1107–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open scoped ContDiff Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- The ordinary part of a complex independent point, as a continuous linear map. -/
def ordinaryPartCLM (n k : ℕ) : ComplexSpace (n + k) →L[ℝ] ComplexSpace n :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (Fin.castAdd k a)

theorem ordinaryPartCLM_apply (x : ComplexSpace (n + k)) : ordinaryPartCLM n k x = complexOrdinaryPart x := rfl

theorem norm_ordinaryPartCLM_le (v : ComplexSpace (n + k)) : ‖ordinaryPartCLM n k v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun a => norm_le_pi_norm v _

/-- The first derivatives of the backgrounds of a chart extension at the ordinary part are bounded over a compact box
inside its domain. Source: `02-flags.tex:25–49`; `04-calculus.tex:141–158`. -/
theorem extensionBackground_derivative_bound (E : FlagChartExtension C) {box : Set (ComplexSpace n)}
    (compact : IsCompact box) (inside : box ⊆ E.domain) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (l : Fin m) (x : ComplexSpace (n + k)), complexOrdinaryPart x ∈ box →
      ∀ v : ComplexSpace (n + k),
        ‖fderiv ℝ (fun y => E.background (complexOrdinaryPart y) l) x v‖ ≤ D * ‖v‖ := by
  have smooth (l : Fin m) : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => E.background w l) E.domain :=
    ((E.background_analytic l).restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
  have each (l : Fin m) : ∃ D : ℝ, ∀ y ∈ box, ‖fderiv ℝ (fun w => E.background w l) y‖ ≤ D :=
    compact.exists_bound_of_continuousOn
      (((smooth l).continuousOn_fderiv_of_isOpen E.domain_open (by simp)).mono inside)
  choose Dl hDl using each
  refine ⟨∑ l, |Dl l|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun l x hx v => ?_⟩
  have inDom : complexOrdinaryPart x ∈ E.domain := inside hx
  have diff : DifferentiableAt ℝ (fun w => E.background w l) (complexOrdinaryPart x) :=
    ((smooth l).contDiffAt (E.domain_open.mem_nhds inDom)).differentiableAt (by simp)
  have whole : HasFDerivAt (fun y => E.background (complexOrdinaryPart y) l)
      ((fderiv ℝ (fun w => E.background w l) (complexOrdinaryPart x)).comp (ordinaryPartCLM n k)) x :=
    diff.hasFDerivAt.comp x (ordinaryPartCLM n k).hasFDerivAt
  rw [whole.fderiv, ContinuousLinearMap.comp_apply]
  calc ‖fderiv ℝ (fun w => E.background w l) (complexOrdinaryPart x) (ordinaryPartCLM n k v)‖
      ≤ ‖fderiv ℝ (fun w => E.background w l) (complexOrdinaryPart x)‖ * ‖ordinaryPartCLM n k v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (∑ l, |Dl l|) * ‖v‖ := by
        refine mul_le_mul ((hDl l _ hx).trans ((le_abs_self _).trans ?_)) (norm_ordinaryPartCLM_le v)
          (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        exact Finset.single_le_sum (f := fun l => |Dl l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)

/-- The backgrounds of the initial chart are those of its extension at the ordinary part, for every
representative. Source: `04-calculus.tex:93–122,141–173`. -/
theorem RootFrame.extensionBackgrounds {K : PacketCore (FlagLift F) F n b} (h : RootFrame C K) :
    ∃ E : FlagChartExtension C, RootFrame.SuppliesCanonically K E ∧
      (∀ x ∈ K.realDomain, ∀ i,
        ((K.realBackgroundFunction x i : ℝ) : ℂ) = E.background (fun j => (x (Fin.castAdd k j) : ℂ)) i) ∧
      ∀ sign (j l : Fin m) (r : (K.background sign j l).Representative),
        (K.background sign j l).value r = fun y => E.background (complexOrdinaryPart y) l := by
  obtain ⟨_, E, reg, logs, atlas, mark⟩ := h
  refine ⟨E, ?_, ?_, ?_⟩
  · intro W t rules rooms inside hlog
    obtain ⟨e, lift⟩ := RootFrame.canonicalSeed K reg (eq_of_heq logs) (eq_of_heq atlas) t rules rooms inside hlog
    refine ⟨e, lift, ?_⟩
    intro sign x hx
    rw [lift, eq_of_heq (mark x hx)]
    simp [RootFrame.rootMark, K.firstBand_zero]
  · intro x hx i
    have formula : K.background true K.firstBand i = flagFrameBackgroundRaw E reg i ⟨K.firstBand.castSucc, 0⟩ := by
      rw [K.background_raw_identity, eq_of_heq atlas]
      rfl
    rw [← K.realBackground_identity x hx i]
    have read : ∀ r : RepresentativeAt (K.background true K.firstBand i) (K.realLift x) (fun j => (x j : ℂ)),
        r.value = E.background (fun j => (x (Fin.castAdd k j) : ℂ)) i := by
      rw [formula]
      intro r
      change (if (0 : Space K.firstBand.castSucc.val) = 0 then
        E.background (complexOrdinaryPart (fun j => (x j : ℂ))) i else 0) = _
      rw [ite_eq_left rfl]
      rfl
    exact read _
  · intro sign j l r
    have formula : K.background sign j l = flagFrameBackgroundRaw E reg l ⟨j.castSucc, 0⟩ := by
      rw [K.background_raw_identity, eq_of_heq atlas]
      rfl
    have key : ∀ (G : LiftedFunction (FlagLift F) (n + k)), G = flagFrameBackgroundRaw E reg l ⟨j.castSucc, 0⟩ →
        ∀ r : G.Representative, G.value r = fun y => E.background (complexOrdinaryPart y) l := by
      rintro _ rfl r
      funext y
      change (if (0 : Space j.castSucc.val) = 0 then E.background (complexOrdinaryPart y) l else 0) = _
      rw [if_pos rfl]
    exact key _ formula r

#print axioms extensionBackground_derivative_bound
#print axioms RootFrame.extensionBackgrounds

end Hilbert16.CleanRoom
