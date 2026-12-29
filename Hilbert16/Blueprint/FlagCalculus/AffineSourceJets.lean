import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AffineSourceEvaluation
/-! # Independent jets of original affine source functions -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- Actual equality of the original ambient source formulas transports
every independent jet of an evaluation. No equality of formal arrays is
used. Source: 04-calculus.tex:95–127,245–254. -/
theorem LiftedEvaluation.originalSourceJets {Tag : Type} {d : ℕ}
    {g : LiftedFunction Tag d} {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (E : LiftedEvaluation g D input) (f : ComplexSpace d → ℂ)
    (actual : ∀ r x, x ∈ g.domain r → g.value r x = f x)
    {z : ℂ} (hz : z ∈ D) (word : List (ComplexDerivativeSlot d)) :
    E.jet word z = complexIndependentJet word f (input z) := by
  obtain ⟨r, hr⟩ := E.sample_representative hz
  have heq : g.value r.representative =ᶠ[𝓝 (input z)] f := by
    filter_upwards [(g.domain_open r.representative).mem_nhds r.contains] with x hx
    exact actual r.representative x hx
  exact (hr word).trans (complexIndependentJet_eventuallyEq heq word).self_of_nhds

/-- A first coordinate derivative is a constant of norm at most one. -/
theorem coordinate_first_jet {d : ℕ} (j : Fin d) (slot : ComplexDerivativeSlot d) :
    ∃ v : ℂ, complexIndependentJet [slot] (fun x : ComplexSpace d => x j) =
      (fun _ => v) ∧ ‖v‖ ≤ 1 := by
  let L := (ContinuousLinearMap.proj j : ComplexSpace d →L[ℂ] ℂ).restrictScalars ℝ
  refine ⟨L (Pi.single slot.1 (if slot.2 then Complex.I else 1)), ?_, ?_⟩
  · funext x
    change fderiv ℝ L x _ = _
    rw [L.fderiv]
  · change ‖((Pi.single slot.1 (if slot.2 then Complex.I else (1 : ℂ)) : ComplexSpace d) j)‖ ≤ 1
    classical
    by_cases h : slot.1 = j
    · subst j
      simp only [Pi.single_eq_same]
      cases slot.2 <;> simp
    · simp only [Pi.single_eq_of_ne (Ne.symm h), norm_zero, zero_le_one]

/-- Every nonempty independent coordinate jet is constant, with norm at
most one. Higher derivatives vanish, before any path is substituted. -/
theorem coordinate_nonempty_jet {d : ℕ} (j : Fin d)
    (word : List (ComplexDerivativeSlot d)) (nonempty : word ≠ []) :
    ∃ v : ℂ, complexIndependentJet word (fun x : ComplexSpace d => x j) =
      (fun _ => v) ∧ ‖v‖ ≤ 1 := by
  induction word with
  | nil => exact (nonempty rfl).elim
  | cons slot rest ih =>
    cases rest with
    | nil => exact coordinate_first_jet j slot
    | cons next tail =>
      obtain ⟨v, hv, hnorm⟩ := ih (by simp)
      refine ⟨0, ?_, by simp⟩
      funext x
      change fderiv ℝ (complexIndependentJet (next :: tail)
        (fun x : ComplexSpace d => x j)) x _ = 0
      rw [hv, fderiv_const_apply]
      rfl

end Hilbert16.Blueprint
