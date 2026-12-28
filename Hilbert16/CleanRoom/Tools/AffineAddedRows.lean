import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.FlagSequences.ExtensionTransport
import Hilbert16.FlagSequences.Extensions
/-! Numerical background rows introduced by a logarithmic
insertion are affine in only the newly added ordinary coordinates.
Source: `02-flags.tex:120–158,159–188`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FlagSequences

open Filter Set Hilbert16.Blueprint
open scoped Topology

/-- The newly dependent backgrounds use only added ordinary
coordinates. This includes an old free node converted into a
dependent logarithm. -/
def RetainingExtension.AddedAffineRows {m k n : ℕ} {F : FlagSignature m k} {A : OrdinaryFlag F n}
    (E : RetainingExtension A) : Prop :=
  ∀ j, j ∉ range E.signature.freeNode →
    (∀ i, i ∉ range F.freeNode → E.oldNode i ≠ j) →
    ∃ (c : ℝ) (g : Space E.ordinaryCount →L[ℝ] ℝ),
      (∀ x, (∀ i, i ∉ range E.retainedOrdinary → x i = 0) → g x = 0) ∧
      ∀ a, E.flag.sequence.background a j = c + g (E.flag.ordinary a)

namespace RetainingExtension.AddedAffineRows

variable {m k n : ℕ} {F : FlagSignature m k} {A : OrdinaryFlag F n}

theorem refl : (RetainingExtension.refl A).AddedAffineRows := by
  intro j dep fresh
  exact (fresh j dep rfl).elim

theorem restrict (s : ℕ → ℕ) (hs : StrictMono s) : (RetainingExtension.restrict A s hs).AddedAffineRows := by
  intro j dep fresh
  exact (fresh j dep rfl).elim

/-- Through a further retaining extension, an old added affine
background is pulled back on its old ordinary slots, and all newly
introduced affine backgrounds are independent of those slots. -/
theorem trans {E : RetainingExtension A} {D : RetainingExtension E.flag}
    (before : E.AddedAffineRows) (after : D.AddedAffineRows) : (E.trans D).AddedAffineRows := by
  intro j dep fresh
  by_cases old : ∃ i, i ∉ range E.signature.freeNode ∧ D.oldNode i = j
  · obtain ⟨i,hi,rfl⟩ := old
    have new : ∀ l, l ∉ range F.freeNode → E.oldNode l ≠ i := by
      intro l hl eq
      exact fresh l hl (congrArg D.oldNode eq)
    obtain ⟨c,g,zero,eq⟩ := before i hi new
    let π := ordinaryCoordinateProjection D.retainedOrdinary
    refine ⟨c,g.comp π,fun x hx => ?_,fun a => ?_⟩
    · apply zero
      intro l hl
      change x (D.retainedOrdinary l) = 0
      apply hx
      rintro ⟨r,er⟩
      apply hl
      exact ⟨r,D.retainedOrdinary.injective er⟩
    · change D.flag.sequence.background a (D.oldNode i) = c + g (π (D.flag.ordinary a))
      rw [D.old_background _ _ hi,retained_ordinary_projection D,eq]
  · have new : ∀ i, i ∉ range E.signature.freeNode → D.oldNode i ≠ j := by
      intro i hi eq
      exact old ⟨i,hi,eq⟩
    obtain ⟨c,g,zero,eq⟩ := after j dep new
    refine ⟨c,g,fun x hx => zero x ?_,eq⟩
    intro i hi
    apply hx
    rintro ⟨r,er⟩
    exact hi ⟨E.retainedOrdinary r,er⟩

end RetainingExtension.AddedAffineRows

#print axioms RetainingExtension.AddedAffineRows.trans

end Hilbert16.FlagSequences
