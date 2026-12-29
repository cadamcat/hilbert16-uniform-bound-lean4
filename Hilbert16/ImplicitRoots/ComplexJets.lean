import Hilbert16.ImplicitRoots.ComplexGraph
/-!
# Finite independent jets of regular complex roots

The uniform implicit-graph bounds give one constant, depending only on the
dimensions, the order, the field bound and the inverse bound, for all
independent root jets, and the same constant times the supplied numerical
small factor for every jet containing a marked source slot.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Set Filter Metric
open scoped Topology ContDiff
open Hilbert16.Blueprint

variable {p q : ℕ}

theorem complexFrame_coord_apply {n : ℕ} (s : ComplexDerivativeSlot n) (w : ComplexSpace n) :
    (complexFrame n).coord s w = if s.2 then (w s.1).im else (w s.1).re := by
  rcases s with ⟨j, _ | _⟩ <;> simp [complexFrame]

theorem complexFrame_vec_marked {n : ℕ} {slots : Set (ComplexDerivativeSlot n)}
    {slot : ComplexDerivativeSlot n} (h : slot ∈ slots) :
    ∀ s ∉ slots, (complexFrame n).coord s ((complexFrame n).vec slot) = 0 := by
  intro s hs
  rw [complexFrame_coord_vec, if_neg]
  rintro rfl
  exact hs h

theorem complexVectorJet_eq_iteratedFDeriv {n : ℕ} {f : ComplexSpace n → ComplexSpace q}
    {O : Set (ComplexSpace n)} (hO : IsOpen O) {k : ℕ} (hf : ContDiffOn ℝ k f O)
    (word : List (ComplexDerivativeSlot n)) (hw : word.length ≤ k) {x : ComplexSpace n}
    (hx : x ∈ O) :
    complexVectorJet word f x = iteratedFDeriv ℝ (word.map (complexFrame n).vec).length f x
      (fun i => (word.map (complexFrame n).vec).get i) := by
  rw [complexVectorJet_eq_dirJet hO hf word hw x hx,
    dirJet_eq_iteratedFDeriv hO hf _ (by simpa using hw) x hx]

end Hilbert16.ImplicitRoots

namespace Hilbert16.Blueprint.Packages

open Set Filter Metric Hilbert16.ImplicitRoots

end Hilbert16.Blueprint.Packages
