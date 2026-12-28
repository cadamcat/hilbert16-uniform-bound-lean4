import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TermTransition
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagTransition
/-! # A presentation with another room -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The same small arguments and factors with another open room (and the zero value). -/
def presentationWithRoom {E : FlagChartExtension D} (P : FlagPresentation E)
    (U : Set ((Fin P.count → ℂ) × ComplexSpace n)) (hU : IsOpen U) : FlagPresentation E :=
  { P with room := U, room_open := hU, value := fun _ => 0, analytic := analyticOnNhd_const }

/-- The constructive bound on the matching multi-indices does not depend on the room. -/
private theorem matchesBoundAux_presentationWithRoom {E : FlagChartExtension D}
    (P : FlagPresentation E) (U : Set ((Fin P.count → ℂ) × ComplexSpace n)) (hU : IsOpen U)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (u : ℕ) :
    matchesBoundAux (presentationWithRoom P U hU) j hj α u = matchesBoundAux P j hj α u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    simp only [matchesBoundAux, ih]
    rfl

/-- The finite set of matching multi-indices does not depend on the room. -/
private theorem matchingFinset_presentationWithRoom {E : FlagChartExtension D}
    (P : FlagPresentation E) (U : Set ((Fin P.count → ℂ) × ComplexSpace n)) (hU : IsOpen U)
    (j : ℕ) (hj : j ≤ m) (α : Space j) :
    matchingFinset (presentationWithRoom P U hU) j hj α = matchingFinset P j hj α := by
  unfold matchingFinset
  rw [matchesBoundAux_presentationWithRoom]
  rfl

/-- The parameterized extraction does not see the room.

Proof sketch: first `matchesBoundAux (presentationWithRoom P U hU) j hj α u = matchesBoundAux P j hj α u`
by induction on `u` (`zero`: `rfl`; `succ`: `simp only [matchesBoundAux, ih]` then `rfl`; the counts,
exponents and `Early` agree definitionally). Then `matchingFinset` agrees (`unfold matchingFinset`, rewrite
the bound, `rfl`), and `paramExtract` (`PrefixShifts.lean:1943`) is a sum over `matchingFinset` of terms whose
points and shifted arguments are definitionally those of `P` (`unfold paramExtract`, `rw`, `rfl`).
Source: `07-regular.tex:436–447`. -/
theorem paramExtract_presentationWithRoom {E : FlagChartExtension D} (P : FlagPresentation E)
    (U : Set ((Fin P.count → ℂ) × ComplexSpace n)) (hU : IsOpen U)
    (f : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ) (qFn : ComplexSpace (n + k) → ℂ)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k)) :
    paramExtract (presentationWithRoom P U hU) f qFn j hj α x = paramExtract P f qFn j hj α x := by
  unfold paramExtract
  rw [matchingFinset_presentationWithRoom]
  rfl

theorem presentationWithRoom_degrees {E : FlagChartExtension D} (P : FlagPresentation E)
    (U : Set ((Fin P.count → ℂ) × ComplexSpace n)) (hU : IsOpen U)
    (j : ℕ) (hj : j < m) (α : Space j) (c : ℝ) :
    (presentationWithRoom P U hU).transitionDegree j hj α c = P.transitionDegree j hj α c ∧
    (presentationWithRoom P U hU).matchDegree j hj.le α = P.matchDegree j hj.le α ∧
    (presentationWithRoom P U hU).droppedPairs j hj α c (P.transitionDegree j hj α c) =
      P.droppedPairs j hj α c (P.transitionDegree j hj α c) ∧
    (∀ β, (presentationWithRoom P U hU).nodeExponent j hj β = P.nodeExponent j hj β) ∧
    (∀ x, (presentationWithRoom P U hU).pointAt (j + 1) x = P.pointAt (j + 1) x) ∧
    (∀ t x, (presentationWithRoom P U hU).argument t x = P.argument t x) ∧
    (∀ t x, (presentationWithRoom P U hU).shifted (j + 1) t x = P.shifted (j + 1) t x) ∧
    (∀ t, (presentationWithRoom P U hU).Current j t ↔ P.Current j t) ∧
    (∀ γ β, (presentationWithRoom P U hU).Matches (j + 1) hj γ β ↔ P.Matches (j + 1) hj γ β) :=
  ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => Iff.rfl,
    fun _ _ => Iff.rfl⟩

end Hilbert16.AdditiveA
