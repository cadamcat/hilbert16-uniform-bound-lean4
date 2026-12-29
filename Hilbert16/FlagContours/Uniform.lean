import Hilbert16.FlagContours.UniformRows
import Hilbert16.FlagContours.UniformError
/-!
# Uniform contours over a tail of anchors

For controlled variations of the explicit paths of a saturated sequence, with
backgrounds controlled to Taylor order at least two, the contour construction
holds on every path of a tail of anchors with common constants, powers and
error modulus, and the first room contains each anchor.
-/

noncomputable section

namespace Hilbert16.FlagContours

open Hilbert16.Blueprint Hilbert16.FlagPaths
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J N : ℕ} {V : ControlledPathVariations X J}

/-- Node values are eventually large enough for the background comparison. -/
theorem uniform_num (hA : Saturated A) (hJ : 1 ≤ J) (c : ℝ) :
    Tail (startOf V) (fun q u => ∀ i : Fin m,
      c * Real.sqrt ((V.path q).referenceLog i u) ≤ (V.path q).referenceLog i u) := by
  have hall : ∀ i, Good V 1 i := good_all hA le_rfl hJ
  have hexp : Tail (startOf V) (fun q u => ∀ i, Real.exp u ≤ pathLog V q i u) :=
    Tail.all fun i => (hall i).exp_le
  refine (hexp.and (Tail.start_ge (tendsto_startOf V) (c ^ 2 + 1))).mono
    fun q u _ ⟨he, hs⟩ i => ?_
  have hf : c ^ 2 + 1 ≤ (V.path q).referenceLog i u := by
    have := Real.add_one_le_exp u; have := he i; simp only [pathLog] at this; linarith
  have hf0 : 0 ≤ (V.path q).referenceLog i u := by nlinarith
  have hs := Real.sqrt_nonneg ((V.path q).referenceLog i u)
  have hss := Real.sq_sqrt hf0
  have hcs : c ≤ Real.sqrt ((V.path q).referenceLog i u) := by
    rcases le_or_gt c 0 with h | h
    · linarith
    · rw [show c = Real.sqrt (c ^ 2) from (Real.sqrt_sq h.le).symm]
      exact Real.sqrt_le_sqrt (by linarith)
  calc c * Real.sqrt ((V.path q).referenceLog i u)
      ≤ Real.sqrt ((V.path q).referenceLog i u) * Real.sqrt ((V.path q).referenceLog i u) :=
        mul_le_mul_of_nonneg_right hcs hs
    _ = (V.path q).referenceLog i u := Real.mul_self_sqrt hf0

end Hilbert16.FlagContours

namespace Hilbert16.FlagContours

open Hilbert16.Blueprint Hilbert16.FlagPaths
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J N : ℕ} {V : ControlledPathVariations X J}

/-- The common error modulus of a tail. -/
def tailError (U : UniformPathEstimates V N) (first : ℕ) (hfirst : U.first ≤ first)
    (hgaps : ∀ M, Tail (startOf V) (fun q u => ∀ i l : Fin m, i < l →
      M ≤ (V.path q).referenceLog i u - (V.path q).referenceLog l u)) : VanishingModulus where
  value u := U.error.value u + (U.exceptional_error 8).value u +
    gapSup V U.constant U.polylogPower first u
  nonnegative u := by
    have := U.error.nonnegative u; have := (U.exceptional_error 8).nonnegative u
    have := gapSup_nonneg (V := V) U.constant U.polylogPower first u; linarith
  tends_zero := by
    have h1 := U.error.tends_zero
    have h2 := (U.exceptional_error 8).tends_zero
    have h3 := tendsto_gapSup U U.constant_positive.le U.polylogPower hfirst hgaps
    simpa using (h1.add h2).add h3

end Hilbert16.FlagContours
