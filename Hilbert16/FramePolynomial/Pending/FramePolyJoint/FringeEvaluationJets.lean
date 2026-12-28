import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FringeEvaluation
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Jets of the polynomial frame child evaluation

Source: 04-calculus.tex:245–313.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

variable (A : PacketTuple C s) (X O : PacketRequest m n k b) (hXO : X.Refines O)
  {ι : Type} (T : ControlledPacketTests F b O ι)
  (source : ∀ e i, PacketEvaluation (A.core e)
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (context : ∀ i, PacketEvaluation C
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e i, (source e i).lift = (context i).lift)
  (i : ι) (t : TransitionRequest m) (hj : t.band.val + 1 < m)

/-- The selected input child retains the original input jet on the fringe. -/
theorem frameSubFringeEvaluation_input_jet (e : Fin s) (α : Space (t.band.val + 1))
    (paid : ∀ β ∈ polyRawSourcePrefixes A t.sign (.input e)
        (⟨t.band.val + 1, hj⟩ : Fin m).castSucc α,
      FrameFringeOperandRequested X t hj β)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (frameSubFringeEvaluation A X O hXO T source context bands i t hj (.input e) α paid).jet word z =
      ((source e i).raw t.sign ⟨(⟨t.band.val + 1, hj⟩ : Fin m).castSucc, α⟩).jet word z := rfl

/-- The summands of a selected child use the same fringe domain. -/
theorem frameSubFringeEvaluation_add_jet (f g : PacketPolynomial s) (α : Space (t.band.val + 1))
    (paid : ∀ β ∈ polyRawSourcePrefixes A t.sign (.add f g)
        (⟨t.band.val + 1, hj⟩ : Fin m).castSucc α,
      FrameFringeOperandRequested X t hj β)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (frameSubFringeEvaluation A X O hXO T source context bands i t hj (.add f g) α paid).jet word z =
      (frameSubFringeEvaluation A X O hXO T source context bands i t hj f α
        (fun β hβ => paid β (Finset.mem_union_left _ hβ))).jet word z +
      (frameSubFringeEvaluation A X O hXO T source context bands i t hj g α
        (fun β hβ => paid β (Finset.mem_union_right _ hβ))).jet word z := rfl

/-- A product child uses the exact finite convolution on the common
fringe operand domain. -/
theorem frameSubFringeEvaluation_mul_jet (f g : PacketPolynomial s) (α : Space (t.band.val + 1))
    (hα : ∀ β ∈ polyRawSourcePrefixes A t.sign (.mul f g)
        (⟨t.band.val + 1, hj⟩ : Fin m).castSucc α,
      FrameFringeOperandRequested X t hj β)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ frameRawFringeDomain A X O hXO T source i t.sign t.band) :
    (frameSubFringeEvaluation A X O hXO T source context bands i t hj (.mul f g) α hα).jet word z =
      ∑ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign
        (⟨t.band.val + 1, hj⟩ : Fin m).castSucc α,
        ((wordSplits word).map fun qp =>
          (frameSubFringeEvaluation A X O hXO T source context bands i t hj f fib.val.1
            (fun β hβ => hα β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))).jet qp.1 z *
          (frameSubFringeEvaluation A X O hXO T source context bands i t hj g fib.val.2
            (fun β hβ => hα β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))).jet qp.2 z).sum := by
  let next : Fin m := ⟨t.band.val + 1, hj⟩
  let left (fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign next.castSucc α) :
      ∀ β ∈ polyRawSourcePrefixes A t.sign f next.castSucc fib.val.1,
        FrameFringeOperandRequested X t hj β :=
    fun β hβ => hα β (Finset.mem_biUnion.mpr ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩)
  let right (fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign next.castSucc α) :
      ∀ β ∈ polyRawSourcePrefixes A t.sign g next.castSucc fib.val.2,
        FrameFringeOperandRequested X t hj β :=
    fun β hβ => hα β (Finset.mem_biUnion.mpr ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩)
  exact rawProductEvaluation_jet_eq t.sign next.castSucc α
    (frameRawFringeDomain A X O hXO T source i t.sign t.band) (T.test i).input ((context i).lift t.sign next)
    (fun fib => frameSubFringeEvaluation A X O hXO T source context bands i t hj f fib.val.1 (left fib))
    (fun fib => frameSubFringeEvaluation A X O hXO T source context bands i t hj g fib.val.2 (right fib))
    (fun fib => frameSubFringeEvaluation_lift A X O hXO T source context bands i t hj f fib.val.1 (left fib))
    (fun fib => frameSubFringeEvaluation_lift A X O hXO T source context bands i t hj g fib.val.2 (right fib))
    word z hz

#print axioms frameSubFringeEvaluation_mul_jet

end Hilbert16.FramePolynomial
