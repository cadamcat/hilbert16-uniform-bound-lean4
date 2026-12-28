import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalPreparation
/-! # Joint frame product rule data

Source: 03-separation.tex:149–204; 04-calculus.tex:95–127,407–429.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- `X` keeps the retained joins, join epsilons and normalizations of `R` (the controls a later request
on a selected path may not change at its retained joins, `LaterRequestExtension`).
Source: 03-separation.tex:106–112,1211–1287; 04-calculus.tex:34–42. -/
def _root_.Hilbert16.Blueprint.PacketRequest.SameJoinControls (X R : PacketRequest m n k b) : Prop :=
  X.retainedJoins = R.retainedJoins ∧ X.maximumJoinEpsilon = R.maximumJoinEpsilon ∧
    X.normalizations = R.normalizations

/-- The product rule at a request `Q R` and a growth constant `g`: joint frame estimates of a tuple containing the context
and the inputs (growth `G₀`, `G`), on a family weakened to `(Q R).frameOverlay O`, give joint frame estimates on the family
weakened to `R.frameOverlay O` of every tuple of their members and the polynomial, with the same growth constants and `g`
for the polynomial, the polynomial's transitions and background transitions at the source truncations.
Source: 03-separation.tex:149–204; 04-calculus.tex:95–127,245–313,407–429. -/
def FrameProductRule {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ) : Prop :=
  ∀ (R O : PacketRequest m n k b) (hX : (Q R).Refines O) (hR : R.Refines O) {κ : Type}
    (T₀ : ControlledPacketTests F b O κ) {u : ℕ} (Z : Fin u → FrameAtom C)
    (seed : ∀ x i, PacketEvaluation (Z x).core
      ((T₀.weaken (PacketRequest.frameOverlay_refines_right hX) rfl).test i))
    (B : FrameEstimates (T₀.weaken (PacketRequest.frameOverlay_refines_right hX) rfl) u Z seed
      (fun _ _ _ _ => True))
    (c₀ : Fin u) (_hc₀ : (Z c₀).core = C) (inp : Fin s → Fin u)
    (_hinp : ∀ e, (Z (inp e)).core = A.core e),
    (∀ x i sign j, (seed x i).lift sign j = (seed c₀ i).lift sign j) →
    (∀ e, B.growthBound (inp e) = G e) → B.growthBound c₀ = G₀ →
    ∀ {t : ℕ} (Y : Fin t → FrameAtom C) (pick : Fin t → Option (Fin u))
      (seed' : ∀ e i, PacketEvaluation (Y e).core
        ((T₀.weaken (PacketRequest.frameOverlay_refines_right hR) rfl).test i)),
      (∀ e x, pick e = some x → Y e = Z x) →
      (∀ e, pick e = none → Y e = framePolyAtom A p) →
      (∀ e i sign j, (seed' e i).lift sign j = (seed c₀ i).lift sign j) →
      ∃ B' : FrameEstimates (T₀.weaken (PacketRequest.frameOverlay_refines_right hR) rfl) t Y seed'
          (fun _ _ _ _ => True),
        (∀ e x, pick e = some x → B'.growthBound e = B.growthBound x) ∧
          (∀ e, pick e = none → B'.growthBound e = g) ∧
          (∀ e, pick e = none → ∀ t ht, ((B'.bounds e).transition t ht).truncation =
            sourcePrefixTruncation (Y e).core.tree t.sign t.band t.prefixValues t.budget) ∧
          (∀ e, pick e = none → ∀ l sign j t ht matchAt,
            ((B'.bounds e).background_transition l sign j t ht matchAt).truncation =
              sourcePrefixTruncation ((Y e).core.backgroundAtlas l).tree sign j 0 t.budget) ∧
          ∀ e x, pick e = some x → ∀ i, HEq (fun c => ((B'.evaluation e i).cutoff c).lift)
            (fun c => ((B.evaluation x i).cutoff c).lift)


end Hilbert16.FramePolynomial
