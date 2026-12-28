import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RetainedSourceProduct
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Supported sources under the cutoff injections of a frame polynomial

Source: 03-separation.tex:174–204; 04-calculus.tex:305–313,407–452.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Relabel only the cutoff rule of a permitted mechanism on the same flag. -/
def frameMechanismMap {C D : PacketCore Tag F n b} (f : C.Cutoff → D.Cutoff) {j : Fin m} :
    SourceMechanism C j → SourceMechanism D j
  | .cutoff c r hr hd hl cos hc => .cutoff (f c) r hr hd hl cos hc
  | .join i h => .join i h

@[simp] theorem frameMechanismMap_joinIndex {C D : PacketCore Tag F n b}
    (f : C.Cutoff → D.Cutoff) {j : Fin m} (μ : SourceMechanism C j) :
    (frameMechanismMap f μ).joinIndex = μ.joinIndex := by
  cases μ <;> rfl

/-- Two weakenings of one test have exactly the same source cost baseline. -/
theorem frameMechanismMap_baseline {C D : PacketCore Tag F n b}
    (f : C.Cutoff → D.Cutoff) {R S O : PacketRequest m n k b}
    (hRO : R.Refines O) (hSO : S.Refines O) (T : PacketTest F n b O)
    (sign : Bool) {j : Fin m} (μ : SourceMechanism C j) :
    (frameMechanismMap f μ).baseline sign (T.weaken hSO) =
      μ.baseline sign (T.weaken hRO) := by
  cases μ with
  | cutoff c r hr hd hl cos hc => cases cos <;> rfl
  | join i h => rfl

/-- Transport one actual supported source along a cutoff map whose region is unchanged.
Value, cost, cost lower bound, prefactor and precision are retained. -/
def frameSourceTransport {C D : PacketCore Tag F n b}
    (f : C.Cutoff → D.Cutoff) {R S O : PacketRequest m n k b}
    (hRO : R.Refines O) (hSO : S.Refines O) (hB : R.backstep = O.backstep)
    (T : PacketTest F n b O)
    (E : PacketEvaluation C (T.weaken hRO)) (E' : PacketEvaluation D (T.weaken hSO))
    {sign : Bool} {j : Fin m} {H H' : RateThreshold m}
    (hready : ∀ u, H'.Ready T.path u → H.Ready T.path u)
    (src : PacketSource E sign j H)
    (hregion : (frameMechanismMap f src.mechanism).region E' sign =
      src.mechanism.region E sign) : PacketSource E' sign j H' where
  mechanism := frameMechanismMap f src.mechanism
  value := src.value
  support := by rw [hregion]; exact src.support
  cost := src.cost
  costLower := src.costLower
  costLower_positive := src.costLower_positive
  cost_comparison := fun z hz hr hv => by
    rw [frameMechanismMap_baseline f hRO hSO T sign src.mechanism]
    exact src.cost_comparison z
      (T.mem_weaken_domain_of_backstep hRO hB (T.weaken_domain_subset hSO hz)) (hready _ hr) hv
  cost_positive := fun z hz hr hv => src.cost_positive z
    (T.mem_weaken_domain_of_backstep hRO hB (T.weaken_domain_subset hSO hz)) (hready _ hr) hv
  prefactor := src.prefactor
  prefactor_positive := src.prefactor_positive
  precision := src.precision
  precision_positive := src.precision_positive
  estimate := fun z hz hr => src.estimate z
    (T.mem_weaken_domain_of_backstep hRO hB (T.weaken_domain_subset hSO hz)) (hready _ hr)

section Polynomial

variable {C : PacketCore Tag F n b} {s : ℕ}
  (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) (hRO : R.Refines O) (T : PacketTest F n b O)
  (context : PacketEvaluation C (T.weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e, PacketEvaluation (A.core e)
    (T.weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e, (source e).lift = context.lift)

/-- A context source has the same support region after the left cutoff injection. -/
theorem frameContextMechanism_region (sign : Bool) {j : Fin m}
    (μ : SourceMechanism C j) :
    (frameMechanismMap (D := framePolyCore A p) Sum.inl μ).region
        (framePolyOverlayEvaluation A p R X O hsrc hXO hRO T context source bands) sign =
      μ.region context sign := by
  cases μ <;> rfl

/-- An input source has the same support region after its cutoff injection. -/
theorem frameInputMechanism_region (e : Fin s) (sign : Bool) {j : Fin m}
    (μ : SourceMechanism (A.core e) j) :
    (frameMechanismMap (D := framePolyCore A p) (fun c => Sum.inr ⟨e, c⟩) μ).region
        (framePolyOverlayEvaluation A p R X O hsrc hXO hRO T context source bands) sign =
      μ.region (source e) sign := by
  cases μ <;> rfl

/-- Read a context source in the polynomial without changing any numerical source data. -/
def frameContextSource {sign : Bool} {j : Fin m} {H H' : RateThreshold m}
    (hready : ∀ u, H'.Ready T.path u → H.Ready T.path u)
    (src : PacketSource context sign j H) :
    PacketSource (framePolyOverlayEvaluation A p R X O hsrc hXO hRO T context source bands)
      sign j H' :=
  frameSourceTransport Sum.inl (PacketRequest.frameOverlay_refines_right hXO)
    (PacketRequest.frameOverlay_refines_right hRO) rfl T context
    (framePolyOverlayEvaluation A p R X O hsrc hXO hRO T context source bands) hready src
    (frameContextMechanism_region A p R X O hsrc hXO hRO T context source bands sign src.mechanism)

/-- Read an input source in the polynomial without changing any numerical source data. -/
def frameInputSource (e : Fin s) {sign : Bool} {j : Fin m} {H H' : RateThreshold m}
    (hready : ∀ u, H'.Ready T.path u → H.Ready T.path u)
    (src : PacketSource (source e) sign j H) :
    PacketSource (framePolyOverlayEvaluation A p R X O hsrc hXO hRO T context source bands)
      sign j H' :=
  frameSourceTransport (fun c => Sum.inr ⟨e, c⟩)
    (PacketRequest.frameOverlay_refines_right hXO)
    (PacketRequest.frameOverlay_refines_right hRO) rfl T (source e)
    (framePolyOverlayEvaluation A p R X O hsrc hXO hRO T context source bands) hready src
    (frameInputMechanism_region A p R X O hsrc hXO hRO T context source bands e sign src.mechanism)

/-- A context source times a controlled factor keeps the same cutoff or join and cost,
with the stated retained precision and prefactor. -/
theorem frameContextRetainedProduct {sign : Bool} {j : Fin m} {H H' : RateThreshold m}
    (hready : ∀ u, H'.Ready T.path u → H.Ready T.path u)
    (src : PacketSource context sign j H) (f : ℂ → ℂ) (lam : ℝ)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (c : ℝ)
    (hf : ∀ z ∈ (T.geometry.room sign j).domain, H'.Ready T.path z.re → src.value z ≠ 0 →
      logPlusNorm (f z) ≤ (1 - lam) * src.precision * src.cost z + c) :
    ∃ dst : PacketSource
        (framePolyOverlayEvaluation A p R X O hsrc hXO hRO T context source bands) sign j H',
      dst.mechanism = frameMechanismMap Sum.inl src.mechanism ∧
      dst.value = (fun z => f z * src.value z) ∧ dst.cost = src.cost ∧
      dst.costLower = src.costLower ∧ dst.precision = lam * src.precision ∧
      dst.prefactor = src.prefactor * Real.exp c :=
  PacketSource.retainedProduct
    (frameContextSource A p R X O hsrc hXO hRO T context source bands hready src)
    f lam hlam hlam1 c (fun z hz => hf z (T.weaken_domain_subset
      (PacketRequest.frameOverlay_refines_right hRO) hz))

/-- An input source times a controlled factor keeps the same cutoff or join and cost,
with the stated retained precision and prefactor. -/
theorem frameInputRetainedProduct (e : Fin s) {sign : Bool} {j : Fin m}
    {H H' : RateThreshold m}
    (hready : ∀ u, H'.Ready T.path u → H.Ready T.path u)
    (src : PacketSource (source e) sign j H) (f : ℂ → ℂ) (lam : ℝ)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (c : ℝ)
    (hf : ∀ z ∈ (T.geometry.room sign j).domain, H'.Ready T.path z.re → src.value z ≠ 0 →
      logPlusNorm (f z) ≤ (1 - lam) * src.precision * src.cost z + c) :
    ∃ dst : PacketSource
        (framePolyOverlayEvaluation A p R X O hsrc hXO hRO T context source bands) sign j H',
      dst.mechanism = frameMechanismMap (fun c => Sum.inr ⟨e, c⟩) src.mechanism ∧
      dst.value = (fun z => f z * src.value z) ∧ dst.cost = src.cost ∧
      dst.costLower = src.costLower ∧ dst.precision = lam * src.precision ∧
      dst.prefactor = src.prefactor * Real.exp c :=
  PacketSource.retainedProduct
    (frameInputSource A p R X O hsrc hXO hRO T context source bands e hready src)
    f lam hlam hlam1 c (fun z hz => hf z (T.weaken_domain_subset
      (PacketRequest.frameOverlay_refines_right hRO) hz))

end Polynomial

end Hilbert16.FramePolynomial
