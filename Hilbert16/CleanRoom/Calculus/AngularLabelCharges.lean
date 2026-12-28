import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRestrictionPrecision
import Hilbert16.CleanRoom.Calculus.AngularRetainedSourceFloor
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.RequestBoundsRestriction
/-! # Physical source floors at fixed labels

The precision times the lower cost is read at the original label, for
all the words of the request. Restricting the request keeps this
physical charge. Source: 03-separation.tex:174–205; 04-calculus.tex:95–127,407–489.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.RequestBoundsRestriction Hilbert16.Blueprint.FrameEstimateRestriction
open Hilbert16.FramePolynomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- Each selected source pays its prescribed charge at its atom. -/
def HasAtomSourceCharge (B : UniformPacketBounds A E) (charge : PacketAtom C → ℝ) : Prop :=
  ∀ q : PacketSourceIndex B, charge q.atom ≤ q.term.precision * q.term.costLower

/-- Restriction reads the same atom and physical cost of the same source term. -/
theorem HasAtomSourceCharge.restrict {O S : PacketRequest m n k b} (A : ControlledPacketTests F b O ι)
    {outer : R.Refines O} {last : R.taylorOrder = O.taylorOrder}
    {E : ∀ i, PacketEvaluation C ((A.weaken outer last).test i)}
    {B : DifferentiatedPacketBounds (A.weaken outer last) E}
    (whole : S.Refines O) (small : S.Refines R) (collar : S.collarWindowConstant = R.collarWindowConstant)
    (safe : S.safeIntervalLength = R.safeIntervalLength) (backstep : S.backstep = R.backstep)
    (taylor : S.taylorOrder = O.taylorOrder) {charge : PacketAtom C → ℝ}
    (paid : HasAtomSourceCharge B.toUniformPacketBounds charge) :
    HasAtomSourceCharge (restrictBounds A whole small collar safe backstep taylor B).toUniformPacketBounds charge := by
  intro q
  exact paid (restrictIndex A whole small collar safe backstep taylor B q)

/-- Identification of the cores carries each original atom with its charge. -/
theorem HasAtomSourceCharge.castCore {K : PacketCore Tag F n b}
    {B : DifferentiatedPacketBounds A E} (same : C = K) {charge : PacketAtom C → ℝ}
    (paid : HasAtomSourceCharge B.toUniformPacketBounds charge) :
    HasAtomSourceCharge (boundsCastCore same B).toUniformPacketBounds
      (fun a => charge (cast (congrArg PacketAtom same.symm) a)) := by
  subst K
  exact paid

/-- The selected raw labels spend the prescribed physical charge at every requested word. -/
def HasRawSourceCharge (B : UniformPacketBounds A E) (labels : Finset (Bool × PacketLabel m)) (r : ℝ) : Prop :=
  ∀ (q : PacketSourceIndex B) (α : PacketLabel m), (q.sign, α) ∈ labels → q.atom = .raw q.sign α →
    r ≤ q.term.precision * q.term.costLower

theorem HasMeasuredSourceFloor.rawCharge {B : UniformPacketBounds A E} {r : ℝ}
    (all : HasMeasuredSourceFloor B r) (labels : Finset (Bool × PacketLabel m)) : HasRawSourceCharge B labels r :=
  fun q _ _ _ => all q

theorem HasRawSourceCharge.mono {B : UniformPacketBounds A E} {labels more : Finset (Bool × PacketLabel m)}
    {r r' : ℝ} (paid : HasRawSourceCharge B more r') (subset : labels ⊆ more) (le : r ≤ r') :
    HasRawSourceCharge B labels r :=
  fun q α mem eq => le.trans (paid q α (subset mem) eq)

/-- Restricting a family at fixed numerical controls keeps the physical charges of the same raw labels. -/
theorem HasRawSourceCharge.restrict {O S : PacketRequest m n k b} (A : ControlledPacketTests F b O ι)
    {outer : R.Refines O} {last : R.taylorOrder = O.taylorOrder}
    {E : ∀ i, PacketEvaluation C ((A.weaken outer last).test i)}
    {B : DifferentiatedPacketBounds (A.weaken outer last) E}
    (whole : S.Refines O) (small : S.Refines R) (collar : S.collarWindowConstant = R.collarWindowConstant)
    (safe : S.safeIntervalLength = R.safeIntervalLength) (backstep : S.backstep = R.backstep)
    (taylor : S.taylorOrder = O.taylorOrder) {labels : Finset (Bool × PacketLabel m)} {r : ℝ}
    (paid : HasRawSourceCharge B.toUniformPacketBounds labels r) :
    HasRawSourceCharge (restrictBounds A whole small collar safe backstep taylor B).toUniformPacketBounds labels r := by
  intro q α mem eq
  exact paid (restrictIndex A whole small collar safe backstep taylor B q) α mem eq

#print axioms HasRawSourceCharge.restrict
#print axioms HasAtomSourceCharge.restrict
#print axioms HasAtomSourceCharge.castCore

end Hilbert16.CleanRoom
