import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Finite demands and quantitative control systems

A demand retains every request item except the good-collar caps. Common
controls record the actual geometric and ordinary-test bounds of a family.
A control system may also retain a source-frame carrier, with an actual-family
bounding relation whose realization is sound in the current coordinates.
Source: 03-separation.tex:91–112,185–204; 04-calculus.tex:34–77,407–429.
-/

noncomputable section

namespace Hilbert16.Blueprint

/-- A finite demand with its good-collar caps forgotten. Source precision and
the current-level loss constant depend on this shape and on the family's
controls, not on `maximumJoinEpsilon`.
Source: 04-calculus.tex:46–77,410–429; 03-separation.tex:95–105,185–204. -/
structure CapFreeDemand (m n k : ℕ) (b : Space n) where
  labels : Finset (Bool × PacketLabel m)
  retainedJoins : Finset (Fin m)
  domainUses : List (PacketDomainUse m)
  minimumSideWeight : ℝ
  minimumSideWeight_positive : 0 < minimumSideWeight
  derivatives : Finset (List (ComplexDerivativeSlot (n + k)))
  derivatives_sublist : SublistClosed derivatives
  transitions : List (TransitionRequest m)
  normalizations : Finset (NormalizationRequest m)
  jetOrder : ℕ
  taylorOrder : ℕ
  backstep : ℝ
  backstep_positive : 0 < backstep
  angularBufferPowers : List ℕ
  safeIntervalLength : ℝ
  safeIntervalLength_positive : 0 < safeIntervalLength
  collarWindowConstant : ℝ
  collarWindowConstant_positive : 0 < collarWindowConstant
  ordinary : OrdinaryRoom n b
  ordinaryDomainRequirements : List (Set (ComplexSpace n)) := []

/-- The backstep of a caps-free shape is nonnegative. -/
theorem CapFreeDemand.backstep_nonnegative {m n k : ℕ} {b : Space n}
    (D : CapFreeDemand m n k b) : 0 ≤ D.backstep :=
  D.backstep_positive.le

/-- The caps-free shape of a finite request. Two requests that differ only in
their collar caps have the same shape. -/
def PacketRequest.capFree {m n k : ℕ} {b : Space n}
    (R : PacketRequest m n k b) : CapFreeDemand m n k b where
  labels := R.labels
  retainedJoins := R.retainedJoins
  domainUses := R.domainUses
  minimumSideWeight := R.minimumSideWeight
  minimumSideWeight_positive := R.minimumSideWeight_positive
  derivatives := R.derivatives
  derivatives_sublist := R.derivatives_sublist
  transitions := R.transitions
  normalizations := R.normalizations
  jetOrder := R.jetOrder
  taylorOrder := R.taylorOrder
  backstep := R.backstep
  backstep_positive := R.backstep_positive
  angularBufferPowers := R.angularBufferPowers
  safeIntervalLength := R.safeIntervalLength
  safeIntervalLength_positive := R.safeIntervalLength_positive
  collarWindowConstant := R.collarWindowConstant
  collarWindowConstant_positive := R.collarWindowConstant_positive
  ordinary := R.ordinary
  ordinaryDomainRequirements := R.ordinaryDomainRequirements

/-- Common quantitative controls of a controlled family on which its source
precisions and current-level losses may depend: the common jet bound (which
also bounds the geometry constants), the vanishing moduli of the small jets
(one for each window length) and of the geometry errors, the polylogarithmic and buffer exponents, and the
two first-order Taylor-error constants of the ordinary tests. Collar caps are
not controls.
Source: 04-calculus.tex:46–62; 03-separation.tex:91–112. -/
structure FamilyPrecisionControls where
  constant : ℝ
  constant_positive : 0 < constant
  smallJets : ℝ → VanishingModulus
  geometryError : VanishingModulus
  polylogPower : ℕ
  bufferPower : ℕ
  taylorGrowth : ℝ
  taylorDrift : ℝ

/-- The family's own controls are at most `K`, window by window for the small
jets. The two Taylor clauses are the inequalities of `OrdinaryRoomGrowth` and
`OrdinaryRoomDrift` at `K`'s constants, on each member's forward range. Source: 04-calculus.tex:46–62. -/
def ControlledPacketTests.ControlledBy {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (K : FamilyPrecisionControls) : Prop :=
  A.commonBound ≤ K.constant ∧
    (∀ L u, (A.smallJets L).value u ≤ (K.smallJets L).value u) ∧
    (∀ u, A.geometry_error.value u ≤ K.geometryError.value u) ∧
    (∀ i, (A.test i).geometry.polylogPower ≤ K.polylogPower) ∧
    (∀ i, (A.test i).geometry.bufferPower ≤ K.bufferPower) ∧
    (∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      (A.test i).workingAnchor - R.backstep ≤ z.re →
      A.threshold.Ready (A.test i).path z.re →
      Real.log (max 1 ‖deriv (A.test i).ordinary.value z‖) ≤
        K.taylorGrowth * ((((A.test i).geometry.determination sign j).scale j z).re +
          (A.test i).path.enteringExceptional j)) ∧
    (∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      (A.test i).workingAnchor - R.backstep ≤ z.re → |z.im| ≤ 1 →
      ‖(A.test i).ordinary.value z -
          fun l => ((A.test i).ordinary.real_reference z.re l : ℂ)‖ ≤
        K.taylorDrift * |z.im|)

/-- Collar caps chosen after the source floor `c` and the current-level loss
constant `loss`. With `Re Z_j ≤ constant · ε_j · V_j` the first clause spends
at most half of a quarter of the floor on the contour, and the second pays the
numerical join law `joinWeight · constant · ε ≤ joinReserve · (precision ·
costLower)` for sources whose two factors are at least `c`.
Source: 03-separation.tex:191–199,1365; 04-calculus.tex:417–429. -/
def ContourCapAdmissible {m : ℕ} (loss c : ℝ) (ε : Fin m → ℝ) : Prop :=
  ∀ j, loss * ε j ≤ c / 8 ∧ loss * ε j ≤ c ^ 2

/-- Smaller collar parameters stay admissible. -/
theorem ContourCapAdmissible.mono {m : ℕ} {loss c : ℝ} {ε ε' : Fin m → ℝ}
    (h : ContourCapAdmissible loss c ε) (hloss : 0 ≤ loss) (hε : ∀ j, ε' j ≤ ε j) :
    ContourCapAdmissible loss c ε' := fun j =>
  ⟨(mul_le_mul_of_nonneg_left (hε j) hloss).trans (h j).1,
    (mul_le_mul_of_nonneg_left (hε j) hloss).trans (h j).2⟩

/-- An admissible cap pays the numerical join law of a source whose precision
and cost lower bound are both at least the floor, when the response's join
weight times the geometry constant is at most the loss constant times its
reserve. -/
theorem ContourCapAdmissible.join_le {loss c weight constant reserve precision costLower
    epsilon cap : ℝ}
    (hcap : loss * cap ≤ c ^ 2) (hloss : 0 ≤ loss) (hc : 0 ≤ c)
    (heps : 0 ≤ epsilon) (hle : epsilon ≤ cap) (hreserve : 0 ≤ reserve)
    (hweight : weight * constant ≤ loss * reserve)
    (hp : c ≤ precision) (hq : c ≤ costLower) :
    weight * constant * epsilon ≤ reserve * (precision * costLower) := by
  have h1 : weight * constant * epsilon ≤ loss * reserve * epsilon :=
    mul_le_mul_of_nonneg_right hweight heps
  have h2 : loss * epsilon ≤ c ^ 2 :=
    (mul_le_mul_of_nonneg_left hle hloss).trans hcap
  have h3 : c ^ 2 ≤ precision * costLower := by
    rw [sq]; exact mul_le_mul hp hq hc (hc.trans hp)
  calc weight * constant * epsilon ≤ loss * reserve * epsilon := h1
    _ = reserve * (loss * epsilon) := by ring
    _ ≤ reserve * (precision * costLower) :=
      mul_le_mul_of_nonneg_left (h2.trans h3) hreserve

/-- An admissible cap absorbs the current-level loss in half of a quarter of
the floor when the reserve is at most one. -/
theorem ContourCapAdmissible.absorb_le {loss c weight constant reserve epsilon cap : ℝ}
    (hcap : loss * cap ≤ c / 8) (hloss : 0 ≤ loss) (heps : 0 ≤ epsilon)
    (hle : epsilon ≤ cap) (hreserve_one : reserve ≤ 1)
    (hweight : weight * constant ≤ loss * reserve) :
    weight * constant * epsilon ≤ c / 8 := by
  have h1 : weight * constant ≤ loss :=
    hweight.trans (mul_le_of_le_one_right hloss hreserve_one)
  calc weight * constant * epsilon ≤ loss * epsilon := mul_le_mul_of_nonneg_right h1 heps
    _ ≤ loss * cap := mul_le_mul_of_nonneg_left hle hloss
    _ ≤ c / 8 := hcap

/-- A controlled family's own common bounds, including its two Taylor constants. -/
def familyControlWitness {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) :
    {K : FamilyPrecisionControls // A.ControlledBy K} :=
  ⟨{ constant := A.commonBound
     constant_positive := A.commonBound_positive
     smallJets := A.smallJets
     geometryError := A.geometry_error
     polylogPower := A.polylogBound
     bufferPower := A.bufferBound
     taylorGrowth := Classical.choose A.ordinary_room_growth
     taylorDrift := Classical.choose A.ordinary_room_drift },
   ⟨le_rfl, fun _ _ => le_rfl, fun _ => le_rfl, A.polylog_bound, A.buffer_bound,
     Classical.choose_spec A.ordinary_room_growth,
     Classical.choose_spec A.ordinary_room_drift⟩⟩

/-- A source-control carrier and its actual current-coordinate bounding semantics. -/
structure FamilyControlSystem {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R) where
  Carrier : Type
  controls : PacketRequest m n k b → Carrier → FamilyPrecisionControls
  Bounds : ∀ (R : PacketRequest m n k b) (ι : Type),
    ControlledPacketTests F b (plan R).working ι → Carrier → Prop
  sound : ∀ R ι A Q, Bounds R ι A Q → A.ControlledBy (controls R Q)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
  {b : Space n} {C : PacketCore Tag F n b}
  (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)

/-- Ordinary common controls as a source-control system. -/
def ordinarySystem : FamilyControlSystem plan where
  Carrier := FamilyPrecisionControls
  controls _ Q := Q
  Bounds _ _ A Q := A.ControlledBy Q
  sound _ _ _ _ h := h

/-- The ordinary system has an actual control witness for every controlled family. -/
def ordinarySystemWitness (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (plan R).working ι) :
    {Q : (ordinarySystem plan).Carrier // (ordinarySystem plan).Bounds R ι A Q} :=
  familyControlWitness A


end Hilbert16.Blueprint
