import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Tag-preserving bridges and request-scoped controls

A new locally analytic expression is evaluated on the determination the
test already carries. The representative at that tag is the old
representative, read through the operation. Rooms and precision are chosen
from the finite request and one controlled family, before any particular
seed is supplied.

Source: `03-separation.tex:62–112`; `04-calculus.tex:34–77,90–100,184–241,291–312,351–403,407–429`.
-/

noncomputable section

namespace Hilbert16.PacketDesign

open Hilbert16.Blueprint
open scoped BigOperators

/-- Every new representative is an old representative at the image of its
tag. The complex map is the identity when the operation does not change
space, and a chart or section map when it does. -/
def ComplexRepresentativeBridge {TagN TagO : Type} {nN nO : ℕ}
    (gN : LiftedFunction TagN nN) (gO : LiftedFunction TagO nO)
    (complexMap : ComplexSpace nN → ComplexSpace nO)
    (liftMap : TagN → TagO) : Prop :=
  ∀ rN : gN.Representative, ∃ rO : gO.Representative,
    gO.tag rO = liftMap (gN.tag rN) ∧
      ∀ x ∈ gN.domain rN, complexMap x ∈ gO.domain rO ∧
        gN.value rN x = gO.value rO (complexMap x)

theorem ComplexRepresentativeBridge.tag_of_representative
    {TagN TagO : Type} {nN nO : ℕ}
    {gN : LiftedFunction TagN nN} {gO : LiftedFunction TagO nO}
    {complexMap : ComplexSpace nN → ComplexSpace nO} {liftMap : TagN → TagO}
    (h : ComplexRepresentativeBridge gN gO complexMap liftMap)
    (rN : gN.Representative) :
    ∃ rO : gO.Representative, gO.tag rO = liftMap (gN.tag rN) := by
  obtain ⟨rO, htag, _⟩ := h rN
  exact ⟨rO, htag⟩

/-- Real directions, as complex slots with vanishing imaginary part. -/
def realDirectionSlots {n : ℕ} : List (Fin n) → List (ComplexDerivativeSlot n) :=
  List.map (fun j => (j, false))

/-- A sum uses both summands at the sum's own tag. -/
def SumBridge {Tag : Type} {n : ℕ}
    (g1 g2 g : LiftedFunction Tag n) : Prop :=
  ∀ r : g.Representative, ∃ r1 : g1.Representative, ∃ r2 : g2.Representative,
    g1.tag r1 = g.tag r ∧ g2.tag r2 = g.tag r ∧
      ∀ x ∈ g.domain r, x ∈ g1.domain r1 ∧ x ∈ g2.domain r2 ∧
        g.value r x = g1.value r1 x + g2.value r2 x

/-- A product uses both factors at the product's own tag. -/
def ProductBridge {Tag : Type} {n : ℕ}
    (g1 g2 g : LiftedFunction Tag n) : Prop :=
  ∀ r : g.Representative, ∃ r1 : g1.Representative, ∃ r2 : g2.Representative,
    g1.tag r1 = g.tag r ∧ g2.tag r2 = g.tag r ∧
      ∀ x ∈ g.domain r, x ∈ g1.domain r1 ∧ x ∈ g2.domain r2 ∧
        g.value r x = g1.value r1 x * g2.value r2 x

/-- A fixed independent derivative, taken in real coordinate directions
before the path is substituted. -/
def DerivativeBridge {Tag : Type} {n : ℕ} (word : List (Fin n))
    (gOld gNew : LiftedFunction Tag n) : Prop :=
  ∀ rNew : gNew.Representative, ∃ rOld : gOld.Representative,
    gOld.tag rOld = gNew.tag rNew ∧
      ∀ x ∈ gNew.domain rNew, x ∈ gOld.domain rOld ∧
        gNew.value rNew x =
          complexIndependentJet (realDirectionSlots word) (gOld.value rOld) x

/-- Multiplication by `h^γ = exp(-∑ γ_i Z_i)`. Each `Z_i` is the scale
`exp` of the logarithm at the same tag, not the logarithm itself.
Source: `02-flags.tex:73–80`; `04-calculus.tex:191–196,344–346`. -/
def MonomialBridge {Tag : Type} {n m : ℕ}
    (logs : Fin m → LiftedFunction Tag n) (γ : Fin m → ℝ)
    (gOld gNew : LiftedFunction Tag n) : Prop :=
  ∀ rNew : gNew.Representative, ∃ rOld : gOld.Representative,
    ∃ rLog : ∀ i, (logs i).Representative,
      gOld.tag rOld = gNew.tag rNew ∧
        (∀ i, (logs i).tag (rLog i) = gNew.tag rNew) ∧
        ∀ x ∈ gNew.domain rNew,
          x ∈ gOld.domain rOld ∧
            (∀ i, x ∈ (logs i).domain (rLog i)) ∧
            gNew.value rNew x =
              Complex.exp (-∑ i, (γ i : ℂ) *
                Complex.exp ((logs i).value (rLog i) x)) *
                gOld.value rOld x

/-- A complex analytic operation applied to finitely many values at one
common tag. Source: `04-calculus.tex:623–651`. -/
def JointAnalyticBridge {Tag : Type} {n N : ℕ}
    (Hc : (Fin N → ℂ) → ℂ)
    (gOld : Fin N → LiftedFunction Tag n) (gNew : LiftedFunction Tag n) : Prop :=
  ∀ rNew : gNew.Representative, ∃ rOld : ∀ i, (gOld i).Representative,
    (∀ i, (gOld i).tag (rOld i) = gNew.tag rNew) ∧
      ∀ x ∈ gNew.domain rNew,
        (∀ i, x ∈ (gOld i).domain (rOld i)) ∧
          gNew.value rNew x = Hc (fun i => (gOld i).value (rOld i) x)

/-- Differentiate an old representative in one real slot, then read it on
the image of a chart or center section. Tags travel by `liftMap`.
Source: `05-elimination.tex:710–748`; `04-calculus.tex:407–429`. -/
def DerivativePullbackBridge {TagN TagO : Type} {nN nO : ℕ}
    (order : ℕ) (slot : Fin nO)
    (gOld : LiftedFunction TagO nO) (gNew : LiftedFunction TagN nN)
    (complexMap : ComplexSpace nN → ComplexSpace nO)
    (liftMap : TagN → TagO) : Prop :=
  ∀ rNew : gNew.Representative, ∃ rOld : gOld.Representative,
    gOld.tag rOld = liftMap (gNew.tag rNew) ∧
      ∀ x ∈ gNew.domain rNew, complexMap x ∈ gOld.domain rOld ∧
        gNew.value rNew x =
          complexIndependentJet (List.replicate order (slot, false))
            (gOld.value rOld) (complexMap x)

/-- Precision floor and jet bound chosen from one controlled family, before
any seed. Truncation depth is the plan's `PrefixTruncation`, already fixed
on `D.plan`. `A.threshold` is that family's rate-threshold record; it is not
`PacketResponse.bounds.threshold`. `A.geometry_error` is the flag geometry
error modulus; it is not an ordinary Taylor-error constant.
`PacketResponse.domain_subset` narrows the fringe. This record stores only
the precision floor and the jet bound that the response comparison uses.
No pointwise convergence radius is stored.
Source: `04-calculus.tex:34–77,291–312,407–429`; `05-elimination.tex:650–658`. -/
structure RequestScopedControls where
  precision : ℝ
  precision_pos : 0 < precision
  jetBound : ℝ
  jetBound_pos : 0 < jetBound

/-- Every seed of one controlled family is answered by a response whose
precision is at least the family floor and whose raw-growth constant is at
most the family jet bound. Both constants are chosen before the seed.
Source: `04-calculus.tex:46–77,223–231`. -/
def UniformSeedResponse {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (D : PacketData C) : Prop :=
  ∀ (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (D.plan R).working ι),
    A.Covers (D.plan R).comparisons →
      ∃ controls : RequestScopedControls,
        ∀ E : ∀ i, PacketEvaluation C (A.test i),
          ∃ resp : PacketResponse A E,
            controls.precision ≤ resp.bounds.sourcePrecision ∧
              controls.precision ≤ resp.bounds.fringePrecision ∧
                controls.precision ≤ resp.bounds.joinPrecision ∧
                  resp.bounds.constant ≤ controls.jetBound

theorem UniformSeedResponse.toEstimates
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C}
    (h : UniformSeedResponse D) :
    ∀ (R : PacketRequest m n k b) (ι : Type)
      (A : ControlledPacketTests F b (D.plan R).working ι),
      A.Covers (D.plan R).comparisons →
        ∀ E : ∀ i, PacketEvaluation C (A.test i),
          Nonempty (PacketResponse A E) := by
  intro R ι A hcov E
  obtain ⟨_controls, hE⟩ := h R ι A hcov
  obtain ⟨resp, _, _, _, _⟩ := hE E
  exact ⟨resp⟩

#print axioms ComplexRepresentativeBridge.tag_of_representative
#print axioms UniformSeedResponse.toEstimates

end Hilbert16.PacketDesign
