import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionOrder
/-! # The four center alternatives in simultaneous elimination

A visible center scale is taken from the first monomial of the
actual output slot on its hit subsequence. The other alternative
uses the deferred center family at its inherited tolerance.
Source: `05-elimination.tex:710–1036`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

def centerCall (X : Endpoint source) (i : Fin (X.d+1)) (r : ℕ) (mode : Mode)
    (Z : Endpoint source) (j : Fin (Z.d+1)) (l : ℕ) (s : ℕ → ℕ)
    (w : ℕ → ℝ) (θ : NumericalWidth) : Prop :=
  projected X i r Z j l s w ∧ floorChoice mode s w θ ∧
  (Visible θ (Z.samples j) ∨ FloorNegligible θ (Z.samples j))

/-- The selected realization has bounded transverse ratio on a
subsequence. Its denominator is the positive root of its own
monomial, at the same hits.
Source: `05-elimination.tex:750–765`. -/
def boundedRatio (Z : Endpoint source) (j : Fin (Z.d+1)) (l : ℕ) (w : ℕ → ℝ) : Prop :=
  Reached source fun I => Reached source fun E =>
    ∃ (C : Segment Z I E) (r : ℕ) (L : Layout C 0 r) (ok : L.Regular),
      E.UnitAt (C.outputSlot j ok.1.slots) ∧
      (∀ order : ℕ, ∃ D : PrefixData I,
        L.Controlled D (fun a => min 1 |Z.samples j (C.clock a)|) order none) ∧
      ∃ (nz : ¬ (E.slots (C.outputSlot j ok.1.slots)).core.tree.array.IsZero)
        (K : ℝ), 0 < K ∧ ∃ᶠ a in atTop,
          |w (C.index a)| ≤ K *
            (E.leadingSize (C.outputSlot j ok.1.slots) nz a) ^ (1 / (2 * (l : ℝ)))

variable (origin : RootCertificate P A)

/-- A zero subsequence of the regular coordinate uses exact
restriction and the lower-dimensional assertion.
Source: `05-elimination.tex:710–726`. -/
def Restriction : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r mode, 1 < r →
    active X i mode r → restrictible X i r mode → lower origin.prepared X.n → answer X i mode

/-- Store the even sum at the projected center and select its
numerical alternative before using the induction hypothesis.
Source: `05-elimination.tex:593–605,710–750`. -/
def Project : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r mode, 1 < r →
    active X i mode r → ¬ restrictible X i r mode →
    Reached origin.prepared fun Z => ∃ j l s w θ, centerCall X i r mode Z j l s w θ

/-- Rescale by the center monomial and use the smaller-order
induction after correcting the lifted hit.
Source: `05-elimination.tex:750–816,1016–1036`. -/
def Bounded : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r mode, 1 < r →
    active X i mode r → ∀ Z j l s w θ,
    centerCall X i r mode Z j l s w θ → Visible θ (Z.samples j) →
    boundedRatio Z j l w → (∀ p < r, atOrder origin.prepared X.n p) → answer X i mode

/-- When no visible output has a bounded subsequence, promote
the transverse value and use the nonzero top Taylor coefficient.
Source: `05-elimination.tex:818–834`. -/
def Unbounded : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r mode, 1 < r →
    active X i mode r → ∀ Z j l s w θ,
    centerCall X i r mode Z j l s w θ → Visible θ (Z.samples j) →
    VisibleOutput Z j → ¬ boundedRatio Z j l w → answer X i mode

/-- Promote the nonzero transverse value after the negligible
center's choices and calibrate at its reference records.
Source: `05-elimination.tex:836–869,984–1015`. -/
def Promote : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r mode, 1 < r →
    active X i mode r → ∀ Z j l s w θ,
    centerCall X i r mode Z j l s w θ → FloorNegligible θ (Z.samples j) →
    CoarseOutput Z j θ → transverse mode s w θ → answer X i mode

/-- Pass the inherited floor to the projected center. Its active
choices precede the width and all thickness powers precede accuracy.
Source: `05-elimination.tex:870–1036`. -/
def Thickness : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r mode, 1 < r →
    active X i mode r → ∀ Z j l s w θ,
    centerCall X i r mode Z j l s w θ → FloorNegligible θ (Z.samples j) →
    CoarseOutput Z j θ → inherited mode s θ → FloorNegligible θ w → answer X i mode

end Hilbert16.CleanRoom.InductionCases
