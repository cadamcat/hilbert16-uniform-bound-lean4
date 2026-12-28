import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TrialBlock
/-!
# Power domains at every prefix of the finite calculation

Separate the source and image estimates of the square map from the
estimates on its independent equation inputs. The latter include the
trial tube about the graph at a regular solve. All powers are fixed
before the accuracy.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E}

namespace Layout

/-- At each selected index the clock supplies the fixed original inputs.
The moving coordinates come from the image of the final anchor at the
prefix. Both balls use the width at that same selected index.
Source: `05-elimination.tex:413–435,649–673`. -/
def boundsAt (L : Layout C e r) (time : ℕ → ℕ) (point : ℕ → Space (X.n + e))
    (ρ : ℕ → ℝ) (order : ℕ) (powers : Powers) (accuracy : Option ℕ) : Prop :=
  ∃ c a₀ a₁ K : ℝ, 0 < c ∧ 0 < a₀ ∧ 0 < a₁ ∧ 0 < K ∧
  ∀ᶠ a in atTop,
    let t := time a
    let rad := c * ρ a ^ powers.availableSource
    let srad := a₀ * ρ a ^ powers.inverseSource
    let irad := a₁ * ρ a ^ powers.image
    let z := point a
    let f := L.square t
    ball z rad ⊆ L.domain t ∧ ball z srad ⊆ L.domain t ∧
    (∀ y ∈ ball z rad, ∀ j, 1 ≤ j → j ≤ max order 2 →
      ‖iteratedFDeriv ℝ j f y‖ ≤ K * (ρ a ^ powers.forward j)⁻¹ ∧
      ‖iteratedFDeriv ℝ j (L.output t) y‖ ≤ K * (ρ a ^ powers.record j)⁻¹) ∧
    (fderiv ℝ f z).IsInvertible ∧
    ‖(fderiv ℝ f z).inverse‖ ≤ K * (ρ a ^ powers.inverseJacobian)⁻¹ ∧
    ∃ B : PowerInverse f z (ρ a) srad irad K order powers.inverseJacobian
        powers.inverseDerivative K,
      ∀ p, accuracy = some p → ∀ y ∈ ball (f z) irad,
        ‖L.inverseRecords t B.inverse y‖ ≤ K * ρ a ^ p

/-- Source ball and forward jets at a transported prefix.
The completed endpoint has its own inverse estimate.
Source: `05-elimination.tex:413–418,649–673`. -/
def forwardAt (L : Layout C e r) (time : ℕ → ℕ) (point : ℕ → Space (X.n + e))
    (ρ : ℕ → ℝ) (order : ℕ) (powers : Powers) : Prop :=
  ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
  ∀ᶠ a in atTop,
    let t := time a
    let rad := c * ρ a ^ powers.availableSource
    let z := point a
    ball z rad ⊆ L.domain t ∧
    ∀ y ∈ ball z rad, ∀ j, 1 ≤ j → j ≤ max order 2 →
      ‖iteratedFDeriv ℝ j (L.square t) y‖ ≤ K * (ρ a ^ powers.forward j)⁻¹ ∧
      ‖iteratedFDeriv ℝ j (L.output t) y‖ ≤ K * (ρ a ^ powers.record j)⁻¹

theorem boundsAt.forward {L : Layout C e r} {time : ℕ → ℕ} {point : ℕ → Space (X.n + e)}
    {ρ : ℕ → ℝ} {order : ℕ} {powers : Powers} {accuracy : Option ℕ}
    (h : L.boundsAt time point ρ order powers accuracy) :
    L.forwardAt time point ρ order powers := by
  obtain ⟨c, _, _, K, hc, _, _, hK, near⟩ := h
  exact ⟨c, K, hc, hK, near.mono fun _ hi => ⟨hi.1, hi.2.2.1⟩⟩

#print axioms boundsAt.forward

theorem boundsAt_self (L : Layout C e r) (ρ : ℕ → ℝ) (order : ℕ)
    (powers : Powers) (accuracy : Option ℕ) :
    L.boundsAt id L.anchor ρ order powers accuracy ↔ L.Bounds ρ order powers accuracy := Iff.rfl

end Layout

namespace Segment

variable (C : Segment X I E)

open Classical in
/-- Freeze precisely the old free variables. All other coordinates
remain independent, including a trial unknown. -/
def freeze (Z : Endpoint source) (a : ℕ) (x : Space (Z.n + Z.k)) : Space (Z.n + Z.k) :=
  fun i => if ∃ j, i.val = Z.n + (C.retention.free j).val then Z.anchors.point a i else x i

/-- A ball at fixed original free variables, with absolute increments
in the added ones. Source: `05-elimination.tex:96–98,495–506`. -/
def box (Z : Endpoint source) (a : ℕ) (radius : ℝ) : Set (Space (Z.n + Z.k)) :=
  {x | dist x (Z.anchors.point a) < radius ∧ C.freeze Z a x = x}

/-- Transport the selected final point through the remaining steps.
An adjustment can change the point while preserving its index.
Source: `05-elimination.tex:383–400,425–435`. -/
def hitAt (_C : Segment X I E) (Z : Endpoint source) (h : Z.Earlier E) (a : ℕ) : Space (Z.n + Z.k) :=
  Z.inputAt E h (E.anchors.point a)

/-- Width of the start chart at the selected index. -/
def hitScale (ρ : ℕ → ℝ) : ℕ → ℝ := ρ ∘ I.indexAt E C.earlier

open Classical in
def freezeAt (Z : Endpoint source) (q x : Space (Z.n + Z.k)) : Space (Z.n + Z.k) :=
  fun i => if ∃ j, i.val = Z.n + (C.retention.free j).val then q i else x i

def boxAt (Z : Endpoint source) (q : Space (Z.n + Z.k)) (rad : ℝ) : Set (Space (Z.n + Z.k)) :=
  {x | dist x q < rad ∧ C.freezeAt Z q x = x}

/-- Every independently accessible prefix, including the equation
before solving it, has its source and derivative powers. All records
are projections of the same input map to the augmented start.
Source: `05-elimination.tex:413–418,495–506,660–668`. -/
def Independent (Z : Endpoint source) (ρ : ℕ → ℝ) (order : ℕ) (powers : Powers) : Prop :=
  ∃ (old : I.Earlier Z) (tail : Z.Earlier E), ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
  ∀ᶠ a in atTop,
    let q := C.hitAt Z tail a
    let w := C.hitScale ρ a
    ∀ x ∈ C.boxAt Z q (c * w ^ powers.availableSource),
      x ∈ Z.field.core.realDomain ∧ I.inputAt Z old x ∈ I.field.core.realDomain ∧
      ∀ j, 1 ≤ j → j ≤ max order 2 →
        ‖iteratedFDeriv ℝ j (I.inputAt Z old ∘ C.freezeAt Z q) x‖ ≤ K * (w ^ powers.forward j)⁻¹

/-- The tube about the actual regular branch. Vary all unknowns
of the block together, with earlier coordinates independent.
The full Jacobian of the selected equation vector is tested on
this same tube.
Source: `04-calculus.tex:210–221`, `05-elimination.tex:319–332,428–435,528–573`. -/
def Tube (U V : Endpoint source) (ρ : ℕ → ℝ) (order : ℕ) (D : PrefixData I) (i : ℕ)
    (l : ℕ) {q d : ℕ} (idx : Fin q → Fin (d+1)) : Prop :=
  ∃ (_old : I.Earlier V) (graph : U.Earlier V) (tail : V.Earlier E) (dim : U.n = l + q)
    (count : d = U.d), ∃ c c' K : ℝ, 0 < c ∧ 0 < c' ∧ 0 < K ∧
    ∀ᶠ a in atTop,
      let r := C.hitScale ρ a
      let f := U.equations idx count
      let g := U.inputAt V graph
      let v := C.hitAt V tail a
      ∀ y ∈ C.boxAt V v (c * r ^ (D.powers (i + 1)).availableSource),
        y ∈ V.field.core.realDomain ∧ f (g y) = 0 ∧
        ∀ t : Space q, ‖t‖ ≤ c' * r ^ D.trial i →
          let x := U.trialPoint dim (g y) (U.trialValues dim (g y) + t)
          x ∈ U.field.core.realDomain ∧
          (∀ l, 1 ≤ l → l ≤ max order 2 →
            ‖iteratedFDeriv ℝ l (f ∘ C.freezeAt U (g v)) x‖ ≤ K * (r ^ D.graphDerivative i l)⁻¹) ∧
          let J := fderiv ℝ (f ∘ U.trialPoint dim x) (U.trialValues dim x)
          J.IsInvertible ∧ ‖J.inverse‖ ≤ K * (r ^ D.regularInverse i)⁻¹

/-- Uniform mixed jet estimates in the independent coordinates
before the prefix maps. Ordinary backgrounds, bounded records and
absolute free increments are differentiated together. The power
ball varies only the coordinates used by the local inverse.
Source: `05-elimination.tex:118–131,156–173,508–526`. -/
def generatorRoom (ρ : ℕ → ℝ) (order : ℕ) (D : PrefixData I) : Prop :=
  ∀ γ ∈ D.generators,
    let logFactor := fun x => -(∑ i, γ i * I.field.scale x i)
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ N : ℕ, ∀ᶠ a in atTop,
      let q := C.atStart (E.anchors.point a)
      let w := C.hitScale ρ a
      ∀ x ∈ C.boxAt I q (c * w ^ (D.powers 0).availableSource),
        x ∈ I.field.core.realDomain ∧ |logFactor x - logFactor q| ≤ Real.log 2 ∧
        ∀ j, 1 ≤ j → j ≤ max order 2 →
          ‖iteratedFDeriv ℝ j logFactor x‖ ≤ K * (1 + |Real.log w|) ^ N

/-- Test the generators at the actual placements of the completed
hit on each prefix. Before solving a transverse equation this uses
the value on the graph, since the width may have very different
sizes elsewhere on the ordinary box.
Source: `05-elimination.tex:69–82,295–308,419–423,508–526,668–671`. -/
def GeneratorsAt (Z : Endpoint source) (ρ : ℕ → ℝ) (D : PrefixData I) : Prop :=
  ∃ (h : Z.Earlier E) (same : I.m = Z.m), ∀ γ ∈ D.generators,
    Factors.moderate γ
      (fun a i => Z.field.scale (Z.inputAt E h (E.anchors.point a)) (Fin.cast same i))
      (ρ ∘ I.indexAt E C.earlier)

/-- The suffix lands in the actual chart of this prefix. -/
def throughPrefix {Z : Endpoint source} (B : Segment X I Z) : Prop :=
  ∃ h : Z.Earlier E, ∀ a,
    let x := Z.inputAt E h (E.anchors.point a)
    x ∈ Z.field.core.realDomain ∧ B.input x = C.input (E.anchors.point a)

def centered {Z : Endpoint source} {B : Segment X I Z} (L : Layout B e r) : Prop :=
  ∀ a, L.assemble a (L.anchor a) = Z.anchors.point a

/-- The retained initial chart and the actual chronological prefix.
The source ball and forward estimates retain the still-unconsumed
exogenous inputs. The ball is
centered at the transported final point. The same suffix gives
the physical hit and the clock for the fixed free inputs.
Source: `05-elimination.tex:413–418,653–673,970–982`. -/
def Completed (j : ℕ) (ρ : ℕ → ℝ) (order : ℕ) (D : PrefixData I) : Prop :=
  let Z := C.stage j
  let i := C.structuralIndex j
  ∃ (B : Segment X I Z) (tail : Z.Earlier E),
    B.retention = C.retention ∧ B.clock = C.clock ∧ B.changes = C.changes.take j ∧
    (∀ a, let q := C.hitAt Z tail a
          q ∈ Z.field.core.realDomain ∧ B.input q = C.input (E.anchors.point a)) ∧
    ∃ (e r : ℕ) (L : Layout B e r),
      let time := Z.indexAt E tail
      let point := fun a l => C.hitAt Z tail a (L.perm (Fin.castAdd X.k l))
      (∀ᶠ a in atTop, L.assemble (time a) (point a) = C.hitAt Z tail a) ∧
      List.ofFn L.records = D.recordOrder i ∧ List.ofFn L.exogenous = D.exogenousOrder i ∧
      L.forwardAt time point (C.hitScale ρ) order (D.powers i)

/-- Restrictions occur only in exact mode. A full-dimensional
segment additionally has a square layout and its actual inverse. -/
def noRestriction : Prop :=
  ∀ (l : ℕ), Change.restrict l ∉ C.changes

end Segment

/-- The fixed profile of the entire family is tested against every
chronological prefix, through the independent trial step and the
regular solve of each block. A single set of exponents suffices for
all refinements. Constants and tail starts may depend on the member.
Source: `05-elimination.tex:403–435,495–588,649–673`. -/
def PrefixInvariant (C : Segment X I E) (D : PrefixData I) (ρ : ℕ → ℝ) (order : ℕ) : Prop :=
  D.agrees C ∧ C.noRestriction ∧ C.generatorRoom ρ order D ∧
  (∀ j, j ≤ C.changes.length →
    C.Completed j ρ order D ∧ C.GeneratorsAt (C.stage j) ρ D) ∧
  ∀ j < C.changes.length,
    let a := C.structuralIndex j
    ∀ i, C.boundary j ≤ i → i < C.boundary (j + 1) →
      let U := E.atStep i
      C.Independent U ρ order (D.powers a) ∧ C.GeneratorsAt U ρ D ∧
      (∀ (l q d : ℕ) (c : Space l) (r : Space q) (idx : Fin q → Fin (d + 1)),
        E.instructions[i]? = some (.solve c r idx) →
        C.Tube U (E.atStep (i + 1)) ρ order D a l idx)

/-- Include the bounds of the displayed endpoint layout, including
the order of its actual records. Source: `05-elimination.tex:649–673`. -/
def Layout.Controlled (L : Layout C e r) (D : PrefixData I)
    (ρ : ℕ → ℝ) (order : ℕ) (accuracy : Option ℕ) : Prop :=
  C.Hits ∧ PrefixInvariant C D ρ order ∧
  List.ofFn L.records = D.recordOrder D.shape.length ∧
  List.ofFn L.exogenous = D.exogenousOrder D.shape.length ∧
  L.Bounds (C.hitScale ρ) order (D.powers D.shape.length) accuracy

end Hilbert16.CleanRoom
