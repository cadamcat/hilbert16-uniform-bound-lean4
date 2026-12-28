import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketTests
import Hilbert16.OrdinaryPacketPackages.Affine.Words
/-!
# Derivative words under a passive ordinary extension

An old derivative slot is a slot of the extended inputs through the index map
that skips the passive inputs. A finite set of new words is pushed to the old
words whose image it contains (the words without a passive slot); a finite set
of old words is pulled to its image. Jets of pulled functions along a word with
a passive slot vanish, so pushed requests drop exactly those words.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

variable {n q k : ℕ}

/-- An old derivative slot as a slot of the extended inputs. -/
def passiveLiftSlot (n q k : ℕ) (s : ComplexDerivativeSlot (n + k)) :
    ComplexDerivativeSlot ((n + q) + k) :=
  (passiveInputIndex n q k s.1, s.2)

/-- An old word as a word of the extended inputs. -/
def passiveLiftWord (n q k : ℕ) (w : List (ComplexDerivativeSlot (n + k))) :
    List (ComplexDerivativeSlot ((n + q) + k)) :=
  w.map (passiveLiftSlot n q k)

/-- The old words whose image lies in a finite set of new words. -/
def passivePushWords (S : Finset (List (ComplexDerivativeSlot ((n + q) + k)))) :
    Finset (List (ComplexDerivativeSlot (n + k))) :=
  (wordsUpTo (n := n) (k := k) (maxLength (n := n + q) (k := k) S)).filter
    fun v => passiveLiftWord n q k v ∈ S

/-- The image of a finite set of old words. -/
def passivePullWords (S : Finset (List (ComplexDerivativeSlot (n + k)))) :
    Finset (List (ComplexDerivativeSlot ((n + q) + k))) :=
  S.image (passiveLiftWord n q k)

/-- Membership and subword closure of pushed and pulled words. -/
def PassiveWordFacts (n q k : ℕ) : Prop :=
  Function.Injective (passiveLiftSlot n q k) ∧
  (∀ (S : Finset (List (ComplexDerivativeSlot ((n + q) + k))))
      (v : List (ComplexDerivativeSlot (n + k))),
    v ∈ passivePushWords S ↔ passiveLiftWord n q k v ∈ S) ∧
  (∀ (S : Finset (List (ComplexDerivativeSlot (n + k))))
      (w : List (ComplexDerivativeSlot ((n + q) + k))),
    w ∈ passivePullWords S ↔ ∃ v ∈ S, passiveLiftWord n q k v = w) ∧
  (∀ S : Finset (List (ComplexDerivativeSlot ((n + q) + k))),
    SublistClosed S → SublistClosed (passivePushWords S)) ∧
  (∀ S : Finset (List (ComplexDerivativeSlot (n + k))),
    SublistClosed S → SublistClosed (passivePullWords (q := q) S)) ∧
  (∀ S : Finset (List (ComplexDerivativeSlot (n + k))),
    passivePushWords (passivePullWords (q := q) S) = S) ∧
  (∀ S : Finset (List (ComplexDerivativeSlot ((n + q) + k))),
    passivePullWords (passivePushWords S) ⊆ S) ∧
  (∀ (S S' : Finset (List (ComplexDerivativeSlot ((n + q) + k)))), S ⊆ S' →
    passivePushWords S ⊆ passivePushWords S') ∧
  (∀ (S S' : Finset (List (ComplexDerivativeSlot (n + k)))), S ⊆ S' →
    passivePullWords (q := q) S ⊆ passivePullWords S') ∧
  (∀ (S S' : Finset (List (ComplexDerivativeSlot (n + k)))),
    SublistClosed S → SublistClosed S' → SublistClosed (S ∪ S')) ∧
  (∀ (S S' : Finset (List (ComplexDerivativeSlot ((n + q) + k)))),
    SublistClosed S → SublistClosed S' → SublistClosed (S ∪ S'))

/-- The old index of an extended input index, if it is not passive. -/
def passiveUnliftIndex (n q k : ℕ) : Fin ((n + q) + k) → Option (Fin (n + k)) :=
  Fin.addCases (fun j => Fin.addCases (fun i => some (Fin.castAdd k i)) (fun _ => none) j)
    (fun j => some (Fin.natAdd n j))

/-- The old word of an extended word without passive slots. -/
def passiveUnliftWord (n q k : ℕ) (w : List (ComplexDerivativeSlot ((n + q) + k))) :
    Option (List (ComplexDerivativeSlot (n + k))) :=
  w.mapM fun s => (passiveUnliftIndex n q k s.1).map fun i => (i, s.2)

/-- Jets of a function of the old inputs, pulled back along the projection that
forgets the passive inputs: along the image of an old word they are the old
jets at the projected point; along a word with a passive slot they vanish.
Unlifting inverts lifting. -/
def PassiveJetFacts (n q k : ℕ) : Prop :=
  (∀ v, passiveUnliftWord n q k (passiveLiftWord n q k v) = some v) ∧
  (∀ w v, passiveUnliftWord n q k w = some v → passiveLiftWord n q k v = w) ∧
  ∀ (g : ComplexSpace (n + k) → ℂ) (U : Set (ComplexSpace (n + k))), IsOpen U →
    ContDiffOn ℝ (⊤ : ℕ∞) g U → ∀ x : ComplexSpace ((n + q) + k),
      passiveInputProjection (𝕜 := ℂ) n q k x ∈ U →
      (∀ v, complexIndependentJet (passiveLiftWord n q k v)
          (g ∘ passiveInputProjection (𝕜 := ℂ) n q k) x =
        complexIndependentJet v g (passiveInputProjection (𝕜 := ℂ) n q k x)) ∧
      ∀ w, passiveUnliftWord n q k w = none →
        complexIndependentJet w (g ∘ passiveInputProjection (𝕜 := ℂ) n q k) x = 0

end Hilbert16.OrdinaryPacketPackages
