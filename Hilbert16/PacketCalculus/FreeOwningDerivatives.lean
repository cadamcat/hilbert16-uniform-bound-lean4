import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-!
# Exact symbols of free scales

The independent current free scale is its literal coordinate projection.
Its owning logarithmic derivative is therefore a constant or zero on every
original representative, including the imaginary derivative directions.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {d m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {sign : Bool}

theorem independentJet_coordinate (slot : ComplexDerivativeSlot d) (j : Fin d)
    (x : ComplexSpace d) :
    complexIndependentJet [slot] (fun y => y j) x =
      (Pi.single slot.1 (if slot.2 then Complex.I else 1) : ComplexSpace d) j := by
  change fderiv ℝ (ContinuousLinearMap.proj j : ComplexSpace d →L[ℝ] ℂ) x _ = _
  rw [ContinuousLinearMap.fderiv]
  rfl

/-- The exact free-node symbol is obtained from the actual coordinate
identity on an open room. Source: 04-calculus.tex:356–367. -/
theorem free_owningDerivativeValue (l : Fin k)
    (room : CurrentRoom C sign (F.freeNode l)) (slot : ComplexDerivativeSlot (n + k))
    (x : ComplexSpace (n + k)) (hx : x ∈ room.domain) :
    owningDerivativeValue room slot x =
      -((Pi.single slot.1 (if slot.2 then Complex.I else 1) :
        ComplexSpace (n + k)) (Fin.natAdd n l)) := by
  have h := (complexIndependentJet_eventuallyEq (room.free_scale_germ l x hx) [slot]).self_of_nhds
  exact (congrArg Neg.neg h).trans
    (congrArg Neg.neg (independentJet_coordinate slot (Fin.natAdd n l) x))

theorem free_ordinary_symbol (l : Fin k)
    (room : CurrentRoom C sign (F.freeNode l)) (j : Fin n) (imaginary : Bool)
    (x : ComplexSpace (n + k)) (hx : x ∈ room.domain) :
    owningDerivativeValue room (Fin.castAdd k j, imaginary) x = 0 := by
  rw [free_owningDerivativeValue l room _ x hx]
  have hne : Fin.natAdd n l ≠ Fin.castAdd k j := by
    intro h
    have := congrArg Fin.val h
    have := j.isLt
    simp only [Fin.val_natAdd, Fin.val_castAdd] at *
    omega
  simp [hne]

theorem free_same_symbol (l : Fin k)
    (room : CurrentRoom C sign (F.freeNode l)) (imaginary : Bool)
    (x : ComplexSpace (n + k)) (hx : x ∈ room.domain) :
    owningDerivativeValue room (Fin.natAdd n l, imaginary) x =
      -(if imaginary then Complex.I else 1) := by
  rw [free_owningDerivativeValue l room _ x hx]
  simp

theorem free_other_symbol (l j : Fin k) (hne : j ≠ l)
    (room : CurrentRoom C sign (F.freeNode l)) (imaginary : Bool)
    (x : ComplexSpace (n + k)) (hx : x ∈ room.domain) :
    owningDerivativeValue room (Fin.natAdd n j, imaginary) x = 0 := by
  rw [free_owningDerivativeValue l room _ x hx]
  simp [Ne.symm hne]

/-- A free symbol is locally the same constant for every retained room. -/
theorem free_owningDerivative_germ (l : Fin k)
    (room : CurrentRoom C sign (F.freeNode l)) (slot : ComplexDerivativeSlot (n + k))
    (x : ComplexSpace (n + k)) (hx : x ∈ room.domain) :
    owningDerivativeValue room slot =ᶠ[𝓝 x]
      (fun _ => -((Pi.single slot.1 (if slot.2 then Complex.I else 1) :
        ComplexSpace (n + k)) (Fin.natAdd n l))) := by
  filter_upwards [room.domain_open.mem_nhds hx] with y hy
  exact free_owningDerivativeValue l room slot y hy

/-- Higher independent derivatives of a free symbol vanish on its actual
room, for every nonempty derivative word. -/
theorem independentJet_const_nonempty (c : ℂ) (word : List (ComplexDerivativeSlot d))
    (hne : word ≠ []) : complexIndependentJet word (fun _ => c) = 0 := by
  induction word with
  | nil => exact (hne rfl).elim
  | cons slot word ih =>
      cases word with
      | nil =>
          funext x
          simp [complexIndependentJet]
      | cons next rest =>
          have hz := ih (by simp)
          funext x
          change fderiv ℝ (complexIndependentJet (next :: rest) (fun _ => c)) x _ = 0
          rw [hz]
          simp

theorem free_symbol_higher_jet (l : Fin k)
    (room : CurrentRoom C sign (F.freeNode l)) (slot : ComplexDerivativeSlot (n + k))
    (word : List (ComplexDerivativeSlot (n + k))) (hne : word ≠ [])
    (x : ComplexSpace (n + k)) (hx : x ∈ room.domain) :
    complexIndependentJet word (owningDerivativeValue room slot) x = 0 := by
  have h := (complexIndependentJet_eventuallyEq
    (free_owningDerivative_germ l room slot x hx) word).self_of_nhds
  rw [independentJet_const_nonempty _ word hne] at h
  exact h

end Hilbert16.PacketCalculus

#print axioms Hilbert16.PacketCalculus.independentJet_coordinate
#print axioms Hilbert16.PacketCalculus.free_owningDerivativeValue
#print axioms Hilbert16.PacketCalculus.free_ordinary_symbol
#print axioms Hilbert16.PacketCalculus.free_same_symbol
#print axioms Hilbert16.PacketCalculus.free_other_symbol
#print axioms Hilbert16.PacketCalculus.free_owningDerivative_germ
#print axioms Hilbert16.PacketCalculus.independentJet_const_nonempty
#print axioms Hilbert16.PacketCalculus.free_symbol_higher_jet
