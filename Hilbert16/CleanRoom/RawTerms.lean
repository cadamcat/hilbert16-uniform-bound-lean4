import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.TransferAlgebra
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.RawProductFunctions
/-! # Finite lists of inputs for transferring a raw determination -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

namespace Calculation

/-- All the factors of a raw product use the same prefix depth.
A factor reads either the scalar or one of its backgrounds.
Source: `04-calculus.tex:245–268,280–313`. -/
abbrev RawKey (j : Fin (m + 1)) := Option (Fin m) × Space j.val

def keyValue (C : PacketCore T F n b) (sign : Bool) (j : Fin (m + 1))
    (key : RawKey j) : LiftedFunction T (n + k) :=
  match key.1 with
  | none => C.raw sign ⟨j,key.2⟩
  | some i => (C.backgroundAtlas i).raw sign ⟨j,key.2⟩

/-- At nonterminal depth the current band supplies the entire
vector of backgrounds and logarithms. A terminal label needs
only its ordinary coefficient representatives.
Source: `04-calculus.tex:95–109,141–173,315–354`. -/
def BandAgreement (C : PacketCore T F n b) (sign : Bool) (j : Fin (m + 1))
    (x : ComplexSpace (n + k)) (a b : T) : Prop :=
  ∀ i : Fin m, i.castSucc = j → ∀ l,
    Transfers (C.background sign i l) x a b ∧ Transfers (C.logarithm sign i l) x a b

def HasTerms (C : PacketCore T F n b) (sign : Bool) (j : Fin (m + 1))
    (f : LiftedFunction T (n + k)) : Prop :=
  ∃ keys : List (RawKey j), ∀ x a b, BandAgreement C sign j x a b →
    (∀ key ∈ keys, Transfers (keyValue C sign j key) x a b) → Transfers f x a b

namespace HasTerms

variable {C : PacketCore T F n b} {sign : Bool} {j : Fin (m + 1)}
  {f g : LiftedFunction T (n + k)}

theorem scalar (α : Space j.val) : HasTerms C sign j (C.raw sign ⟨j,α⟩) :=
  ⟨[(none,α)], fun _ _ _ _ paid => paid (none,α) (List.mem_singleton_self _)⟩

theorem background (i : Fin m) (α : Space j.val) :
    HasTerms C sign j ((C.backgroundAtlas i).raw sign ⟨j,α⟩) :=
  ⟨[(some i,α)], fun _ _ _ _ paid => paid (some i,α) (List.mem_singleton_self _)⟩

theorem constant (z : ℂ) : HasTerms C sign j (liftedConstant T (n + k) z) :=
  ⟨[], fun _ _ _ _ _ => Transfers.constant z⟩

theorem add (hf : HasTerms C sign j f) (hg : HasTerms C sign j g) :
    HasTerms C sign j (liftedAdd f g) := by
  obtain ⟨left,hleft⟩ := hf
  obtain ⟨right,hright⟩ := hg
  refine ⟨left ++ right,fun x a b band paid => ?_⟩
  exact (hleft x a b band (fun i hi => paid i (List.mem_append_left _ hi))).add
    (hright x a b band (fun i hi => paid i (List.mem_append_right _ hi)))

theorem mul (hf : HasTerms C sign j f) (hg : HasTerms C sign j g) :
    HasTerms C sign j (liftedMul f g) := by
  obtain ⟨left,hleft⟩ := hf
  obtain ⟨right,hright⟩ := hg
  refine ⟨left ++ right,fun x a b band paid => ?_⟩
  exact (hleft x a b band (fun i hi => paid i (List.mem_append_left _ hi))).mul
    (hright x a b band (fun i hi => paid i (List.mem_append_right _ hi)))

theorem exp (hf : HasTerms C sign j f) : HasTerms C sign j (liftedExp f) := by
  obtain ⟨l,h⟩ := hf
  exact ⟨l,fun x a b band paid => (h x a b band paid).exp⟩

theorem jet (hf : HasTerms C sign j f) (w : List (ComplexDerivativeSlot (n + k))) :
    HasTerms C sign j (liftedIndependentJet f w) := by
  obtain ⟨l,h⟩ := hf
  exact ⟨l,fun x a b band paid => (h x a b band paid).jet w⟩

theorem product (U V : RawCoefficientFamily T m n k b) (ν : Space j.val)
    (hu : ∀ α, HasTerms C sign j (U.raw sign ⟨j,α⟩))
    (hv : ∀ α, HasTerms C sign j (V.raw sign ⟨j,α⟩)) :
    HasTerms C sign j (liftedRawProduct U V sign j ν) := by
  classical
  let pairs := (Finset.univ : Finset (RawProductIndex U V sign j ν)).toList
  let both := fun i : RawProductIndex U V sign j ν =>
    (hu i.val.1).choose ++ (hv i.val.2).choose
  refine ⟨pairs.flatMap both, fun x a b band paid => ?_⟩
  apply Transfers.product U V sign j ν
  · intro i
    exact (hu i.val.1).choose_spec x a b band fun key hk =>
      paid key (List.mem_flatMap.mpr ⟨i, by simp [pairs], List.mem_append_left _ hk⟩)
  · intro i
    exact (hv i.val.2).choose_spec x a b band fun key hk =>
      paid key (List.mem_flatMap.mpr ⟨i, by simp [pairs], List.mem_append_right _ hk⟩)

#print axioms product
#print axioms jet

end HasTerms
end Calculation
end Hilbert16.CleanRoom
