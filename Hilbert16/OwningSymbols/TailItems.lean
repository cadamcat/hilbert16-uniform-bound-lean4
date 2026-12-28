import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.RequestUnion
import Hilbert16.OwningSymbols.Tails
/-! # Tails whose demands read only the items of their requests

The items of a request are its labels, retained joins, domain uses, transitions, normalizations, ordinary room and ordinary
domain requirements. A tail reads only items when requests with the same items have demands with the same items, and it reads
only the data fixed before the ceiling when requests which agree before the ceiling of the angles have demands which do.
Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:34–77,95–127,417–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- Two requests have the same items. Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77`. -/
structure PacketRequest.AgreeOnItems (R R' : PacketRequest m n k b) : Prop where
  labels : R'.labels = R.labels
  retainedJoins : R'.retainedJoins = R.retainedJoins
  domainUses : R'.domainUses = R.domainUses
  transitions : R'.transitions = R.transitions
  normalizations : R'.normalizations = R.normalizations
  ordinary : R'.ordinary = R.ordinary
  ordinaryDomainRequirements : R'.ordinaryDomainRequirements = R.ordinaryDomainRequirements

/-- The named ordinary domains of a request are named by another request. -/
def PacketRequest.NamedWithin (D R : PacketRequest m n k b) : Prop :=
  ∀ U ∈ D.ordinaryDomainRequirements, U ∈ R.ordinaryDomainRequirements

theorem PacketRequest.NamedWithin.refl (R : PacketRequest m n k b) : R.NamedWithin R := fun _ h => h

theorem PacketRequest.NamedWithin.trans {D R W : PacketRequest m n k b} (h : D.NamedWithin R) (h' : R.NamedWithin W) :
    D.NamedWithin W := fun U hU => h' U (h U hU)

end Hilbert16.Blueprint

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The demand of a tail reads only the items of its request.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,95–127`. -/
def PacketTailCore.ReadsItems {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
    {root : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π root) : Prop :=
  ∀ (R R' : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (hR' : PrefixTailRequest p π R'), R.AgreeOnItems R' →
    (T.demand R hR).AgreeOnItems (T.demand R' hR')

/-- The demand of a tail reads only the data of its request fixed before the ceiling of the angles.
Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:34–77,417–429`. -/
def PacketTailCore.ReadsBeforeCeiling {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
    {root : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π root) : Prop :=
  ∀ (R R' : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (hR' : PrefixTailRequest p π R'), R.SameBeforeCeiling R' →
    (T.demand R hR).SameBeforeCeiling (T.demand R' hR')

/-- The demand of a tail names only the ordinary domains named by its request.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,95–127`. -/
def PacketTailCore.KeepsNamed {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
    {root : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π root) : Prop :=
  ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R), (T.demand R hR).NamedWithin R

section Requests

variable {R R' X X' Y Y' : PacketRequest m n k b}

theorem namedWithin_unionReq (hX : X.NamedWithin R) (hY : Y.NamedWithin R) : (unionReq X Y).NamedWithin R := by
  intro U hU
  rcases List.mem_append.mp hU with h | h
  · exact hX U h
  · exact hY U h

theorem namedWithin_foldl_unionReq {ι : Type*} (l : List ι) {f : ι → PacketRequest m n k b}
    (hf : ∀ a, (f a).NamedWithin R) : ∀ {X : PacketRequest m n k b}, X.NamedWithin R →
      ((l.map f).foldl unionReq X).NamedWithin R := by
  induction l with
  | nil => exact fun hX => hX
  | cons a l ih => exact fun hX => ih (namedWithin_unionReq hX (hf a))

theorem namedWithin_foldr_unionReq {ι : Type*} (l : List ι) {f : ι → PacketRequest m n k b}
    (hf : ∀ a, (f a).NamedWithin R) (hX : X.NamedWithin R) :
    (l.foldr (fun a acc => unionReq (f a) acc) X).NamedWithin R := by
  induction l with
  | nil => exact hX
  | cons a l ih => exact namedWithin_unionReq (hf a) ih

theorem namedWithin_tailRequested (p : Fin m) (π : Space p.val) : (tailRequested p π R).NamedWithin R := fun _ h => h

open Classical in
theorem agreeOnItems_unionReq (hX : X.AgreeOnItems X') (hY : Y.AgreeOnItems Y') :
    (unionReq X Y).AgreeOnItems (unionReq X' Y') :=
  ⟨congrArg₂ (· ∪ ·) hX.labels hY.labels, congrArg₂ (· ∪ ·) hX.retainedJoins hY.retainedJoins,
    congrArg₂ (· ++ ·) hX.domainUses hY.domainUses, congrArg₂ (· ++ ·) hX.transitions hY.transitions,
    congrArg₂ (· ∪ ·) hX.normalizations hY.normalizations, congrArg₂ roomInter hX.ordinary hY.ordinary,
    congrArg₂ (· ++ ·) hX.ordinaryDomainRequirements hY.ordinaryDomainRequirements⟩

open Classical in
theorem sameBeforeCeiling_unionReq (hX : X.SameBeforeCeiling X') (hY : Y.SameBeforeCeiling Y') :
    (unionReq X Y).SameBeforeCeiling (unionReq X' Y') :=
  ⟨congrArg₂ (· ∪ ·) hX.labels hY.labels, congrArg₂ (· ∪ ·) hX.retainedJoins hY.retainedJoins,
    congrArg₂ (· ++ ·) hX.domainUses hY.domainUses, congrArg₂ (· ∪ ·) hX.derivatives hY.derivatives,
    congrArg₂ (· ++ ·) hX.transitions hY.transitions, congrArg₂ (· ∪ ·) hX.normalizations hY.normalizations,
    congrArg₂ max hX.jetOrder hY.jetOrder, congrArg₂ max hX.taylorOrder hY.taylorOrder, hX.angularBufferPowers,
    congrArg₂ min hX.safeIntervalLength hY.safeIntervalLength, congrArg₂ max hX.collarWindowConstant hY.collarWindowConstant,
    congrArg₂ roomInter hX.ordinary hY.ordinary, congrArg₂ (· ++ ·) hX.ordinaryDomainRequirements hY.ordinaryDomainRequirements⟩

theorem agreeOnItems_foldl_unionReq {ι : Type*} (l : List ι) {f f' : ι → PacketRequest m n k b}
    (hf : ∀ a, (f a).AgreeOnItems (f' a)) : ∀ {X X' : PacketRequest m n k b}, X.AgreeOnItems X' →
      ((l.map f).foldl unionReq X).AgreeOnItems ((l.map f').foldl unionReq X') := by
  induction l with
  | nil => exact fun hX => hX
  | cons a l ih => exact fun hX => ih (agreeOnItems_unionReq hX (hf a))

theorem sameBeforeCeiling_foldl_unionReq {ι : Type*} (l : List ι) {f f' : ι → PacketRequest m n k b}
    (hf : ∀ a, (f a).SameBeforeCeiling (f' a)) : ∀ {X X' : PacketRequest m n k b}, X.SameBeforeCeiling X' →
      ((l.map f).foldl unionReq X).SameBeforeCeiling ((l.map f').foldl unionReq X') := by
  induction l with
  | nil => exact fun hX => hX
  | cons a l ih => exact fun hX => ih (sameBeforeCeiling_unionReq hX (hf a))

theorem agreeOnItems_tailRequested (p : Fin m) (π : Space p.val) (h : R.AgreeOnItems R') :
    (tailRequested p π R).AgreeOnItems (tailRequested p π R') :=
  ⟨by show R'.labels ∪ _ = R.labels ∪ _; rw [h.labels], h.retainedJoins, h.domainUses, h.transitions, h.normalizations,
    h.ordinary, h.ordinaryDomainRequirements⟩

theorem sameBeforeCeiling_tailRequested (p : Fin m) (π : Space p.val) (h : R.SameBeforeCeiling R') :
    (tailRequested p π R).SameBeforeCeiling (tailRequested p π R') :=
  ⟨by show R'.labels ∪ _ = R.labels ∪ _; rw [h.labels], h.retainedJoins, h.domainUses, h.derivatives, h.transitions,
    h.normalizations, h.jetOrder, h.taylorOrder, h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant, h.ordinary,
    h.ordinaryDomainRequirements⟩

end Requests

end Hilbert16.OwningSymbols
