import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.GuardedCore
import Hilbert16.FramePolynomial.ItemGuardCopy
import Hilbert16.FramePolynomial.ItemGuardCore
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Pending.FramePolyPlanned
/-! # Payload flags, source mechanisms and formula atoms

Source: 03-separation.tex:91–112,174–205;
04-calculus.tex:46–77,95–127,245–313,407–452.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial.PayloadPlannedEstimates
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

def payloadEvaluation {C : PacketCore Tag F n b} (A : PacketTuple C s)
    (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (framePolyCore A p) T) :
    PacketEvaluation (framePolyPayloadCore A p Z) T :=
  framePolyPayloadEvaluation A p Z (framePolyGuardedEvaluation A p E)

/-- The copied evaluation has the lifts of the original one. -/
theorem payloadEvaluation_lift {C : PacketCore Tag F n b} (A : PacketTuple C s)
    (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketEvaluation (framePolyCore A p) T) :
    (payloadEvaluation A p Z E).lift = E.lift :=
  (funext fun sign => funext fun j =>
    itemGuardEvaluation_lift (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) _ sign j).trans
    (funext fun sign => funext fun j =>
      itemGuardEvaluation_lift (framePolyCore A p) (framePolyInitialSourceDomains A p) E sign j)

def originalFlag {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketFlagEvaluation (framePolyPayloadCore A p Z) T) :
    PacketFlagEvaluation (framePolyCore A p) T :=
  ItemGuard.originalFlag (framePolyCore A p) (framePolyInitialSourceDomains A p) (ItemGuard.originalFlag (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) E)

/-- The flags read on the original core have the same lifts. -/
theorem originalFlag_lift {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s)
    (Z : ItemDomainLists m n b) {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketFlagEvaluation (framePolyPayloadCore A p Z) T) : (originalFlag A p Z E).lift = E.lift :=
  (ItemGuard.originalFlag_lift (framePolyCore A p) (framePolyInitialSourceDomains A p) _).trans
    (ItemGuard.originalFlag_lift (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) E)

theorem payloadGrowthAt {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R L : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i)}
    {H : RateThreshold m} {K : ℝ} (P : PacketLabelGrowthAt T E L H K) :
    PacketLabelGrowthAt T (fun i => payloadEvaluation A p Z (E i)) L H K :=
  ItemGuard.growthAt (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.growthAt (framePolyCore A p) (framePolyInitialSourceDomains A p) P)

theorem payloadGrowth {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R L : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i)}
    {K : ℝ} (P : PacketLabelGrowth T E L K) :
    PacketLabelGrowth T (fun i => payloadEvaluation A p Z (E i)) L K :=
  ItemGuard.growth (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.growth (framePolyCore A p) (framePolyInitialSourceDomains A p) P)

theorem payloadSafeColumn {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation (framePolyCore A p) T} {H : RateThreshold m} {K u : ℝ}
    (P : SafeColumn E H K u) : SafeColumn (payloadEvaluation A p Z E) H K u :=
  ItemGuard.safeColumn (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.safeColumn (framePolyCore A p) (framePolyInitialSourceDomains A p) P)

def payloadMechanism {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b) {j : Fin m} :
    SourceMechanism (framePolyCore A p) j → SourceMechanism (framePolyPayloadCore A p Z) j :=
  fun M => ItemGuard.mechanism (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.mechanism (framePolyCore A p) (framePolyInitialSourceDomains A p) M)

theorem mechanism_baseline {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (sign : Bool) {j : Fin m}
    (M : SourceMechanism (framePolyCore A p) j) :
    (payloadMechanism A p Z M).baseline sign T = M.baseline sign T :=
  (ItemGuard.mechanism_baseline (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) T sign (ItemGuard.mechanism (framePolyCore A p) (framePolyInitialSourceDomains A p) M)).trans
    (ItemGuard.mechanism_baseline (framePolyCore A p) (framePolyInitialSourceDomains A p) T sign M)

theorem mechanism_region {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (framePolyCore A p) T) (sign : Bool) {j : Fin m}
    (M : SourceMechanism (framePolyCore A p) j) :
    (payloadMechanism A p Z M).region (payloadEvaluation A p Z E) sign =
      M.region E sign :=
  (ItemGuard.mechanism_region (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (framePolyGuardedEvaluation A p E) sign (ItemGuard.mechanism (framePolyCore A p) (framePolyInitialSourceDomains A p) M)).trans
    (ItemGuard.mechanism_region (framePolyCore A p) (framePolyInitialSourceDomains A p) E sign M)

def payloadSource {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation (framePolyCore A p) T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (S : PacketSource E sign j H) : PacketSource (payloadEvaluation A p Z E) sign j H :=
  ItemGuard.source (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.source (framePolyCore A p) (framePolyInitialSourceDomains A p) S)

def payloadAtomIndex {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b) :
    PacketAtom (framePolyCore A p) → PacketAtom (framePolyPayloadCore A p Z) :=
  fun a => ItemGuard.atomIndex (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.atomIndex (framePolyCore A p) (framePolyInitialSourceDomains A p) a)

def originalAtomIndex {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b) :
    PacketAtom (framePolyPayloadCore A p Z) → PacketAtom (framePolyCore A p) :=
  fun a => ItemGuard.originalAtomIndex (framePolyCore A p) (framePolyInitialSourceDomains A p) (ItemGuard.originalAtomIndex (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) a)

def payloadFormula {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b) :
    PacketFormula (framePolyCore A p) → PacketFormula (framePolyPayloadCore A p Z) :=
  fun f => ItemGuard.formula (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.formula (framePolyCore A p) (framePolyInitialSourceDomains A p) f)

theorem payloadFormula_atoms {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (f : PacketFormula (framePolyCore A p)) :
    (payloadFormula A p Z f).atoms =
      f.atoms.map (payloadAtomIndex A p Z) :=
  (ItemGuard.formula_atoms (framePolyGuardedCore A p) (framePolyPayloadLists A p Z)
    (ItemGuard.formula (framePolyCore A p) (framePolyInitialSourceDomains A p) f)).trans
    ((congrArg (List.map (ItemGuard.atomIndex (framePolyGuardedCore A p) (framePolyPayloadLists A p Z)))
      (ItemGuard.formula_atoms (framePolyCore A p) (framePolyInitialSourceDomains A p) f)).trans List.map_map)

theorem payloadAtom_domain {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (framePolyCore A p) T) (a : PacketAtom (framePolyCore A p)) :
    (payloadAtomIndex A p Z a).domain (payloadEvaluation A p Z E) =
      a.domain E :=
  (ItemGuard.atom_domain (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (framePolyGuardedEvaluation A p E) (ItemGuard.atomIndex (framePolyCore A p) (framePolyInitialSourceDomains A p) a)).trans
    (ItemGuard.atom_domain (framePolyCore A p) (framePolyInitialSourceDomains A p) E a)

theorem payloadFormula_domains {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (framePolyCore A p) T) (f : PacketFormula (framePolyCore A p)) {D : Set ℂ}
    (V : FormulaEvaluation E f D) :
    ∀ a ∈ (payloadFormula A p Z f).atoms,
      D ⊆ a.domain (payloadEvaluation A p Z E) :=
  ItemGuard.formula_domains (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (framePolyGuardedEvaluation A p E) (ItemGuard.formula (framePolyCore A p) (framePolyInitialSourceDomains A p) f)
    (ItemGuard.formulaEvaluation (framePolyCore A p) (framePolyInitialSourceDomains A p) V)

theorem atom_roundtrip {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b) (a : PacketAtom (framePolyCore A p)) :
    originalAtomIndex A p Z (payloadAtomIndex A p Z a) = a :=
  (congrArg (ItemGuard.originalAtomIndex (framePolyCore A p) (framePolyInitialSourceDomains A p)) (ItemGuard.atom_roundtrip (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.atomIndex (framePolyCore A p) (framePolyInitialSourceDomains A p) a))).trans
    (ItemGuard.atom_roundtrip (framePolyCore A p) (framePolyInitialSourceDomains A p) a)

theorem payloadFormula_mem_atoms {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (a : PacketAtom (framePolyPayloadCore A p Z)) (f : PacketFormula (framePolyCore A p))
    (ha : a ∈ (payloadFormula A p Z f).atoms) :
    originalAtomIndex A p Z a ∈ f.atoms :=
  ItemGuard.formula_mem_atoms (framePolyCore A p) (framePolyInitialSourceDomains A p) _ f (ItemGuard.formula_mem_atoms (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) a _ ha)

theorem payloadFormula_eval {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (v0 : PacketAtom (framePolyCore A p) → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula (framePolyCore A p)) (x : ComplexSpace (n + k)) :
    (payloadFormula A p Z f).eval
        (fun a => v0 (originalAtomIndex A p Z a)) x =
      f.eval v0 x :=
  (ItemGuard.formula_eval (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (fun a => v0 (ItemGuard.originalAtomIndex (framePolyCore A p) (framePolyInitialSourceDomains A p) a))
    (ItemGuard.formula (framePolyCore A p) (framePolyInitialSourceDomains A p) f) x).trans (ItemGuard.formula_eval (framePolyCore A p) (framePolyInitialSourceDomains A p) v0 f x)

end Hilbert16.FramePolynomial.PayloadPlannedEstimates
