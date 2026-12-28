import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.GuardedCore
import Hilbert16.FramePolynomial.ItemGuardCopy
import Hilbert16.FramePolynomial.ItemGuardCore
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Pending.PayloadPlannedEstimates.Atoms
/-! # Payload formula evaluations and source decompositions

Source: 03-separation.tex:91–112,174–205;
04-calculus.tex:46–77,95–127,245–313,407–452.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial.PayloadPlannedEstimates
open Hilbert16.Blueprint Hilbert16.PacketCalculus
open scoped BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

theorem payloadFormula_regular {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (v0 : PacketAtom (framePolyCore A p) → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula (framePolyCore A p)) (x : ComplexSpace (n + k)) :
    (payloadFormula A p Z f).RegularAt
        (fun a => v0 (originalAtomIndex A p Z a)) x ↔
      f.RegularAt v0 x :=
  (ItemGuard.formula_regular (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (fun a => v0 (ItemGuard.originalAtomIndex (framePolyCore A p) (framePolyInitialSourceDomains A p) a))
    (ItemGuard.formula (framePolyCore A p) (framePolyInitialSourceDomains A p) f) x).trans (ItemGuard.formula_regular (framePolyCore A p) (framePolyInitialSourceDomains A p) v0 f x)

theorem atom_representatives {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (framePolyCore A p) T)
    (a : PacketAtom (framePolyPayloadCore A p Z))
    (v : PacketAtom (framePolyCore A p) → ComplexSpace (n + k) → ℂ)
    (W : Set (ComplexSpace (n + k)))
    (h : ∃ r : (originalAtomIndex A p Z a).function.Representative,
      (originalAtomIndex A p Z a).function.tag r = ((originalAtomIndex A p Z a).evaluation E).lift ∧
      W ⊆ (originalAtomIndex A p Z a).function.domain r ∧
      Set.EqOn (v (originalAtomIndex A p Z a)) ((originalAtomIndex A p Z a).function.value r) W) :
    ∃ r : a.function.Representative,
      a.function.tag r = (a.evaluation (payloadEvaluation A p Z E)).lift ∧
      W ⊆ a.function.domain r ∧
      Set.EqOn (v (originalAtomIndex A p Z a)) (a.function.value r) W :=
  ItemGuard.atom_representatives (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (framePolyGuardedEvaluation A p E) a
    (fun a' => v (ItemGuard.originalAtomIndex (framePolyCore A p) (framePolyInitialSourceDomains A p) a')) W
    (ItemGuard.atom_representatives (framePolyCore A p) (framePolyInitialSourceDomains A p) E (ItemGuard.originalAtomIndex (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) a) v W h)

theorem payloadFormula_local {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (framePolyCore A p) T) (f : PacketFormula (framePolyCore A p)) {D : Set ℂ}
    (V : FormulaEvaluation E f D) :
    ∀ z ∈ D,
      ∃ (W : Set (ComplexSpace (n + k)))
        (v : PacketAtom (framePolyPayloadCore A p Z) → ComplexSpace (n + k) → ℂ),
        IsOpen W ∧ T.input z ∈ W ∧
        (∀ a ∈ (payloadFormula A p Z f).atoms,
          ∃ r : a.function.Representative,
            a.function.tag r = (a.evaluation (payloadEvaluation A p Z E)).lift ∧
              W ⊆ a.function.domain r ∧ Set.EqOn (v a) (a.function.value r) W) ∧
        (∀ x ∈ W, (payloadFormula A p Z f).RegularAt v x) ∧
        ∀ word, V.jet word z = complexIndependentJet word
          ((payloadFormula A p Z f).eval v) (T.input z) :=
  ItemGuard.formula_local (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (framePolyGuardedEvaluation A p E) (ItemGuard.formula (framePolyCore A p) (framePolyInitialSourceDomains A p) f)
    (ItemGuard.formulaEvaluation (framePolyCore A p) (framePolyInitialSourceDomains A p) V)

def payloadFormulaEvaluation {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation (framePolyCore A p) T} {f : PacketFormula (framePolyCore A p)} {D : Set ℂ}
    (V : FormulaEvaluation E f D) :
    FormulaEvaluation (payloadEvaluation A p Z E) (payloadFormula A p Z f) D :=
  ItemGuard.formulaEvaluation (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.formulaEvaluation (framePolyCore A p) (framePolyInitialSourceDomains A p) V)

lemma payloadFormula_sum {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (fs : List (PacketFormula (framePolyCore A p))) :
    (payloadFormula A p Z (PacketFormula.sum fs)) =
      PacketFormula.sum (fs.map fun f => payloadFormula A p Z f) :=
  (congrArg (ItemGuard.formula (framePolyGuardedCore A p) (framePolyPayloadLists A p Z))
    (ItemGuard.formula_sum (framePolyCore A p) (framePolyInitialSourceDomains A p) fs)).trans
    ((ItemGuard.formula_sum (framePolyGuardedCore A p) (framePolyPayloadLists A p Z)
      (fs.map fun f => ItemGuard.formula (framePolyCore A p) (framePolyInitialSourceDomains A p) f)).trans
      (congrArg PacketFormula.sum List.map_map))

lemma payloadFormula_sub {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (f g : PacketFormula (framePolyCore A p)) :
    (payloadFormula A p Z (f.sub g)) =
      (payloadFormula A p Z f).sub (payloadFormula A p Z g) := rfl

lemma payloadFormula_exp {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (f : PacketFormula (framePolyCore A p)) :
    (payloadFormula A p Z (PacketFormula.exp f)) =
      PacketFormula.exp (payloadFormula A p Z f) := rfl

theorem payloadFormula_named {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b) :
    (∀ sign j ν,
      (payloadFormula A p Z (PacketFormula.normalization (C := framePolyCore A p) sign j ν)) =
        PacketFormula.normalization (C := framePolyPayloadCore A p Z) sign j ν) ∧
    (∀ sign j α terms,
      (payloadFormula A p Z (PacketFormula.transition (C := framePolyCore A p) sign j α terms)) =
        PacketFormula.transition (C := framePolyPayloadCore A p Z) sign j α terms) ∧
    (∀ l sign j terms,
      (payloadFormula A p Z (PacketFormula.backgroundTransition (C := framePolyCore A p) l sign j terms)) =
        PacketFormula.backgroundTransition (C := framePolyPayloadCore A p Z) l sign j terms) ∧
    (∀ l sign j α terms,
      (payloadFormula A p Z (PacketFormula.backgroundLabelTransition (C := framePolyCore A p) l sign j α terms)) =
        PacketFormula.backgroundLabelTransition (C := framePolyPayloadCore A p Z) l sign j α terms) :=
  ⟨fun sign j ν => (congrArg (ItemGuard.formula (framePolyGuardedCore A p) (framePolyPayloadLists A p Z)) ((ItemGuard.formula_named (framePolyCore A p) (framePolyInitialSourceDomains A p)).1 sign j ν)).trans
      ((ItemGuard.formula_named (framePolyGuardedCore A p) (framePolyPayloadLists A p Z)).1 sign j ν),
    fun sign j α terms => (congrArg (ItemGuard.formula (framePolyGuardedCore A p) (framePolyPayloadLists A p Z)) ((ItemGuard.formula_named (framePolyCore A p) (framePolyInitialSourceDomains A p)).2.1 sign j α terms)).trans
      ((ItemGuard.formula_named (framePolyGuardedCore A p) (framePolyPayloadLists A p Z)).2.1 sign j α terms),
    fun l sign j terms => (congrArg (ItemGuard.formula (framePolyGuardedCore A p) (framePolyPayloadLists A p Z)) ((ItemGuard.formula_named (framePolyCore A p) (framePolyInitialSourceDomains A p)).2.2.1 l sign j terms)).trans
      ((ItemGuard.formula_named (framePolyGuardedCore A p) (framePolyPayloadLists A p Z)).2.2.1 l sign j terms),
    fun l sign j α terms => (congrArg (ItemGuard.formula (framePolyGuardedCore A p) (framePolyPayloadLists A p Z)) ((ItemGuard.formula_named (framePolyCore A p) (framePolyInitialSourceDomains A p)).2.2.2 l sign j α terms)).trans
      ((ItemGuard.formula_named (framePolyGuardedCore A p) (framePolyPayloadLists A p Z)).2.2.2 l sign j α terms)⟩

/-- The prescribed ordinary domains preserve the original transition and its error bound.
See 03-separation.tex:115–147 and 04-calculus.tex:101–109,291–313. -/
def payloadTransition {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i)}
    {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (U : UniformTransition T E t H K) :
    UniformTransition T (fun i => payloadEvaluation A p Z (E i)) t H K :=
  ItemGuard.transition (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.transition (framePolyCore A p) (framePolyInitialSourceDomains A p) U)

theorem requestedOriginal {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (R : PacketRequest m n k b) (sign : Bool) (j : Fin m)
    (a : PacketAtom (framePolyPayloadCore A p Z))
    (ha : RequestedSourceObject R sign j a) :
    RequestedSourceObject R sign j (originalAtomIndex A p Z a) :=
  ItemGuard.requestedOriginal (framePolyCore A p) (framePolyInitialSourceDomains A p) R sign j _ (ItemGuard.requestedOriginal (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) R sign j a ha)

/-- Use the same supported summands for the polynomial on the prescribed ordinary domains.
See 03-separation.tex:174–205 and 04-calculus.tex:306–313,407–429. -/
def payloadDecomposition {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation (framePolyCore A p) T} {sign : Bool} {j : Fin m}
    {a : PacketAtom (framePolyPayloadCore A p Z)}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H : RateThreshold m}
    (S : SourceDecomposition E sign j (originalAtomIndex A p Z a) word direction H) :
    SourceDecomposition (payloadEvaluation A p Z E) sign j a word direction H :=
  ItemGuard.decomposition (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.decomposition (framePolyCore A p) (framePolyInitialSourceDomains A p) S)

theorem payloadDecomposition_count {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation (framePolyCore A p) T} {sign : Bool} {j : Fin m}
    {a : PacketAtom (framePolyPayloadCore A p Z)}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H : RateThreshold m}
    (S : SourceDecomposition E sign j (originalAtomIndex A p Z a) word direction H) :
    (payloadDecomposition A p Z (a := a) S).count = S.count :=
  (ItemGuard.decomposition_count (framePolyGuardedCore A p) (framePolyPayloadLists A p Z)
    (ItemGuard.decomposition (framePolyCore A p) (framePolyInitialSourceDomains A p) S)).trans
    (ItemGuard.decomposition_count (framePolyCore A p) (framePolyInitialSourceDomains A p) S)

theorem payloadDecomposition_source {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation (framePolyCore A p) T} {sign : Bool} {j : Fin m}
    {a : PacketAtom (framePolyPayloadCore A p Z)}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H : RateThreshold m}
    (S : SourceDecomposition E sign j (originalAtomIndex A p Z a) word direction H)
    (q : Fin (payloadDecomposition A p Z (a := a) S).count) :
    (payloadDecomposition A p Z (a := a) S).source q =
      payloadSource A p Z (S.source (Fin.cast (payloadDecomposition_count A p Z (a := a) S) q)) :=
  ((ItemGuard.decomposition_source (framePolyGuardedCore A p) (framePolyPayloadLists A p Z)
    (ItemGuard.decomposition (framePolyCore A p) (framePolyInitialSourceDomains A p) S) q).trans
    (congrArg (ItemGuard.source (framePolyGuardedCore A p) (framePolyPayloadLists A p Z))
      (ItemGuard.decomposition_source (framePolyCore A p) (framePolyInitialSourceDomains A p) S
        (Fin.cast (ItemGuard.decomposition_count (framePolyGuardedCore A p) (framePolyPayloadLists A p Z)
          (ItemGuard.decomposition (framePolyCore A p) (framePolyInitialSourceDomains A p) S)) q)))).trans
    (congrArg (fun x => ItemGuard.source (framePolyGuardedCore A p) (framePolyPayloadLists A p Z)
      (ItemGuard.source (framePolyCore A p) (framePolyInitialSourceDomains A p) (S.source x)))
      (Fin.cast_cast _ _))


end Hilbert16.FramePolynomial.PayloadPlannedEstimates
