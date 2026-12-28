import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Atom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibrary
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.FrameMaps.Pending.KeepsJoins
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.Blueprint.RequestShape
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.CanonicalFamilyOrigin
import Hilbert16.FramePolynomial.CanonicalJoint
import Hilbert16.FramePolynomial.DataOfPath
import Hilbert16.FramePolynomial.History
import Hilbert16.FramePolynomial.HistoryNext
import Hilbert16.FramePolynomial.Pending.CanonicalProductRule
import Hilbert16.FramePolynomial.Pending.FramePolyJoint
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparationKeepsJoins
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.RequestAvailability
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.FramePolynomial.Pending.FramePolyEstimates
import Hilbert16.FramePolynomial.Pending.FramePolyRecipe
import Hilbert16.FramePolynomial.Pending.LiteralLibraryExtension
import Hilbert16.FramePolynomial.Pending.PacketLibraryOfData
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.RequestUnion
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FrameMaps.Pending.LibraryReindex
/-! # Finitely many polynomials of frame-library packets

Source: 03-separation.tex:149–204; 04-calculus.tex:245–313,407–429.
-/

noncomputable section

namespace Hilbert16.FrameMaps

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Splitting an optional part off a sum: the left summand becomes a `some`, the absent right
summand becomes `none`, the present right summands stay `some`. -/
private def optionSumEquiv (ι : Type) (r : ℕ) : ι ⊕ Option (Fin r) ≃ Option (ι ⊕ Fin r) where
  toFun
    | Sum.inl i => some (Sum.inl i)
    | Sum.inr none => none
    | Sum.inr (some j) => some (Sum.inr j)
  invFun
    | none => Sum.inr none
    | some (Sum.inl i) => Sum.inl i
    | some (Sum.inr j) => Sum.inr (some j)
  left_inv := by
    rintro (i | o)
    · rfl
    · cases o <;> rfl
  right_inv := by
    intro o
    cases o with
    | none => rfl
    | some x => cases x <;> rfl

private theorem optionSumEquiv_none {ι : Type} {r : ℕ} :
    optionSumEquiv ι r (Sum.inr none) = none := rfl

private theorem optionSumEquiv_some {ι : Type} {r : ℕ} (j : Fin r) :
    optionSumEquiv ι r (Sum.inr (some j)) = some (Sum.inr j) := rfl

/-- The index equivalence of the induction step: the last member of the extended tuple becomes
the polynomial packet added last, the earlier members keep their places, and the base packets keep
theirs. -/
private def splitLastEquiv (ι : Type) (r : ℕ) : ι ⊕ Fin (r + 1) ≃ Option (ι ⊕ Fin r) :=
  (Equiv.sumCongr (Equiv.refl ι) finSuccEquivLast).trans (optionSumEquiv ι r)

private theorem splitLastEquiv_inl {ι : Type} {r : ℕ} (i : ι) :
    splitLastEquiv ι r (Sum.inl i) = some (Sum.inl i) := rfl

private theorem splitLastEquiv_last {ι : Type} {r : ℕ} :
    splitLastEquiv ι r (Sum.inr (Fin.last r)) = none := by
  show optionSumEquiv ι r (Sum.inr (finSuccEquivLast (Fin.last r))) = none
  rw [finSuccEquivLast_last]
  exact optionSumEquiv_none

private theorem splitLastEquiv_castSucc {ι : Type} {r : ℕ} (j : Fin r) :
    splitLastEquiv ι r (Sum.inr (Fin.castSucc j)) = some (Sum.inr j) := by
  show optionSumEquiv ι r (Sum.inr (finSuccEquivLast (Fin.castSucc j))) = some (Sum.inr j)
  rw [finSuccEquivLast_castSucc]
  exact optionSumEquiv_some j

/-- The family of the induction step: the earlier members of the tuple keep their packets, the last
member gets the packet of the single polynomial. -/
private def extendTuple {s : ℕ} {C : PacketCore Tag F n b} {A : PacketTuple C s} {r : ℕ}
    {p : Fin (r + 1) → PacketPolynomial s}
    (P' : FramePolynomialPacket A (p (Fin.last r)))
    (P₁ : ∀ j : Fin r, FramePolynomialPacket A (p (Fin.castSucc j))) :
    ∀ j : Fin (r + 1), FramePolynomialPacket A (p j) :=
  Fin.lastCases P' P₁

private theorem extendTuple_last {s : ℕ} {C : PacketCore Tag F n b} {A : PacketTuple C s} {r : ℕ}
    {p : Fin (r + 1) → PacketPolynomial s}
    (P' : FramePolynomialPacket A (p (Fin.last r)))
    (P₁ : ∀ j : Fin r, FramePolynomialPacket A (p (Fin.castSucc j))) :
    extendTuple P' P₁ (Fin.last r) = P' := by
  simp only [extendTuple, Fin.lastCases_last]

private theorem extendTuple_castSucc {s : ℕ} {C : PacketCore Tag F n b} {A : PacketTuple C s}
    {r : ℕ} {p : Fin (r + 1) → PacketPolynomial s}
    (P' : FramePolynomialPacket A (p (Fin.last r)))
    (P₁ : ∀ j : Fin r, FramePolynomialPacket A (p (Fin.castSucc j))) (j : Fin r) :
    extendTuple P' P₁ (Fin.castSucc j) = P₁ j := by
  simp only [extendTuple, Fin.lastCases_castSucc]

end Hilbert16.FrameMaps
