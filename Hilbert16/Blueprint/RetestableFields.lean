import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.RetestCoordinates
/-! # Actual field retests and recoverable free variations -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology
open Elimination

/-- An actual field uses the given independent real flag chart, including
its selected backgrounds and original real anchors.
Source: 05-elimination.tex:43–67; 11-counting.tex:838–871. -/
structure FieldFlagIdentity {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b) (C : RealFlagCoordinates F n b) where
  domain : P.core.realDomain ⊆ C.domain
  scales : ∀ x ∈ P.core.realDomain, P.scale x = C.scale x
  backgrounds : ∀ x hx i,
    (P.core.realBackground x hx i).value =
      (C.background (fun j => x (Fin.castAdd k j)) i : ℂ)
  covered : ∀ᶠ q in atTop, C.reference q ∈ P.core.realDomain

/-- A chosen original free input can vary inside every open neighborhood of
one actual zero anchor, while all ordinary equations still vanish. The index
of that anchor may depend on the retained free input.
Source: 05-elimination.tex:1106–1135; 11-counting.tex:911–930. -/
def PacketFreeVariation {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (A : PacketRegimeWitness P.core) : Prop :=
  ∀ j : Fin k, ∃ q : ℕ, ∀ U : Set (Space (n + k)),
    IsOpen U → A.point q ∈ U → ∃ x ∈ U, x ∈ P.core.realDomain ∧ P.value x = 0 ∧
      x (Fin.natAdd n j) ≠ A.point q (Fin.natAdd n j)

end Hilbert16.Blueprint
