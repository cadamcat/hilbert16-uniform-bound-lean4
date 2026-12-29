import Hilbert16.CleanRoom.Calculus.CanonicalLeaves
/-! # The canonical list of a presentation

A presentation of a scalar (`RootExpression`) is formed member by member on one frame by the rules of the law of a list
(`04-calculus.tex:185–241,245–354`; `11-counting.tex:838–894`). A list with the law of a list over the frame of a field
extends to a list with the law of a list which keeps the old members and has a member realizing a given expression
(`CanonicalList.extend`): an ordinary coordinate by the coordinate rule, a monomial by the monomial rule on the frame, a
polynomial by the polynomial rule on the members realizing its operands, formed one after the other
(`CanonicalList.extend_family`). The primitive packets and the analytic functions of the ordinary coordinates are
appended by two named rules (`CanonicalList.PrimitiveLeaf`, `CanonicalList.AnalyticLeaf`), and the polynomial rule reads
the joint law of the list (`CanonicalList.JointOfListed`).

The new member realizes the expression on the very cores of the list (`Joint.RealizesAt`), its real function is the
value of the expression on its real room, and its real room holds the real room of the frame
(`CanonicalList.Canonical`). The value of a polynomial is read from a given realization whose real room holds the room
of the frame (`CanonicalList.Certified`): there the value of the polynomial of the operands is the value of the
expression.
Source: `04-calculus.tex:95–109,185–241,245–354,1107–1144`; `11-counting.tex:838–894`. -/

noncomputable section

namespace Hilbert16.CleanRoom.CanonicalList

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.PacketCalculus Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.Joint Hilbert16.CleanRoom.JointGrowth
open Filter
open scoped Topology

variable {Tag Tag₀ : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

variable (Tag₀) (K : PacketCore Tag F n b)

/-- An expression has a realization whose real room holds the real room of the frame, with the value of the expression
as real function. -/
def Certified (f : RootExpression C) : Prop :=
  ∃ (w : Occurrences Tag₀ f) (Q : PacketCore Tag₀ F n b), RealizesAt f w Q ∧ K.realDomain ⊆ Q.realDomain ∧
    ∀ x ∈ Q.realDomain, Q.realFunction x = (f.eval x : ℂ)

/-- The polynomial rule reads the joint law of a list with the law of a list over the frame. -/
def JointOfListed : Prop :=
  ∀ {t : ℕ} (Y : Fin t → FrameAtom K), ListedLaw K Y → JointLaw K Y

variable {K} in
/-- The extended list keeps the old members. -/
def Extends {t t' : ℕ} (Y : Fin t → FrameAtom K) (Y' : Fin t' → FrameAtom K) : Prop :=
  ∃ keep : Fin t → Fin t', ∀ e, Y' (keep e) = Y e

variable (P : RealPacketField Tag F n b)

variable {Tag₀ K P}

theorem Extends.refl {t : ℕ} (Y : Fin t → FrameAtom K) : Extends Y Y :=
  ⟨id, fun _ => rfl⟩

theorem Extends.trans {t t' t'' : ℕ} {Y : Fin t → FrameAtom K} {Y' : Fin t' → FrameAtom K}
    {Y'' : Fin t'' → FrameAtom K} (h : Extends Y Y') (h' : Extends Y' Y'') : Extends Y Y'' := by
  obtain ⟨keep, same⟩ := h
  obtain ⟨keep', same'⟩ := h'
  exact ⟨keep' ∘ keep, fun e => (same' (keep e)).trans (same e)⟩

theorem Extends.snoc {t : ℕ} (Y : Fin t → FrameAtom K) (Z : FrameAtom K) :
    Extends Y (Fin.snoc (α := fun _ => FrameAtom K) Y Z) :=
  ⟨Fin.castSucc, fun e => Fin.snoc_castSucc (α := fun _ => FrameAtom K) Z Y e⟩

/-- The members of a list with a joint law, as a tuple of packets over the frame. -/
def jointOperands {t s : ℕ} {K : PacketCore Tag F n b} {Y : Fin t → FrameAtom K} (J : JointLaw K Y)
    (input : Fin s → Fin t) : PacketTuple K s where
  core i := (Y (input i)).core
  data i := J.choose (input i)
  path_supply i := (J.choose (input i)).pathSupply
  backgroundAtlas i := (Y (input i)).backgroundAtlas_frame
  background i := (Y (input i)).background_frame
  logarithm i := (Y (input i)).logarithm_frame
  lift i := (Y (input i)).realLift_frame
  free_domain i := (Y (input i)).freeDomain_frame

end Hilbert16.CleanRoom.CanonicalList
