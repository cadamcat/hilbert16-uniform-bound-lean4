import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.LateralMonomial
import Hilbert16.Retest.FormalArray
/-!
# Atlas of the displayed exponential monomial

The central function is the sign-symmetric first-band monomial. Each leaf is the
ordinary coefficient of the leading monomial times the later-rate unit, and
an absent child is the zero function.
Source: 04-calculus.tex:337–354.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {m n k : ℕ} {b : Space n}

/-- Every label is a later-tail label when the tail starts at depth zero. -/
private theorem displayedLabel (α : PacketLabel m) : IsLaterTailLabel 0 α := by
  refine ⟨Nat.zero_le _, ?_⟩
  intro j hj
  exact (Nat.not_lt_zero j.val hj).elim

private theorem nonempty_same_representative {Tag : Type} {d : ℕ}
    {g c : LiftedFunction Tag d} (h : g = c) (r : g.Representative) {x : ComplexSpace d}
    (hx : x ∈ g.domain r) : Nonempty (RepresentativeAt c (g.tag r) x) := by
  subst h
  exact ⟨r, hx, rfl⟩

private theorem values_same_representative {Tag : Type} {d : ℕ}
    {g target : LiftedFunction Tag d} (h : g = target) {lift : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt g lift x) (s : RepresentativeAt target lift x) :
    r.value = s.value := by
  subst h
  exact g.overlap r.representative s.representative
    (r.same_lift.trans s.same_lift.symm) ⟨r.contains, s.contains⟩

/-- The displayed tail, together with the sign-symmetric current monomial as its
central function. -/
def displayedAtlas {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    PacketAtlas Tag F n b where
  tree := displayedPacketTree F C γ scaleCoeff
  raw := displayedRaw F C γ scaleCoeff scaleRep
  raw_independent := by
    intro sign α
    exact (displayedTail F C γ scaleCoeff scaleRep).raw_independent sign α (displayedLabel α)
  central := symmetricMonomial C γ
  central_holomorphic := symmetricMonomial_holomorphic C γ
  root_coverage := by
    intro sign r x hx
    exact nonempty_same_representative
      (displayedRaw_of_root F C γ scaleCoeff scaleRep sign (PacketLabel.root m) rfl) r hx
  root_identity := by
    intro sign lift x r s
    exact values_same_representative
      (displayedRaw_of_root F C γ scaleCoeff scaleRep sign (PacketLabel.root m) rfl) r s
  coefficient := fun sign ν => displayedCoeff F C γ scaleCoeff scaleRep sign ν
  terminal_identity := by
    intro sign ν r x hx hdom
    exact (displayedTail F C γ scaleCoeff scaleRep).terminal_identity sign ν r x
      (displayedLabel (PacketLabel.leaf m ν)) hx hdom
  absent_raw := by
    intro sign j α a ha r x hx
    exact (displayedTail F C γ scaleCoeff scaleRep).absent_raw sign j α a
      (displayedLabel (PacketLabel.child j α a)) ha r x hx

/-- The root raw function of that atlas is the sign-symmetric current monomial. -/
theorem displayedAtlas_root {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (sign : Bool) :
    (displayedAtlas F C γ scaleCoeff scaleRep).raw sign (PacketLabel.root m) =
      symmetricMonomial C γ :=
  displayedRaw_of_root F C γ scaleCoeff scaleRep sign (PacketLabel.root m) rfl

#print axioms displayedAtlas
#print axioms displayedAtlas_root

end Hilbert16.ExponentialMonomial
