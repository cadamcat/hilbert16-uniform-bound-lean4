import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # The data of a request fixed before the ceiling of its angles

A finite request fixes its labels, uses, transitions and budgets, then its ordinary room, then its derivative words and
orders; only then is the ceiling of its angles chosen, and after it the angles, the side weight and the backstep. Two
requests agree before the ceiling when they differ at most in these last three.
Source: `03-separation.tex:91–112,132–147,191–204`; `04-calculus.tex:34–77,103–109,417–429,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint


variable {m n k : ℕ} {b : Space n}

/-- Two requests agree before the ceiling of the angles: they differ at most in the angles, the side weight and the
backstep. Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:34–77,103–109,417–429,505–534`. -/
structure PacketRequest.SameBeforeCeiling (R R' : PacketRequest m n k b) : Prop where
  labels : R'.labels = R.labels
  retainedJoins : R'.retainedJoins = R.retainedJoins
  domainUses : R'.domainUses = R.domainUses
  derivatives : R'.derivatives = R.derivatives
  transitions : R'.transitions = R.transitions
  normalizations : R'.normalizations = R.normalizations
  jetOrder : R'.jetOrder = R.jetOrder
  taylorOrder : R'.taylorOrder = R.taylorOrder
  angularBufferPowers : R'.angularBufferPowers = R.angularBufferPowers
  safeIntervalLength : R'.safeIntervalLength = R.safeIntervalLength
  collarWindowConstant : R'.collarWindowConstant = R.collarWindowConstant
  ordinary : R'.ordinary = R.ordinary
  ordinaryDomainRequirements : R'.ordinaryDomainRequirements = R.ordinaryDomainRequirements

theorem PacketRequest.SameBeforeCeiling.refl (R : PacketRequest m n k b) : R.SameBeforeCeiling R :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem PacketRequest.SameBeforeCeiling.trans {R R' R'' : PacketRequest m n k b} (h : R.SameBeforeCeiling R')
    (h' : R'.SameBeforeCeiling R'') : R.SameBeforeCeiling R'' :=
  ⟨h'.labels.trans h.labels, h'.retainedJoins.trans h.retainedJoins, h'.domainUses.trans h.domainUses,
    h'.derivatives.trans h.derivatives, h'.transitions.trans h.transitions, h'.normalizations.trans h.normalizations,
    h'.jetOrder.trans h.jetOrder, h'.taylorOrder.trans h.taylorOrder, h'.angularBufferPowers.trans h.angularBufferPowers,
    h'.safeIntervalLength.trans h.safeIntervalLength, h'.collarWindowConstant.trans h.collarWindowConstant,
    h'.ordinary.trans h.ordinary, h'.ordinaryDomainRequirements.trans h.ordinaryDomainRequirements⟩

theorem PacketRequest.SameBeforeCeiling.symm {R R' : PacketRequest m n k b} (h : R.SameBeforeCeiling R') :
    R'.SameBeforeCeiling R :=
  ⟨h.labels.symm, h.retainedJoins.symm, h.domainUses.symm, h.derivatives.symm, h.transitions.symm,
    h.normalizations.symm, h.jetOrder.symm, h.taylorOrder.symm, h.angularBufferPowers.symm, h.safeIntervalLength.symm,
    h.collarWindowConstant.symm, h.ordinary.symm, h.ordinaryDomainRequirements.symm⟩

theorem PacketRequest.SameBeforeCeiling.withRoom {R R' : PacketRequest m n k b} (h : R.SameBeforeCeiling R')
    (room : OrdinaryRoom n b) : (R.withRoom room).SameBeforeCeiling (R'.withRoom room) :=
  ⟨h.labels, h.retainedJoins, h.domainUses, h.derivatives, h.transitions, h.normalizations, h.jetOrder, h.taylorOrder,
    h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant, rfl, h.ordinaryDomainRequirements⟩

/-- The tree of a core has the child `0` at the zero prefix of every band and side: the zero coefficients of the prefix
expand to a branch at the zero exponent. Source: `04-calculus.tex:497–499`. -/
def ZeroPrefixBranches {Tag : Type} {F : FlagSignature m k} (K : PacketCore Tag F n b) : Prop :=
  ∀ (sign : Bool) (j : Fin m), (0 : ℝ) ∈ K.tree.children sign j 0

#print axioms PacketRequest.SameBeforeCeiling.trans

end Hilbert16.Blueprint
