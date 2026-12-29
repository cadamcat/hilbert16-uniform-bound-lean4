import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.RetestSelection
/-! # The requests which pay for an individual sample -/

noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} (t : PacketTest F n b R)

/-- Use the band below its side, or the specified collar or fringe.
Source: 03-separation.tex:115–147 and 04-calculus.tex:95–109,128–134. -/
def region (u : PacketDomainUse m) : Set ℂ :=
  t.ownerRegion u.sign u.owner u.region

def owned (u : PacketDomainUse m) : Prop :=
  u.owner.val = u.label.1.val ∨
    (u.owner.val + 1 = u.label.1.val ∧ u.region = .fringe) ∨ u.label.1.val = m

/-- An explicit nonterminal label on its own band or a main
domain request on its actual owning region. A terminal use
can have any owner, and needs no separate explicit label.
Source: `04-calculus.tex:95–109,128–134`. -/
def Paid (sign : Bool) (α : PacketLabel m) (z : ℂ) : Prop :=
  ((sign,α) ∈ R.labels ∧ ∃ j : Fin m, α.1 = j.castSucc ∧
    z ∈ (t.geometry.room sign j).belowSide) ∨
  ∃ u ∈ R.domainUses, u.backgroundNode = none ∧ u.sign = sign ∧
    u.label = α ∧ owned u ∧ z ∈ region t u

variable {T : Type} {C : PacketCore T F n b}

end Hilbert16.CleanRoom.Refinement
