import Hilbert16.CleanRoom.Calculus.TerminalSourceAt
import Hilbert16.Separation.Pending.UniformChildStep
import Hilbert16.CleanRoom.Calculus.PositiveTerminalChain
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PositiveCappedTerminalFamily
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStarts
/-! # Terminal families along certified families below angle caps

Along one certified controlled family with no retained joins, anchored at its working anchors, with its ordinary room
inside a compact terminal room `K` of a leaf whose earlier children have zero subtrees and inside the item domains of
its chain, the chain to the leaf with the child steps and the terminal step below given angle caps ends in one
controlled terminal family, anchored at given anchors receding from the working anchors, whose next tests are reached
from the family by certified successors with their rooms inside those of their sources, and ask the prefix labels of
every band. Its form at anchors at least a fixed distance `Lc` past the working anchors, with the terminal family of
backstep at most `Lc` (`CappedTerminalAtDistance`, named premise), gives the terminal families along certified families
(`TerminalAlongCertifiedAt`) at such a leaf: caps at half the asked angles, a tail where the narrowing errors are small,
the starts at the anchors, and the raw domains from the coverage of the next bounds. The premise is paid at the
distance `m · shiftMax + Lterm` by certified successors whose least shifts are at most `shiftMax` and the capped
terminal families at a fixed margin `Lterm` at the last band (`CappedTerminalAtMargin`, named premise).
Source: `03-separation.tex:91–112,1065–1166,1211–1299,1335–1427`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {Lf Lc : ℝ}

private theorem isolation_samePacketPath' {D : PacketData C} {p : Fin m} {ell : Space m} {a : ℝ}
    {last : p.val + 1 = m} {G₁ G₂ : SelectedCoupledPrefix D.pathSupply p ell} (hG : G₁ = G₂)
    {e₁ : EarlierTerminalZero G₁ a} {e₂ : EarlierTerminalZero G₂ a} {I₁ : TerminalIsolation G₁ a last e₁}
    {I₂ : TerminalIsolation G₂ a last e₂} (hI : HEq I₁ I₂) {R₀ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} (h : SamePacketPath T₀ I₂.next.test) : SamePacketPath T₀ I₁.next.test := by
  cases hG
  have he : e₁ = e₂ := Subsingleton.elim e₁ e₂
  cases he
  have h_eq : I₁ = I₂ := eq_of_heq hI
  rw [h_eq]
  exact h

private theorem isolation_lift' {D : PacketData C} {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
    {G₁ G₂ : SelectedCoupledPrefix D.pathSupply p ell} (hG : G₁ = G₂)
    {e₁ : EarlierTerminalZero G₁ a} {e₂ : EarlierTerminalZero G₂ a} {I₁ : TerminalIsolation G₁ a last e₁}
    {I₂ : TerminalIsolation G₂ a last e₂} (hI : HEq I₁ I₂) :
    (I₁.next.evaluation ()).lift = (I₂.next.evaluation ()).lift := by
  cases hG
  have he : e₁ = e₂ := Subsingleton.elim e₁ e₂
  cases he
  have h_eq : I₁ = I₂ := eq_of_heq hI
  rw [h_eq]

private theorem isolation_window' {D : PacketData C} {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
    {G₁ G₂ : SelectedCoupledPrefix D.pathSupply p ell} (hG : G₁ = G₂)
    {e₁ : EarlierTerminalZero G₁ a} {e₂ : EarlierTerminalZero G₂ a} {I₁ : TerminalIsolation G₁ a last e₁}
    {I₂ : TerminalIsolation G₂ a last e₂} (hI : HEq I₁ I₂)
    (h : ∀ sign z, z ∈ terminalCoupledDomain I₂.narrowing.geometry sign p →
      I₂.next.test.InWindow I₂.next.coupled.bounds.threshold z.re) :
    ∀ sign z, z ∈ terminalCoupledDomain I₁.narrowing.geometry sign p →
      I₁.next.test.InWindow I₁.next.coupled.bounds.threshold z.re := by
  cases hG
  have he : e₁ = e₂ := Subsingleton.elim e₁ e₂
  cases he
  have h_eq : I₁ = I₂ := eq_of_heq hI
  rw [h_eq]
  exact h

private theorem room_domain_of_heq {R R' : PacketRequest m n k b} (hR : R = R') {T : PacketTest F n b R}
    {T' : PacketTest F n b R'} (hT : HEq T T') (sign : Bool) (l : Fin m) :
    (T.geometry.room sign l).domain = (T'.geometry.room sign l).domain := by
  subst hR
  cases hT
  rfl

end Hilbert16.CleanRoom
