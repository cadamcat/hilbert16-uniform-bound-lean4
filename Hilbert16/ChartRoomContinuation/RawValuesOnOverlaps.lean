import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PacketEvaluationRecovery
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.SourceCapabilities
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionPacket
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.PayloadRawCopies
import Hilbert16.ChartRoomContinuation.PayloadRawGermCopies
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Agreement of raw values on common representative domains -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.PacketCalculus
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Representatives give equal values wherever both are defined.
Source: `04-calculus.tex:90–100,223–241`. -/
def RawValuesAgreeOnOverlaps {d : ℕ} (g : LiftedFunction Tag d) : Prop :=
  ∀ r q : g.Representative, Set.EqOn (g.value r) (g.value q) (g.domain r ∩ g.domain q)

/-- Existing representatives with overlapping open domains have the
same ambient germ when their values agree on the overlap. -/
theorem RawValuesAgreeOnOverlaps.germ {d : ℕ} {g : LiftedFunction Tag d}
    (agree : RawValuesAgreeOnOverlaps g) {x : ComplexSpace d} {oldMark newMark : Tag}
    (r : RepresentativeAt g oldMark x) (q : RepresentativeAt g newMark x) :
    g.value r.representative =ᶠ[𝓝 x] g.value q.representative := by
  filter_upwards [((g.domain_open r.representative).inter (g.domain_open q.representative)).mem_nhds
    (show x ∈ g.domain r.representative ∩ g.domain q.representative from ⟨r.contains, q.contains⟩)]
    with y hy
  exact agree r.representative q.representative hy

/-- Literal copies imply agreement on the common domain. -/
theorem RawValuesAgreeOnOverlaps.of_copies {d : ℕ} {g : LiftedFunction Tag d}
    (copies : RawRepresentativeCopies g) : RawValuesAgreeOnOverlaps g := by
  intro r q x hx
  obtain ⟨r', tag, domain, value⟩ := copies (g.tag q) r
  exact (congrFun value x).symm.trans (g.overlap r' q tag ⟨domain.symm ▸ hx.1, hx.2⟩)

/-- An ordinary function packet has one formula on the ordinary input
throughout each of its raw domains. Source: `04-calculus.tex:95–109,623–652`. -/
theorem ordinaryFunctionPacket_rawValuesAgree
    (P Q : RealPacketField Tag F n b) (G : ComplexSpace n → ℂ) (g : Space n → ℝ)
    (hg : AnalyticAt ℝ g b) (ordinary : OrdinaryFunctionPacket P G g hg Q) :
    ∀ sign α, RawValuesAgreeOnOverlaps (Q.core.raw sign α) := by
  intro sign α r q x hx
  have values := ordinary.2.2.2.2.1
  exact (values sign α r x hx.1).trans (values sign α q x hx.2).symm

private theorem liftedAdd_rawValuesAgree {d : ℕ} {g h : LiftedFunction Tag d}
    (left : RawValuesAgreeOnOverlaps g) (right : RawValuesAgreeOnOverlaps h) :
    RawValuesAgreeOnOverlaps (liftedAdd g h) := by
  intro r q x hx
  change (x ∈ g.domain r.repF ∧ x ∈ h.domain r.repG) ∧
    (x ∈ g.domain q.repF ∧ x ∈ h.domain q.repG) at hx
  change g.value r.repF x + h.value r.repG x = g.value q.repF x + h.value q.repG x
  rw [left r.repF q.repF ⟨hx.1.1, hx.2.1⟩, right r.repG q.repG ⟨hx.1.2, hx.2.2⟩]

private theorem liftedRawProduct_rawValuesAgree {L R : RawCoefficientFamily Tag m n k b}
    (left : ∀ sign α, RawValuesAgreeOnOverlaps (L.raw sign α))
    (right : ∀ sign α, RawValuesAgreeOnOverlaps (R.raw sign α))
    (sign : Bool) (d : Fin (m + 1)) (ν : Space d.val) :
    RawValuesAgreeOnOverlaps (liftedRawProduct L R sign d ν) := by
  intro r q x hx
  have hr := (r.mem_domain x).1 hx.1
  have hq := (q.mem_domain x).1 hx.2
  change r.value x = q.value x
  unfold RawProductRepresentative.value
  apply Finset.sum_congr rfl
  intro j _
  rw [left sign ⟨d, j.val.1⟩ (r.left j) (q.left j) ⟨(hr j).1, (hq j).1⟩,
    right sign ⟨d, j.val.2⟩ (r.right j) (q.right j) ⟨(hr j).2, (hq j).2⟩]

private theorem polyFamily_rawValuesAgree (A : PacketTuple C s)
    (operands : ∀ i sign α, RawValuesAgreeOnOverlaps ((A.core i).raw sign α))
    (p : PacketPolynomial s) : ∀ sign α, RawValuesAgreeOnOverlaps ((polyRawFamily A p).raw sign α) := by
  induction p with
  | constant c =>
    intro sign α r q x hx
    rfl
  | input i =>
    intro sign α r q x hx
    change x ∈ polyRawDomain A sign α r ∩ polyRawDomain A sign α q at hx
    change ((A.core i).raw sign α).value (r.rep i) x = ((A.core i).raw sign α).value (q.rep i) x
    exact operands i sign α (r.rep i) (q.rep i)
      ⟨Set.mem_iInter.mp hx.1 i, Set.mem_iInter.mp hx.2 i⟩
  | add left right hleft hright =>
    intro sign α
    exact liftedAdd_rawValuesAgree (hleft sign α) (hright sign α)
  | mul left right hleft hright =>
    intro sign α
    exact liftedRawProduct_rawValuesAgree hleft hright sign α.1 α.2

/-- Polynomial arithmetic preserves agreement on overlapping representative
domains. Terminal labels use one ordinary function.
Source: `04-calculus.tex:95–109,223–241,245–313`. -/
theorem polyOrdinaryTerminalCore_rawValuesAgree (A : PacketTuple C s)
    (p : PacketPolynomial s)
    (operands : ∀ i sign α, RawValuesAgreeOnOverlaps ((A.core i).raw sign α)) :
    ∀ sign α, RawValuesAgreeOnOverlaps ((polyOrdinaryTerminalCore A p).raw sign α) := by
  intro sign α
  change RawValuesAgreeOnOverlaps (polyOrdinaryTerminalRaw A p sign α)
  unfold polyOrdinaryTerminalRaw
  split_ifs
  · intro r q x hx
    rfl
  · exact polyFamily_rawValuesAgree A operands p sign α

#print axioms RawValuesAgreeOnOverlaps.germ
#print axioms RawValuesAgreeOnOverlaps.of_copies
#print axioms ordinaryFunctionPacket_rawValuesAgree
#print axioms polyOrdinaryTerminalCore_rawValuesAgree

end Hilbert16.FramePolynomial.ChartRoomAssembly
