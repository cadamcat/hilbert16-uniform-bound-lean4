import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticBackgrounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFrameFields
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListJoint
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputColumns
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputSources
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRawDecomposition
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyPremises
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRetag
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSources
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
/-! # Where the sources of the output come from

A source comes from another one when it has the same member, sign, band and join, and its active points are active
points of the other with the same cost (`PositiveAnalytic.SourceFrom`). This passes along estimates which read
others, along the cast of a core, and along the reading at other terminal marks. Every source of the output comes from
a source of the frame or of a member (`PositiveAnalytic.outputSource_from`); in a reply the frame and the members read
the estimates of the list, so every source of the output comes from a source of the list
(`PositiveAnalytic.outputSource_from_list`).
Source: `03-separation.tex:174–205`; `04-calculus.tex:101–127,407–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open Hilbert16.CleanRoom.JointGrowth Hilbert16.FramePolynomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-! ### Sources from sources -/

section Origin

variable {ι : Type} {R R' R'' : PacketRequest m n k b} {T : ControlledPacketTests F b R ι}
  {T' : ControlledPacketTests F b R' ι} {T'' : ControlledPacketTests F b R'' ι} {K K' K'' : PacketCore Tag F n b}

/-- A source `src` comes from a source `old`: the same member, sign, band and join, and its active points are active
points of `old`, with the same cost. -/
def SourceFrom {E : ∀ i, PacketEvaluation K (T.test i)} {E' : ∀ i, PacketEvaluation K' (T'.test i)}
    {U : UniformPacketBounds T E} {U' : UniformPacketBounds T' E'} (src : PacketSourceIndex U')
    (old : PacketSourceIndex U) : Prop :=
  old.member = src.member ∧ old.sign = src.sign ∧ old.band = src.band ∧
    src.term.mechanism.joinIndex = old.term.mechanism.joinIndex ∧
    ∀ z ∈ src.active, z ∈ old.active ∧ src.term.cost z = old.term.cost z

theorem SourceFrom.trans {E : ∀ i, PacketEvaluation K (T.test i)} {E' : ∀ i, PacketEvaluation K' (T'.test i)}
    {E'' : ∀ i, PacketEvaluation K'' (T''.test i)} {U : UniformPacketBounds T E} {U' : UniformPacketBounds T' E'}
    {U'' : UniformPacketBounds T'' E''} {src : PacketSourceIndex U''} {mid : PacketSourceIndex U'}
    {old : PacketSourceIndex U} (h₁ : SourceFrom src mid) (h₂ : SourceFrom mid old) : SourceFrom src old :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₁.2.2.2.1.trans h₂.2.2.2.1,
    fun z hz => ⟨(h₂.2.2.2.2 z (h₁.2.2.2.2 z hz).1).1,
      (h₁.2.2.2.2 z hz).2.trans (h₂.2.2.2.2 z (h₁.2.2.2.2 z hz).1).2⟩⟩

/-- A source of estimates which read others comes from a source of those. -/
theorem sourceFrom_of_reads {E : ∀ i, PacketEvaluation K (T.test i)} {Bd : DifferentiatedPacketBounds T E}
    {E' : ∀ i, PacketEvaluation K (T'.test i)} {Bd' : DifferentiatedPacketBounds T' E'} (reads : ReadsEstimates Bd Bd')
    (src : PacketSourceIndex Bd'.toUniformPacketBounds) :
    ∃ old : PacketSourceIndex Bd.toUniformPacketBounds, SourceFrom src old := by
  obtain ⟨old, member, sign, band, join, cost, -, active⟩ := reads.source src
  exact ⟨old, member, sign, band, join, fun z hz => ⟨active z hz, congrFun cost z⟩⟩

/-- A source of estimates on a cast core comes from a source of the estimates. -/
theorem sourceFrom_cast (h : K = K') {E : ∀ i, PacketEvaluation K (T.test i)} {U : DifferentiatedPacketBounds T E}
    (src : PacketSourceIndex (boundsCastCore h U).toUniformPacketBounds) :
    ∃ old : PacketSourceIndex U.toUniformPacketBounds, SourceFrom src old := by
  subst h
  exact ⟨src, rfl, rfl, rfl, rfl, fun z hz => ⟨hz, rfl⟩⟩

/-- A source of the bounds at other terminal marks comes from the same source of the bounds. -/
theorem sourceFrom_retag (marks : TerminalMarksFree K.toPacketAtlas)
    (backgrounds : ∀ l, TerminalMarksFree (K.backgroundAtlas l)) (tf : ι → Bool → Tag)
    {E : ∀ i, PacketEvaluation K (T.test i)} {U : UniformPacketBounds T E}
    (src : PacketSourceIndex (retagUniform marks backgrounds tf U)) :
    SourceFrom src (retagIndex marks backgrounds tf src) :=
  ⟨rfl, rfl, rfl, rfl, fun z hz => ⟨hz, rfl⟩⟩

end Origin

/-! ### The sources of the output -/

section Output

variable {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  (H : RegularOperation A B) (rm : Room A H.domain) {R O : PacketRequest m n k b}
  (h : R.Refines O) (htay : R.taylorOrder = O.taylorOrder)
  {ι : Type} (fam : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (fam.test i))
  (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i)) (window : ι → RateThreshold m)
  (ready : ∀ i, ∀ᶠ u in atTop, (window i).Ready ((fam.weaken h htay).test i).path u)
  (covers : ∀ i sign α z, ((fam.weaken h htay).test i).InWindow (window i) z.re →
    ((fam.weaken h htay).test i).MainDemandAt R sign α z →
    z ∈ outputDomain H ((fam.weaken h htay).test i) ((E i).weaken h)
      (fun e => (Em i e).weaken h) sign α)
  (J : AnalyticJointEstimates fam E Em)

/-- **Every source of the output comes from a source of the frame or of a member.** -/
theorem outputSource_from {Hw : RateThreshold m}
    {D : DifferentiatedPacketBounds (fam.weaken h htay) (outputEvaluation H rm h htay fam E Em window ready covers)}
    (hD : OutputBoundsSpec H rm h htay fam E Em window ready covers J (Hw := Hw) D)
    (src : PacketSourceIndex D.toUniformPacketBounds) :
    (∃ old : PacketSourceIndex J.context.toUniformPacketBounds, SourceFrom src old) ∨
      ∃ e, ∃ old : PacketSourceIndex (J.member e).toUniformPacketBounds, SourceFrom src old := by
  obtain ⟨cB, lam, hs⟩ := hD.sources src
  rcases hs with ⟨c, -, -, e, atom, hreq, word', hw', dir', r, hmech, hcost, -, -, -, hact⟩ |
    ⟨atom, hreq, word', hw', dir', r, hmech, hcost, -, -, -, hact⟩
  · refine Or.inr ⟨e, ⟨src.member, src.sign, src.band, atom, hreq, word', hw', dir', r⟩, rfl, rfl, rfl, ?_,
      fun z hz => ⟨hact z hz.2, congrFun hcost z⟩⟩
    rw [hmech, memberMechanism_joinIndex]
    rfl
  · refine Or.inl ⟨⟨src.member, src.sign, src.band, atom, hreq, word', hw', dir', r⟩, rfl, rfl, rfl, ?_,
      fun z hz => ⟨hact z hz.1 hz.2, congrFun hcost z⟩⟩
    rw [hmech, frameMechanism_joinIndex]
    rfl

/-- When every source of the frame and of every member comes from a source of some estimates, every source of the
output does. -/
theorem outputSource_from_of {Hw : RateThreshold m}
    {D : DifferentiatedPacketBounds (fam.weaken h htay) (outputEvaluation H rm h htay fam E Em window ready covers)}
    (hD : OutputBoundsSpec H rm h htay fam E Em window ready covers J (Hw := Hw) D)
    {X : Type} {Rx : X → PacketRequest m n k b} {Tx : ∀ x, ControlledPacketTests F b (Rx x) ι}
    {Kx : X → PacketCore Tag F n b} {Ex : ∀ x i, PacketEvaluation (Kx x) ((Tx x).test i)}
    (Ux : ∀ x, UniformPacketBounds (Tx x) (Ex x))
    (context : ∀ old : PacketSourceIndex J.context.toUniformPacketBounds,
      ∃ x, ∃ old' : PacketSourceIndex (Ux x), SourceFrom old old')
    (member : ∀ e (old : PacketSourceIndex (J.member e).toUniformPacketBounds),
      ∃ x, ∃ old' : PacketSourceIndex (Ux x), SourceFrom old old')
    (src : PacketSourceIndex D.toUniformPacketBounds) :
    ∃ x, ∃ old : PacketSourceIndex (Ux x), SourceFrom src old := by
  rcases outputSource_from H rm h htay fam E Em window ready covers J hD src with ⟨old, hold⟩ | ⟨e, old, hold⟩
  · obtain ⟨x, old', h'⟩ := context old
    exact ⟨x, old', hold.trans h'⟩
  · obtain ⟨x, old', h'⟩ := member e old
    exact ⟨x, old', hold.trans h'⟩

end Output

/-! ### The sources of the output in a reply -/

section Reply

variable {A : PacketTuple C s} {u : ℕ} {W : ListRequest m n k u b} {ι : Type} {Af : ControlledPacketTests F b W.controls ι}
  {L : Fin u → FrameAtom C} (BL : OwnEstimates W Af L) {R : PacketRequest m n k b} {T : ControlledPacketTests F b R ι}
  (index : Fin (s + 1) → Fin u) {start : ∀ e i, PacketEvaluation (L (index e)).core (T.test i)}
  {Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R) (e : Fin (s + 1)),
    PacketEvaluation (L (index e)).core T → Prop}
  (J : FrameEstimates T (s + 1) (fun e => L (index e)) start Good) (h₀ : (L (index 0)).core = C)
  (hm : ∀ e, (L (index e.succ)).core = A.core e)
  (cutoffs : ∀ e (src : PacketSourceIndex (J.bounds e).toUniformPacketBounds), src.term.mechanism.joinIndex = none)
  (reads : ∀ e, ReadsEstimates (BL.bounds (index e)) (J.bounds e)) (tf : ι → Bool → Tag)
  (marks : ∀ e, TerminalMarksFree (A.core e).toPacketAtlas)
  (backgrounds : ∀ e l, TerminalMarksFree ((A.core e).backgroundAtlas l))

include reads in
/-- In a reply every source of the frame's joint estimates comes from a source of the list. -/
theorem jointContext_from_list
    (old : PacketSourceIndex (retagJoint tf marks backgrounds
      (analyticJointEstimates_of_frameEstimates J h₀ hm cutoffs)).context.toUniformPacketBounds) :
    ∃ x, ∃ old' : PacketSourceIndex (BL.bounds x).toUniformPacketBounds, SourceFrom old old' := by
  obtain ⟨o₁, h₁⟩ := sourceFrom_cast h₀ (U := J.bounds 0) old
  obtain ⟨o₂, h₂⟩ := sourceFrom_of_reads (reads 0) o₁
  exact ⟨index 0, o₂, h₁.trans h₂⟩

include reads in
/-- In a reply every source of a member's joint estimates comes from a source of the list. -/
theorem jointMember_from_list (e : Fin s)
    (old : PacketSourceIndex ((retagJoint tf marks backgrounds
      (analyticJointEstimates_of_frameEstimates J h₀ hm cutoffs)).member e).toUniformPacketBounds) :
    ∃ x, ∃ old' : PacketSourceIndex (BL.bounds x).toUniformPacketBounds, SourceFrom old old' := by
  have h₁ := sourceFrom_retag (marks e) (backgrounds e) tf
    (U := ((analyticJointEstimates_of_frameEstimates J h₀ hm cutoffs).member e).toUniformPacketBounds) old
  obtain ⟨o₂, h₂⟩ := sourceFrom_cast (hm e) (U := J.bounds e.succ) (retagIndex (marks e) (backgrounds e) tf old)
  obtain ⟨o₃, h₃⟩ := sourceFrom_of_reads (reads e.succ) o₂
  exact ⟨index e.succ, o₃, h₁.trans (h₂.trans h₃)⟩

end Reply

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.SourceFrom.trans
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.sourceFrom_of_reads
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.sourceFrom_cast
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.sourceFrom_retag
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.outputSource_from
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.outputSource_from_of
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.jointContext_from_list
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.jointMember_from_list
