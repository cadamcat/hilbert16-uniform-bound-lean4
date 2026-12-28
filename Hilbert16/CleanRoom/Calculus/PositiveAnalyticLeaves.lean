import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedRawTaylorRepresentatives
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorSources
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorTree
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.PrefixSupport
/-! # The marks, the germs and the pruning of the analytic output

A representative of a raw function of the output is a choice of representatives of the members' zero-prefix raws, with
one common lift, and of the members' raws of its finite Taylor products; its room and its value read only the rooms
and the values of these. So when every member representative can be given any tag with the same room and value, so
can the output's (`PositiveAnalytic.CompletedRawTaylorRepresentative.retag`). The terminal raws of the members keep
their rooms and values at every mark, so the terminal raws of the output do
(`PositiveAnalytic.analytic_terminalMarksFree`); the law of a list gives this for its members
(`PositiveAnalytic.analytic_marks_of_law`). In the same way a representative at one mark has one at another mark with
the same germ when the members' have (`PositiveAnalytic.completedRaw_sameGermAt`); the backgrounds and logarithms of
the output are the frame's, so the output has the same germs at two marks when the frame and the members have
(`PositiveAnalytic.analytic_sameGerms`). The zero child is a child of the output tree at every prefix, so the output is
pruned at its zero prefixes (`PositiveAnalytic.analytic_zeroPrefixPruned`). So of the leaves of the analytic rule only
its reply is open (`PositiveAnalytic.analyticLeaves_of_reply`).
Source: `04-calculus.tex:90–109,185–241,245–313`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.AnalyticOperations

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-- **A representative of a completed raw at another tag.** When every representative of the members' raws which it
reads has a representative at the tag `t` with the same room and value, the completed representative has one at `t`
with the same room and value. -/
theorem CompletedRawTaylorRepresentative.retag {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (r : CompletedRawTaylorRepresentative A sign d μ) (t : Tag)
    (base : ∀ i (x : ((A.core i).raw sign ⟨d, 0⟩).Representative),
      ∃ y : ((A.core i).raw sign ⟨d, 0⟩).Representative, ((A.core i).raw sign ⟨d, 0⟩).tag y = t ∧
        ((A.core i).raw sign ⟨d, 0⟩).domain y = ((A.core i).raw sign ⟨d, 0⟩).domain x ∧
        ((A.core i).raw sign ⟨d, 0⟩).value y = ((A.core i).raw sign ⟨d, 0⟩).value x)
    (factor : ∀ (p : CompletedPrefixTaylorIndex A sign d μ) (q : Fin p.1.val.length)
      (x : ((A.core (p.2.val q)).raw sign ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).Representative),
      ∃ y : ((A.core (p.2.val q)).raw sign ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).Representative,
        ((A.core (p.2.val q)).raw sign ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).tag y = t ∧
        ((A.core (p.2.val q)).raw sign ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).domain y =
          ((A.core (p.2.val q)).raw sign ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).domain x ∧
        ((A.core (p.2.val q)).raw sign ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).value y =
          ((A.core (p.2.val q)).raw sign ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).value x) :
    ∃ r' : CompletedRawTaylorRepresentative A sign d μ, r'.base.lift = t ∧
      (∀ U, r'.domain U = r.domain U) ∧ ∀ f, r'.value f = r.value f := by
  classical
  choose y yTag yDomain yValue using base
  choose z zTag zDomain zValue using factor
  have yValue' (i : Fin s) (x : ((A.core i).raw sign ⟨d, 0⟩).Representative) (w : ComplexSpace (n + k)) :
      ((A.core i).raw sign ⟨d, 0⟩).value (y i x) w = ((A.core i).raw sign ⟨d, 0⟩).value x w :=
    congrFun (yValue i x) w
  have zValue' (p : CompletedPrefixTaylorIndex A sign d μ) (q : Fin p.1.val.length)
      (x : ((A.core (p.2.val q)).raw sign ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).Representative)
      (w : ComplexSpace (n + k)) :
      ((A.core (p.2.val q)).raw sign ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).value (z p q x) w =
        ((A.core (p.2.val q)).raw sign ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).value x w :=
    congrFun (zValue p q x) w
  obtain ⟨base', lift, tuple, domain⟩ : ∃ base' : AnalyticLiftedRepresentative (fun i => (A.core i).raw sign ⟨d, 0⟩),
      base'.lift = t ∧ base'.tuple = r.base.tuple ∧
        ∀ i, ((A.core i).raw sign ⟨d, 0⟩).domain (base'.input i) =
          ((A.core i).raw sign ⟨d, 0⟩).domain (r.base.input i) :=
    ⟨⟨t, fun i => y i (r.base.input i), fun i => yTag i _⟩, rfl,
      funext fun w => funext fun i => yValue' i _ w, fun i => yDomain i _⟩
  refine ⟨{ base := base'
            factor := fun p q => z p q (r.factor p q)
            factor_lift := fun p q => (zTag p q _).trans lift.symm }, lift, fun U => ?_, fun f => ?_⟩
  · simp only [CompletedRawTaylorRepresentative.domain, AnalyticLiftedRepresentative.room, tuple, domain, zDomain]
  · funext w
    simp only [CompletedRawTaylorRepresentative.value, tuple, zValue']

variable (H : RegularOperation A B) (rm : Room A H.domain)

/-- **The marks of the output.** When the terminal raws of the members keep their rooms and values at every mark, so
do the terminal raws of the output. -/
theorem analytic_terminalMarksFree (marks : ∀ e, TerminalMarksFree (A.core e).toPacketAtlas) :
    TerminalMarksFree (core H rm).toPacketAtlas := by
  intro sign ν r t
  obtain ⟨r', tag, domain, value⟩ := CompletedRawTaylorRepresentative.retag
    (d := Fin.last m) (μ := ν) r t (fun i x => marks i sign 0 x t) (fun p q x => marks _ sign _ x t)
  exact ⟨r', tag, domain H.domain, value H.value⟩

/-- The marks of the output from the law of a list whose members are the members of the operation. -/
theorem analytic_marks_of_law {v : ℕ} {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}
    {Y : Fin v → FrameAtom C} (law : FiniteListLaw V near order Y) {input : Fin s → Fin v}
    (isInput : ∀ e, (Y (input e)).core = A.core e) : TerminalMarksFree (core H rm).toPacketAtlas :=
  analytic_terminalMarksFree H rm fun e => isInput e ▸ law.marks (input e)

/-! ### The germs of the output -/

section Germs

open Filter Topology

/-- **A completed raw has the same germ at two marks** when every member raw which it reads has: a representative at
the first mark is replaced, factor by factor, by representatives at the second mark with the same germs, and its room
and its value near the point read only the germs of these. -/
theorem completedRaw_sameGermAt {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val} {t t' : Tag}
    {y : ComplexSpace (n + k)}
    (base : ∀ i, SameGermAt ((A.core i).raw sign ⟨d, 0⟩) t t' y)
    (factor : ∀ (p : CompletedPrefixTaylorIndex A sign d μ) (q : Fin p.1.val.length),
      SameGermAt ((A.core (p.2.val q)).raw sign ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩) t t' y) :
    SameGermAt (Hilbert16.AnalyticOperations.OrdinaryData.completedRawTaylorSource H sign d μ) t t' y := by
  classical
  intro r
  obtain ⟨R, hy, hlift⟩ := r
  have hy' := (R.mem_domain H.domain y).mp hy
  have hin (i : Fin s) : y ∈ ((A.core i).raw sign ⟨d, 0⟩).domain (R.base.input i) :=
    mem_iInter.mp (interior_subset hy'.1).1 i
  choose x hx using fun i => base i ⟨R.base.input i, hin i, (R.base.same_lift i).trans hlift⟩
  choose w hw using fun p q => factor p q ⟨R.factor p q, hy'.2 p q, (R.factor_lift p q).trans hlift⟩
  let R' : CompletedRawTaylorRepresentative A sign d μ :=
    { base := ⟨t', fun i => (x i).representative, fun i => (x i).same_lift⟩
      factor := fun p q => (w p q).representative
      factor_lift := fun p q => (w p q).same_lift }
  have htuple : R.base.tuple =ᶠ[𝓝 y] R'.base.tuple := by
    filter_upwards [eventually_all.mpr hx] with z hz
    funext i
    exact hz i
  have hfactor : ∀ᶠ z in 𝓝 y, ∀ (p : CompletedPrefixTaylorIndex A sign d μ) (q : Fin p.1.val.length),
      ((A.core (p.2.val q)).raw sign ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).value (R.factor p q) z =
        ((A.core (p.2.val q)).raw sign ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).value (R'.factor p q) z :=
    eventually_all.mpr fun p => eventually_all.mpr fun q => hw p q
  have hroom : y ∈ R'.base.room H.domain := by
    unfold AnalyticLiftedRepresentative.room
    rw [mem_interior_iff_mem_nhds]
    refine inter_mem (iInter_mem.mpr fun i =>
      (((A.core i).raw sign ⟨d, 0⟩).domain_open _).mem_nhds (x i).contains) ?_
    have hU : R.base.tuple ⁻¹' H.domain ∈ 𝓝 y :=
      mem_of_superset (mem_interior_iff_mem_nhds.mp hy'.1) inter_subset_right
    filter_upwards [hU, htuple] with z hz he
    show R'.base.tuple z ∈ H.domain
    rw [← he]
    exact hz
  refine ⟨⟨R', (R'.mem_domain H.domain y).mpr ⟨hroom, fun p q => (w p q).contains⟩, rfl⟩, ?_⟩
  filter_upwards [htuple, hfactor] with z ht hf
  show R.value H.value z = R'.value H.value z
  simp only [CompletedRawTaylorRepresentative.value, ht, hf]

/-- **The germs of the output.** When the frame and every member have the same germs at two marks in a band, so has
the output: its raws are completed raws of the members' raws in the band, and its backgrounds, background raws and
logarithms are the frame's. -/
theorem analytic_sameGerms {sign : Bool} {j : Fin m} {t t' : Tag} {y : ComplexSpace (n + k)}
    (frame : SameGerms C sign j t t' y) (members : ∀ e, SameGerms (A.core e) sign j t t' y) :
    SameGerms (core H rm) sign j t t' y where
  raw α hα := completedRaw_sameGermAt H (fun i => (members i).raw ⟨α.1, 0⟩ hα) (fun p q => (members _).raw _ hα)
  backgroundRaw := frame.backgroundRaw
  background := frame.background
  logarithm := frame.logarithm

/-- The germs of the output in the form which the law of the longer list asks. -/
theorem analytic_germs : ∀ sign j t t' y, FrameAt C sign j t y → SameGerms C sign j t t' y →
    (∀ e, SameGerms (A.core e) sign j t t' y) → SameGerms (core H rm) sign j t t' y :=
  fun _ _ _ _ _ _ frame members => analytic_sameGerms H rm frame members

end Germs

/-! ### Pruning at zero prefixes, and the leaves of the rule from its reply -/

/-- **The output is pruned at its zero prefixes**: the zero child is a child of the output tree at every prefix, so every
zero prefix is reachable. -/
theorem analytic_zeroPrefixPruned : ZeroPrefixPruned (core H rm) := by
  intro sign j _ _ i
  exact Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree_zero_child H sign _ _

/-- **The leaves of the analytic rule from its reply.** The marks come from the law of the list, the germs from the
frame's and the members', the pruning from the output tree; only the reply is left. -/
theorem analyticLeaves_of_reply {v : ℕ} {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}
    {Y : Fin v → FrameAtom C} (law : FiniteListLaw V near order Y) (c₀ : Fin v) (input : Fin s → Fin v)
    (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = A.core e) (free : rm.free = C.freeDomain)
    (reply : ∀ G : Fin v → PacketRequest m n k b → ℝ, (∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) →
      ∃ g : PacketRequest m n k b → ℝ, (∀ P Q, P.SameGrowthShape Q → g P = g Q) ∧
        ∃ limits : AnalyticContourLimits m n k b,
          AnalyticReplyAtOperandSeeds H rm c₀ input V limits isContext isInput free G g) :
    AnalyticLeaves H rm c₀ input V isContext isInput free :=
  ⟨reply, analytic_marks_of_law H rm law isInput, analytic_germs H rm, analytic_zeroPrefixPruned H rm⟩

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.CompletedRawTaylorRepresentative.retag
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.analytic_terminalMarksFree
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.analytic_marks_of_law
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.completedRaw_sameGermAt
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.analytic_germs
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.analytic_zeroPrefixPruned
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.analyticLeaves_of_reply
