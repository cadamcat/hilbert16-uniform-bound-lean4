import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalList
import Hilbert16.CleanRoom.Calculus.ListedLawRules
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.EliminationCharts.PacketReferenceTargets
/-! # The start from the canonical list of a presentation

The start of the calculation is built by the calculus (`04-calculus.tex:1107–1144`; `11-counting.tex:838–894`): over the
frame of a field on the root chart, a list with the law of a list extends to the canonical list of a presentation
(`CanonicalList.extend`), and its member which realizes the presentation is the new scalar. Its real room is the room of
the frame, so it is a restriction of the frame (`FrameAtom.frameRestriction`): it keeps the root frame and a regime of
the frame. The list passes to the frame of the new scalar (`ListedLaw.toMember`), and its selection of the new scalar
has the law of a list (`CanonicalList.start`). The new scalar has the value of the presentation, so of the given field,
on its real room, which lies in the room of the given field.

The primitive packets, the analytic functions of the ordinary coordinates and the joint law of a list read by the
polynomial rule enter as named premises (`CanonicalList.PrimitiveLeaf`, `CanonicalList.AnalyticLeaf`,
`CanonicalList.JointOfListed`).
Source: `04-calculus.tex:95–109,185–241,245–354,1107–1144`; `11-counting.tex:838–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.CleanRoom.Joint Hilbert16.CleanRoom.JointGrowth

variable {Tag Tag₀ : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The members of a list with the law of a list lie in the real room of the frame. -/
theorem JointGrowth.ListedLaw.member_inside {t : ℕ} {K : PacketCore Tag F n b} {Y : Fin t → FrameAtom K}
    (h : ListedLaw K Y) (e : Fin t) : (Y e).core.realDomain ⊆ K.realDomain := by
  obtain ⟨V, near, order, law, -⟩ := h
  exact law.inside e

/-- A member on the whole real room of its frame is a restriction of the frame. -/
theorem _root_.Hilbert16.Blueprint.FrameAtom.frameRestriction {K : PacketCore Tag F n b} (Z : FrameAtom K)
    (inside : Z.core.realDomain ⊆ K.realDomain) (room : K.realDomain ⊆ Z.core.realDomain) :
    PacketRestriction K Z.core :=
  ⟨Z.backgroundAtlas_frame, Z.background_frame, Z.logarithm_frame, Z.realLift_frame, inside,
    fun R => ⟨R, R.refines_refl, fun T => Eventually.of_forall fun q => room (T.point_admissible q)⟩⟩

namespace CanonicalList

variable {C : RealFlagCoordinates F n b} {PK : RealPacketField Tag F n b}

/-- The start from the canonical list: over the frame of a field on the root chart whose scales are those of the chart,
with a list with the law of a list and a regime, a realization of a presentation by a field whose real room holds the
frame's gives a new scalar realizing the presentation on the root frame, with a regime, the value of the field on its
real room inside the field's, the law of its one-member list, and the frame of the given frame. The regime of the new
scalar is a tail of the regime of the frame. -/
theorem start (joint : JointOfListed PK.core) (prim : PrimitiveLeaf (C := C) Tag₀ PK.core)
    (analytic : AnalyticLeaf (C := C) Tag₀ PK.core)
    (scales : ∀ x ∈ PK.core.realDomain, PK.scale x = C.scale x) (frame : RootFrame C PK.core)
    (anchors : PacketRegimeWitness PK.core) {t : ℕ} {Y : Fin t → FrameAtom PK.core} (law : ListedLaw PK.core Y)
    (context : Fin t) (isContext : (Y context).core = PK.core) (P : RealPacketField Tag₀ F n b)
    (room : PK.core.realDomain ⊆ P.core.realDomain) (f : RootExpression C) (w : Occurrences Tag₀ f)
    (realizes : RealizesAt f w P.core) (value : EqOn P.value f.eval P.core.realDomain) :
    ∃ (X : RealPacketField Tag F n b) (B : PacketRegimeWitness X.core), RootFrame C X.core ∧
      X.core.realDomain ⊆ P.core.realDomain ∧ EqOn X.value P.value X.core.realDomain ∧
      (∃ w' : Occurrences Tag f, RealizesAt f w' X.core) ∧
      ListedLaw X.core (fun _ : Fin 1 => FrameAtom.context X.core) ∧
      (X.core.logarithm = PK.core.logarithm ∧ X.core.backgroundAtlas = PK.core.backgroundAtlas ∧
        X.core.background = PK.core.background ∧ X.core.realLift = PK.core.realLift) ∧
      PacketRestriction PK.core X.core ∧ X.core.freeDomain = PK.core.freeDomain ∧
      ∃ N, ∀ q, B.point q = anchors.point (q + N) := by
  have cert : Certified Tag₀ PK.core f := by
    refine ⟨w, P.core, realizes, room, fun x hx => ?_⟩
    rw [← P.core.realFunction_identity x hx, P.actual x hx, value hx]
  obtain ⟨t', Y', out, -, law', w', realizes', value', room'⟩ :=
    extend joint prim analytic scales f cert Y law context isContext
  have inside : (Y' out).core.realDomain ⊆ PK.core.realDomain := law'.member_inside out
  have cut : PacketRestriction PK.core (Y' out).core := (Y' out).frameRestriction inside room'
  obtain ⟨N, regime, tail⟩ := packetRestriction_regime_tail_exists cut anchors (PacketRequest.nonempty m n k b).some
  have moved := law'.toMember out (fun e => (law'.member_inside e).trans room') regime
  have single := moved.select (u := 1) ⟨fun _ => out, fun a b _ => Subsingleton.elim a b⟩ ⟨0, rfl⟩
  let X : RealPacketField Tag F n b :=
    { core := (Y' out).core
      data := (joint Y' law').choose out
      path_supply := ((joint Y' law').choose out).pathSupply
      value := fun x => ((Y' out).core.realFunction x).re
      analytic := fun x hx => (Complex.reCLM.analyticAt _).comp ((Y' out).core.realFunction_analytic x hx)
      actual := fun x hx => by
        rw [(Y' out).core.realFunction_identity, value' x hx, Complex.ofReal_re] }
  refine ⟨X, regime, frame.of_restriction cut, inside.trans room, fun x hx => ?_, ⟨w', realizes'⟩, single,
    ⟨(Y' out).logarithm_frame, (Y' out).backgroundAtlas_frame, (Y' out).background_frame, (Y' out).realLift_frame⟩,
    cut, (Y' out).freeDomain_frame, N, tail⟩
  change ((Y' out).core.realFunction x).re = P.value x
  rw [value' x hx, Complex.ofReal_re]
  exact (value (room (inside hx))).symm

#print axioms start

end CanonicalList

#print axioms JointGrowth.ListedLaw.member_inside
#print axioms Hilbert16.Blueprint.FrameAtom.frameRestriction

end Hilbert16.CleanRoom
