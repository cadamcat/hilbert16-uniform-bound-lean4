import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedCriterion
import Hilbert16.CleanRoom.Calculus.CanonicalList
import Hilbert16.CleanRoom.Calculus.CanonicalRoot
import Hilbert16.CleanRoom.Calculus.CanonicalStart
import Hilbert16.CleanRoom.Calculus.LeadingTargets
import Hilbert16.CleanRoom.Calculus.StartCertificate
import Hilbert16.CleanRoom.Calculus.UniformDatumLaw
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.OrdinaryBox
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Unit
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The start from the canonical list is positive

A raw expression whose real values are locally uniformly bounded near the anchored ordinary point is positive
(`04-calculus.tex:205–207,557–567`): `positive_of_local_bound`, with the leading separation of a datum. The new scalar
of the start has the value of the field on its real room, and both lie on the same root frame, so a regime of the new
scalar is a regime of the field with the same points (`regimeOfShared`, from `realScaleFunction_eq_at` and
`realBackgroundFunction_eq_at`). A positive field with a datum converges at its regimes (`limit_of_positive`,
`limit_at_anchors`), so the value is bounded along every regime of the new scalar and, by `ordinary_box`, on an ordinary
ball along one of them (`positive_of_sameFrame`). So the start of a positive field is positive
(`CanonicalList.rootStart_positive`, `CanonicalList.certificateStart_positive`).
Source: `04-calculus.tex:197–207,557–615,1107–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.LocalElimination Hilbert16.TerminalAtlas Hilbert16.OneRateLayers
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Two cores with the same logarithms and the same real lift at a point of both real rooms have the same scales
there. -/
theorem realScaleFunction_eq_at (C D : PacketCore Tag F n b) (hlog : D.logarithm = C.logarithm)
    {y : Space (n + k)} (hlift : D.realLift y = C.realLift y) (hC : y ∈ C.realDomain) (hD : y ∈ D.realDomain) :
    D.realScaleFunction y = C.realScaleFunction y := by
  have hband : D.firstBand = C.firstBand := Fin.ext (D.firstBand_zero.trans C.firstBand_zero.symm)
  funext i
  rw [D.realScale_identity y hD i, C.realScale_identity y hC i]
  obtain ⟨s, hs⟩ : ∃ s : RepresentativeAt (C.logarithm true C.firstBand i) (C.realLift y)
      (fun j => (y j : ℂ)), s.value = (D.realLogarithm y hD i).value := by
    rw [← hlog, ← hband, ← hlift]
    exact ⟨D.realLogarithm y hD i, rfl⟩
  have heq : s.value = (C.realLogarithm y hC i).value :=
    (C.logarithm true C.firstBand i).overlap s.representative
      (C.realLogarithm y hC i).representative
      (s.same_lift.trans (C.realLogarithm y hC i).same_lift.symm)
      ⟨s.contains, (C.realLogarithm y hC i).contains⟩
  rw [← hs, heq]

/-- Two cores with the same backgrounds and the same real lift at a point of both real rooms have the same real
backgrounds there. -/
theorem realBackgroundFunction_eq_at (C D : PacketCore Tag F n b) (hbackground : D.background = C.background)
    {x : Space (n + k)} (hlift : D.realLift x = C.realLift x) (hC : x ∈ C.realDomain) (hD : x ∈ D.realDomain) :
    D.realBackgroundFunction x = C.realBackgroundFunction x := by
  have hband : D.firstBand = C.firstBand := Fin.ext (D.firstBand_zero.trans C.firstBand_zero.symm)
  funext i
  obtain ⟨s, hs⟩ : ∃ s : RepresentativeAt (C.background true C.firstBand i) (C.realLift x)
      (fun j => (x j : ℂ)), s.value = (D.realBackground x hD i).value := by
    rw [← hbackground, ← hband, ← hlift]
    exact ⟨D.realBackground x hD i, rfl⟩
  have heq : s.value = (C.realBackground x hC i).value :=
    (C.background true C.firstBand i).overlap s.representative
      (C.realBackground x hC i).representative
      (s.same_lift.trans (C.realBackground x hC i).same_lift.symm)
      ⟨s.contains, (C.realBackground x hC i).contains⟩
  exact congrArg Complex.re ((D.realBackground_identity x hD i).symm.trans
    (hs.symm.trans (heq.trans (C.realBackground_identity x hC i))))

/-- A regime of a core is a regime of a core with the same logarithms and backgrounds and the same real lifts at its
points, when its points lie in the second real room. -/
def regimeOfShared (C D : PacketCore Tag F n b) (W : PacketRegimeWitness C) (hlog : D.logarithm = C.logarithm)
    (hbackground : D.background = C.background) (hlift : ∀ q, D.realLift (W.point q) = C.realLift (W.point q))
    (inside : ∀ q, W.point q ∈ D.realDomain) : PacketRegimeWitness D where
  point := W.point
  admissible := inside
  ordinary_converges := W.ordinary_converges
  flag := W.flag
  flag_saturated := W.flag_saturated
  flag_scale := by
    intro q i
    rw [← D.realScale_identity _ (inside q),
      realScaleFunction_eq_at C D hlog (hlift q) (W.admissible q) (inside q),
      C.realScale_identity _ (W.admissible q)]
    exact W.flag_scale q i
  flag_background := by
    intro q i
    rw [D.realBackground_identity]
    change W.flag.background q i = D.realBackgroundFunction (W.point q) i
    rw [realBackgroundFunction_eq_at C D hbackground (hlift q) (W.admissible q) (inside q)]
    have hw := W.flag_background q i
    rw [C.realBackground_identity] at hw
    exact hw

/-- A field with a datum, on the frame of a positive field with a datum, with its value on a real room inside the
field's, is positive. Source: `04-calculus.tex:197–207,557–615`. -/
theorem positive_of_sameFrame (X P : RealPacketField Tag F n b) (D : PacketData X.core)
    (hlog : X.core.logarithm = P.core.logarithm) (hbackground : X.core.background = P.core.background)
    (hlift : ∀ x ∈ X.core.realDomain, X.core.realLift x = P.core.realLift x)
    (room : X.core.realDomain ⊆ P.core.realDomain) (value : EqOn X.value P.value X.core.realDomain)
    (B : PacketRegimeWitness X.core) (law : ComplexDatumLaw P.core) (pos : P.Positive) : X.Positive := by
  obtain ⟨lim⟩ := limit_of_positive P law pos
  let z := Germ.value ((P.core.tree.array true).coeff 0 : Germ (𝓝 b) ℂ)
  have same : PacketRestriction P.core P.core :=
    ⟨rfl, rfl, rfl, rfl, subset_rfl, fun R => ⟨R, R.refines_refl, fun T => Eventually.of_forall T.point_admissible⟩⟩
  have pay (W : PacketRegimeWitness X.core) : ∀ᶠ q in atTop, |X.value (W.point q)| ≤ ‖z‖ + 1 := by
    let W' := regimeOfShared X.core P.core W hlog.symm hbackground.symm
      (fun q => (hlift _ (W.admissible q)).symm) (fun q => room (W.admissible q))
    have conv := limit_at_anchors (P := P) (A := W') same lim true
    filter_upwards [conv.norm.eventually (gt_mem_nhds (lt_add_one ‖z‖))] with q hq
    rw [value (W.admissible q), ← Real.norm_eq_abs, ← Complex.norm_real]
    exact le_of_lt hq
  obtain ⟨r, hr, all⟩ := ordinary_box B (fun x => |X.value x| ≤ ‖z‖ + 1) pay
  exact positive_of_local_bound X B ⟨r, ‖z‖ + 1, hr, by positivity, all⟩ fun nonzero => realLeadingSeparation D nonzero

namespace CanonicalList

open Hilbert16.CleanRoom.Joint Hilbert16.CleanRoom.JointGrowth

variable {C : RealFlagCoordinates F n b}

/-- A core with the logarithms, the background atlas, the backgrounds and the real marks of a framed core, on a part of
its real room, is framed along every tail of the regime. Source: `04-calculus.tex:95–109,1107–1125`. -/
theorem framedAt_of_sameFrame {Tag₁ Tag₂ : Type} {K : PacketCore Tag₁ F n b} {D : PacketCore Tag₂ F n b}
    {W : PacketRegimeWitness K} {B : PacketRegimeWitness D} (tags : Tag₁ = Tag₂) (frame : FramedAt K W)
    (hlog : HEq D.logarithm K.logarithm) (hatlas : HEq D.backgroundAtlas K.backgroundAtlas)
    (hbackground : HEq D.background K.background) (hlift : ∀ x ∈ D.realDomain, HEq (D.realLift x) (K.realLift x))
    (room : D.realDomain ⊆ K.realDomain) {N : ℕ} (tail : ∀ q, B.point q = W.point (q + N)) : FramedAt D B := by
  subst tags
  replace hlog := eq_of_heq hlog
  replace hatlas := eq_of_heq hatlas
  replace hbackground := eq_of_heq hbackground
  replace hlift : ∀ x ∈ D.realDomain, D.realLift x = K.realLift x := fun x hx => eq_of_heq (hlift x hx)
  obtain ⟨C, s, mono, points, ⟨tag, E, reg, logs, atlas, real⟩, domain, same⟩ := frame
  refine ⟨C, fun q => s (q + N), fun a c h => mono (Nat.add_lt_add_right h N),
    fun q => (tail q).trans (points (q + N)), ⟨tag, E, reg, ?_, ?_, fun x hx => ?_⟩, room.trans domain,
    fun x hx => ⟨?_, ?_⟩⟩
  · rw [hlog]
    exact logs
  · rw [hatlas]
    exact atlas
  · rw [hlift x hx]
    exact real x (room hx)
  · rw [realScaleFunction_eq_at K D hlog (hlift x hx) (room hx) hx]
    exact (same x (room hx)).1
  · rw [realBackgroundFunction_eq_at K D hbackground (hlift x hx) (room hx) hx]
    exact (same x (room hx)).2

/-- The start from the canonical list over the constant scalar of the root chart, for a positive field with a datum on
the root frame of an extension: the new scalar is positive, its regime is along a tail of the references, and it has the
logarithms, the background atlas, the backgrounds and the real marks of the field on its real room. -/
theorem rootStart_positive {Tag₀ : Type} (tag : Tag₀ = FlagLift F) (hm : 0 < m)
    (joint : ∀ K : PacketCore (FlagLift F) F n b, JointOfListed K)
    (prim : ∀ K : PacketCore (FlagLift F) F n b, PrimitiveLeaf (C := C) Tag₀ K)
    (analytic : ∀ K : PacketCore (FlagLift F) F n b, AnalyticLeaf (C := C) Tag₀ K)
    (P : RealPacketField Tag₀ F n b) {s : ℕ → ℕ} (hs : StrictMono s)
    (anchored : ∀ q, C.reference (s q) ∈ P.core.realDomain) (E : FlagChartExtension C) (reg : FlagChartRegular E)
    (logs : HEq P.core.logarithm (fun (_ : Bool) (_ : Fin m) i => flagFrameLogarithm E reg i))
    (atlas : HEq P.core.backgroundAtlas (flagFrameBackgroundAtlas E reg))
    (real : ∀ x ∈ P.core.realDomain, HEq (P.core.realLift x) (none : FlagLift F))
    (law : ComplexDatumLaw P.core) (pos : P.Positive)
    (f : RootExpression C) (w : Occurrences Tag₀ f) (realizes : RealizesAt f w P.core)
    (value : EqOn P.value f.eval P.core.realDomain) :
    ∃ (X : RealPacketField (FlagLift F) F n b) (B : PacketRegimeWitness X.core), RootFrame C X.core ∧
      X.core.realDomain ⊆ P.core.realDomain ∧ EqOn X.value P.value X.core.realDomain ∧
      (∃ w' : Occurrences (FlagLift F) f, RealizesAt f w' X.core) ∧
      ListedLaw X.core (fun _ : Fin 1 => FrameAtom.context X.core) ∧ X.Positive ∧
      (∃ N, ∀ q, B.point q = C.reference (s (q + N))) ∧
      (HEq X.core.logarithm P.core.logarithm ∧ HEq X.core.backgroundAtlas P.core.backgroundAtlas ∧
        HEq X.core.background P.core.background ∧
        ∀ x ∈ X.core.realDomain, HEq (X.core.realLift x) (P.core.realLift x)) ∧
      (∀ x ∈ X.core.realDomain, X.core.realScaleFunction x = C.scale x ∧
        X.core.realBackgroundFunction x = C.background (packetOrdinaryInput x)) ∧
      X.core.freeDomain = P.core.freeDomain ∩ C.freeDomain ∧
      ((∀ᶠ q in atTop, C.reference q ∈ P.core.realDomain) → ∀ᶠ q in atTop, C.reference q ∈ X.core.realDomain) := by
  subst tag
  obtain ⟨PK, Y, scales, frame, ⟨anchors, N₀, base⟩, law₀, isContext, room, ⟨logsK, atlasK, realK⟩, sameK, freeK,
    roomK⟩ := rootBase hm joint P hs anchored E reg
  obtain ⟨X, B, frameX, roomX, valueX, realizesX, listedX, ⟨logX, atlasX, backgroundX, liftX⟩, cutX, freeX, N₁, tail⟩ :=
    start (joint PK.core) (prim PK.core) (analytic PK.core) scales frame anchors law₀ 0 isContext P room f w
      realizes value
  have hlog : X.core.logarithm = P.core.logarithm := logX.trans (eq_of_heq (logsK.trans logs.symm))
  have hatlas : X.core.backgroundAtlas = P.core.backgroundAtlas := atlasX.trans (eq_of_heq (atlasK.trans atlas.symm))
  have hbackground : X.core.background = P.core.background := by
    funext sign j l
    rw [X.core.background_raw_identity, P.core.background_raw_identity, hatlas]
  have hlift : ∀ x ∈ X.core.realDomain, X.core.realLift x = P.core.realLift x := fun x hx => by
    rw [liftX, realK x]
    exact (eq_of_heq (real x (roomX hx))).symm
  have sameX : ∀ x ∈ X.core.realDomain, X.core.realScaleFunction x = C.scale x ∧
      X.core.realBackgroundFunction x = C.background (packetOrdinaryInput x) := fun x hx =>
    ⟨(realScaleFunction_eq_at PK.core X.core cutX.logarithm (congrFun cutX.lift x) (cutX.real_subset hx) hx).trans
        (sameK x (cutX.real_subset hx)).1,
      (realBackgroundFunction_eq_at PK.core X.core cutX.background (congrFun cutX.lift x) (cutX.real_subset hx)
        hx).trans (sameK x (cutX.real_subset hx)).2⟩
  have coveredX : (∀ᶠ q in atTop, C.reference q ∈ P.core.realDomain) →
      ∀ᶠ q in atTop, C.reference q ∈ X.core.realDomain := fun hP => by
    refine covered_of_restriction sameK ?_ cutX
    rw [roomK]
    filter_upwards [hP, C.ordinary_limit.eventually
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self E.radius_positive))] with q hq hball
    exact ⟨⟨((P.core.real_domain_product _).mp hq).1, hball⟩, ((P.core.real_domain_product _).mp hq).2,
      C.reference_free q⟩
  exact ⟨X, B, frameX, roomX, valueX, realizesX, listedX,
    positive_of_sameFrame X P X.data hlog hbackground hlift roomX valueX B law pos, ⟨N₁ + N₀,
    fun q => by rw [tail q, base, Nat.add_assoc]⟩, ⟨heq_of_eq hlog, heq_of_eq hatlas, heq_of_eq hbackground,
    fun x hx => heq_of_eq (hlift x hx)⟩, sameX, freeX.trans freeK, coveredX⟩

/-- The start of the calculation for a positive root certificate, from the canonical list of its presentation: the new
scalar is positive, its regime is along a tail of the anchors of the certificate, and it is framed along its regime. -/
theorem certificateStart_positive {Tag₀ : Type} {P : RealPacketField Tag₀ F n b} {A : PacketRegimeWitness P.core}
    (source : RootCertificate P A) (positive : P.Positive) (hm : 0 < m)
    (joint : ∀ K : PacketCore (FlagLift F) F n b, JointOfListed K)
    (prim : ∀ (C : RealFlagCoordinates F n b) (K : PacketCore (FlagLift F) F n b), PrimitiveLeaf (C := C) Tag₀ K)
    (analytic : ∀ (C : RealFlagCoordinates F n b) (K : PacketCore (FlagLift F) F n b), AnalyticLeaf (C := C) Tag₀ K) :
    ∃ (C : RealFlagCoordinates F n b) (r : ℕ) (f : Fin r → RootExpression C) (γ : Fin r → Option (Space m))
      (X : RealPacketField (FlagLift F) F n b) (B : PacketRegimeWitness X.core), RootFrame C X.core ∧
      X.core.realDomain ⊆ P.core.realDomain ∧ EqOn X.value P.value X.core.realDomain ∧
      (∃ w' : Occurrences (FlagLift F) (RootExpression.assemble f γ),
        RealizesAt (RootExpression.assemble f γ) w' X.core) ∧
      ListedLaw X.core (fun _ : Fin 1 => FrameAtom.context X.core) ∧ X.Positive ∧
      (∃ N, ∀ q, B.point q = A.point (q + N)) ∧ FramedAt X.core B := by
  have framed : FramedAt P.core A := source.framed
  obtain ⟨⟨-, uniform⟩, C, s, -, mono, hit, frame, r, f, γ, w, accepts⟩ := source
  obtain ⟨E, reg, logs, atlas, real⟩ := frame.2
  obtain ⟨X, B, frameX, roomX, valueX, realizesX, listedX, posX, ⟨N, tail⟩, ⟨hlog, hatlas, hbackground, hlift⟩, -⟩ :=
    rootStart_positive frame.1 hm joint (prim C) (analytic C) P mono (fun q => hit q ▸ A.admissible q) E reg logs
      atlas real uniform.law positive _ w accepts.1 accepts.2.1
  have tailA (q : ℕ) : B.point q = A.point (q + N) := (tail q).trans (hit (q + N)).symm
  exact ⟨C, r, f, γ, X, B, frameX, roomX, valueX, realizesX, listedX, posX, ⟨N, tailA⟩,
    framedAt_of_sameFrame frame.1 framed hlog hatlas hbackground hlift roomX tailA⟩

#print axioms realScaleFunction_eq_at
#print axioms realBackgroundFunction_eq_at
#print axioms regimeOfShared
#print axioms positive_of_sameFrame
#print axioms framedAt_of_sameFrame
#print axioms rootStart_positive
#print axioms certificateStart_positive

end CanonicalList

end Hilbert16.CleanRoom
