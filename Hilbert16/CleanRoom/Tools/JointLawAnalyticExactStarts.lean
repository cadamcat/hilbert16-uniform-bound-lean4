import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeHistories
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeStarts
import Hilbert16.CleanRoom.Tools.JointLawExactCertifiedStart
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawPolynomialReplyHistoryExact
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
/-! # Exact analytic histories on a common prescribed start restriction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial
open private polynomialStateOnContext_of_same_member from Hilbert16.CleanRoom.Tools.JointLawPolynomialReplyHistoryExact

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {R : PacketRequest m n k b} {Ctx : PacketData C}
  {growth : PacketRequest m n k b → ℝ}
  {A : ControlledPacketTests F b R ℕ} {E : ∀ i, PacketEvaluation Out (A.test i)}
  {bounds : DifferentiatedPacketBounds A E}

/-- The measured common restriction supplies the exact state of each
member at its prescribed later start. The original source history and
its band marks, path, angles and good contours are retained literally.
Source: 03-separation.tex:91–112,142–147,191–205,1211–1287,1335–1392;
04-calculus.tex:34–77,95–158,223–241,623–652. -/
theorem analyticHistories_on_startRestriction
    {start anchor : ℕ → ℝ} (Q : PacketFamilyStartRestriction A E bounds start anchor)
    (laterStart : ∀ q, (A.test q).geometry.commonStart ≤ start q)
    (laterAnchor : ∀ q, (A.test q).workingAnchor ≤ anchor q)
    (history : ℕ → AnalyticNativeHistory (K := Out) Ctx growth)
    (matched : ∀ q, (history q).state.request = R ∧
      HEq ((history q).state.family.test ()) (A.test q) ∧ ((history q).state.evaluation ()).lift = (E q).lift)
    (grows : ∀ L, L.Refines R → PacketLabelGrowth A E L (growth L)) :
    ∃ moved : ℕ → AnalyticNativeHistory (K := Out) Ctx growth,
      ∀ q, (moved q).native = (history q).native ∧
        (moved q).state = ⟨R, Q.controlled.family.reindex (fun _ => q), fun _ => Q.evaluation q,
          Q.differentiated.bounds.reindex (fun _ => q)⟩ := by
  let source (q : ℕ) : PacketPathState Out :=
    ⟨R, A.reindex (fun _ => q), fun _ => E q, bounds.reindex (fun _ => q)⟩
  let state (q : ℕ) : PacketPathState Out :=
    ⟨R, Q.controlled.family.reindex (fun _ => q), fun _ => Q.evaluation q,
      Q.differentiated.bounds.reindex (fun _ => q)⟩
  have origin (q : ℕ) : PolynomialStateOnContext (source q)
      ((Ctx.availability.state (history q).native).family.test ())
      ((Ctx.availability.state (history q).native).evaluation ()).lift :=
    polynomialStateOnContext_of_same_member (history q).origin (matched q).1.symm (matched q).2.1.symm (matched q).2.2.symm
  have read (q : ℕ) : PolynomialStateOnContext (state q) (A.test q) (E q).lift := by
    let cut := Q.controlled.tests q
    have path : SamePacketPath (A.test q) ((state q).family.test ()) := by
      change SamePacketPath (A.test q) (Q.controlled.family.test q)
      unfold SamePacketPath
      rw [cut.path, cut.ordinary]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨path, (laterAnchor q).trans_eq cut.anchor.symm, (laterStart q).trans_eq cut.start.symm,
      (Q.agreement q).lifts, fun j => congrFun cut.epsilon j, ?_⟩
    intro sign j u past
    exact congrFun (cut.rooms sign j).2.1 u
  let moved (q : ℕ) : AnalyticNativeHistory (K := Out) Ctx growth := {
    state := state q
    native := (history q).native
    origin := (read q).of_context_readback (origin q).path (origin q).anchor (origin q).start
      (origin q).lifts (origin q).angles (origin q).good
    growth := fun L paid => framePolyLabelGrowth_reindex Q.controlled.family Q.evaluation (fun _ => q) L _
      (Q.growth L _ (grows L paid)) }
  exact ⟨moved, fun _ => ⟨rfl, rfl⟩⟩

#print axioms analyticHistories_on_startRestriction

end Hilbert16.CleanRoom.JointGrowth
