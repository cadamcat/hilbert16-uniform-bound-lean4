import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryAnchorProfileTransport
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.SeededCommonFamily
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.Targets
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Common polynomial estimates on actual context anchor families

Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–127,245–313.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- One context subspace family, its actual histories, and common polynomial
estimates on that same family weakened to the frame overlay. The polynomial
bounds are selected for the whole family, before its individual histories.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:34–77,95–127. -/
structure FramePolyCommonFamily {C : PacketCore Tag F n b} (D : PacketData C)
    (A : PacketTuple C s) (p : PacketPolynomial s)
    (input R : PacketRequest m n k b)
    (T : PacketTargets C (D.plan input).working)
    (g : PacketRequest m n k b → ℝ) {d : ℕ} (M : Fin d → Fin n → ℝ) where
  tests : IndependentAnchorTests T (D.plan input).comparisons
  profile : OrdinaryAnchorProfileData tests
  subspace : ∀ q z, OrdinaryConstraint b M ((tests.family.test q).ordinary.value z)
  contextBounds : DifferentiatedPacketBounds tests.family tests.evaluation
  geometry : UniformAnchorGeometry tests
  forward : tests.family.UniformForwardThresholds
  rate : ∀ q (i : Fin m) (u : ℝ), (tests.family.test q).geometry.commonStart < u →
    (tests.family.test q).path.referenceLog i u ≤
      D.uniform_forward_anchors.rateConstant * (tests.family.test q).path.rate i u
  contextGrowth : ∀ J : PacketRequest m n k b, J.GrowthExtension input →
    PacketLabelGrowth tests.family tests.evaluation J (D.uniform_forward_anchors.growthBound J)
  histories : ℕ → D.availability.History
  correspondence : ∀ q,
    (D.availability.state (histories q)).request = (D.plan input).working ∧
    HEq ((D.availability.state (histories q)).family.test ()) (tests.family.test q) ∧
    ((D.availability.state (histories q)).evaluation ()).lift = (tests.evaluation q).lift ∧
    ∀ J : PacketRequest m n k b, J.GrowthExtension input →
      PacketLabelGrowth (D.availability.state (histories q)).family
        (D.availability.state (histories q)).evaluation J (D.uniform_forward_anchors.growthBound J)
  refines : R.Refines (D.plan input).working
  evaluation : ∀ q, PacketEvaluation (framePolyCore A p)
    ((tests.family.weaken (PacketRequest.frameOverlay_refines_right refines) rfl).test q)
  bounds : DifferentiatedPacketBounds
    (tests.family.weaken (PacketRequest.frameOverlay_refines_right refines) rfl) evaluation
  lifts : ∀ q sign j, (evaluation q).lift sign j = (tests.evaluation q).lift sign j
  growth : ∀ J : PacketRequest m n k b,
    J.Refines (R.frameOverlay (D.plan input).working) →
    PacketLabelGrowth (tests.family.weaken (PacketRequest.frameOverlay_refines_right refines) rfl)
      evaluation J (g J)

/-- Construct common polynomial estimates on the context's actual subspace
production for the polynomial targets. The original core and prepared context
plan are retained, together with the source histories and common geometry.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–127,245–313. -/
def framePolyCommonSubspaceFamily {C : PacketCore Tag F n b} (D : PacketData C)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s)
    (Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g)
    (K : PacketRequest m n k b)
    (T : PacketTargets (framePolyCore A p) (framePolyPlan A p D prepare refines Q hQ K).working)
    (d : ℕ) (M : Fin d → Fin n → ℝ)
    (hconstraint : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    let R := (framePolyControlPlan A p D K).working
    let base := framePolyBase prepare (Q R) K
    let O := (D.plan base).working
    let Tctx := framePolyTargetsToContext A p R O T
    FramePolyCommonFamily D A p base R Tctx g M := by
  classical
  let R := (framePolyControlPlan A p D K).working
  let base := framePolyBase prepare (Q R) K
  let O := (D.plan base).working
  let Tctx := framePolyTargetsToContext A p R O T
  have hPO : (prepare (Q R)).Refines O :=
    (framePolyBase_refines prepare (Q R) K).trans (D.plan base).refines
  apply Classical.choice
  obtain ⟨I, hprofile, hspace, hcontextBounds, hgeometry, hforward, hrate,
      hcontextGrowth, histories, hhist⟩ :=
    D.uniform_forward_anchors.subspace_produce d M base Tctx hconstraint
  obtain ⟨hRO, E, hbounds, hlifts, hgrowth⟩ :=
    framePolySeededCommonFamily_exists D Src prepare refines W L
      A index hindex p Q g hQ hrule R O hPO ⟨base, rfl⟩ ℕ I.family I.evaluation
      histories (fun q => (hhist q).1) (fun q => (hhist q).2.1)
      (fun q => (hhist q).2.2.1)
  exact ⟨
    { tests := I
      profile := Classical.choice hprofile
      subspace := hspace
      contextBounds := Classical.choice hcontextBounds
      geometry := Classical.choice hgeometry
      forward := hforward
      rate := hrate
      contextGrowth := hcontextGrowth
      histories := histories
      correspondence := hhist
      refines := hRO
      evaluation := E
      bounds := Classical.choice hbounds
      lifts := hlifts
      growth := hgrowth }⟩

/-- Retype one common context family as polynomial independent anchor tests.
The bounds, geometry, subspace profile and request growth all use the same
selected family and polynomial evaluation; no further production is chosen.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–127,245–313. -/
def framePolyCommonTests {C : PacketCore Tag F n b} (D : PacketData C)
    (A : PacketTuple C s) (p : PacketPolynomial s)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (Q : PacketRequest m n k b → PacketRequest m n k b)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (K : PacketRequest m n k b)
    (T : PacketTargets (framePolyCore A p) (framePolyPlan A p D prepare refines Q hQ K).working)
    (g : PacketRequest m n k b → ℝ) {d : ℕ} (M : Fin d → Fin n → ℝ)
    (S : let R := (framePolyControlPlan A p D K).working
      let base := framePolyBase prepare (Q R) K
      let O := (D.plan base).working
      FramePolyCommonFamily D A p base R (framePolyTargetsToContext A p R O T) g M) :
    { I : IndependentAnchorTests T (framePolyPlan A p D prepare refines Q hQ K).comparisons //
      Nonempty (OrdinaryAnchorProfileData I) ∧
      (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧
      Nonempty (UniformAnchorGeometry I) ∧
      I.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog i u ≤
          D.uniform_forward_anchors.rateConstant * (I.family.test q).path.rate i u) ∧
      ∀ J : PacketRequest m n k b, J.GrowthExtension K →
        PacketLabelGrowth I.family I.evaluation J (g J) } := by
  let href := PacketRequest.frameOverlay_refines_right S.refines
  let I : IndependentAnchorTests T (framePolyPlan A p D prepare refines Q hQ K).comparisons :=
    S.tests.ofEvaluation href rfl rfl rfl rfl S.evaluation
      (fun q sign => S.lifts q sign T.firstBand)
      ⟨S.bounds.threshold, S.bounds.threshold_expressions, S.bounds.coverage⟩
  refine ⟨I, ?_, S.subspace, ⟨S.bounds⟩, ?_, S.forward.weaken href rfl, ?_, ?_⟩
  · exact ordinaryAnchorProfileData_transport S.tests I S.profile rfl rfl
      (fun q _ _ _ hz => (S.tests.family.test q).weaken_domain_subset href hz)
      (fun _ => le_rfl) (fun _ => rfl)
      (fun _ => le_rfl) S.profile.values
  · exact ⟨S.geometry.ofEvaluation href rfl rfl rfl rfl S.evaluation
      (fun q sign => S.lifts q sign T.firstBand)
      ⟨S.bounds.threshold, S.bounds.threshold_expressions, S.bounds.coverage⟩ rfl⟩
  · intro q j u hu
    exact S.rate q j u (((S.tests.family.test q).commonStart_le_weakenCut href).trans_lt hu)
  · intro J hJ
    exact S.growth J (hJ.refines.trans (framePolyPlan A p D prepare refines Q hQ K).refines)

end Hilbert16.FramePolynomial
