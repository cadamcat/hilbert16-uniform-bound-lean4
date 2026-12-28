import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalFlagSeed
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.FrameCore
import Hilbert16.CleanRoom.Calculus.InitialSlowBackgrounds
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.RootChartServed
import Hilbert16.CleanRoom.Calculus.RootMarkReads
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.FlagPaths.ConstructionDefs
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.Rules
import Hilbert16.OneRateLayers.PathSupply.Pending.FlagLogReal
import Hilbert16.TerminalModels.RealFactorCharts
/-! # The wide frame of the initial chart

The backgrounds of the initial chart are functions of the ordinary input, and its logarithms at the principal
determination are the triangular logarithms of the free inputs. They are real at all positive free inputs, so the
frame is served over a whole far region, whatever the free room of the initial scalar is.
Source: `02-flags.tex:25–71,305–336`; `04-calculus.tex:46–77,141–158,663–694`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply Hilbert16.TerminalModels
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : RealFlagCoordinates F n b} {C₀ : PacketCore T₀ F n₀ b₀}

/-- A positive real input is in the domain of the principal logarithms. -/
theorem positive_mem_flagLogDomain (E : FlagChartExtension C) {x : Space (n + k)}
    (ordinary : (fun j => x (Fin.castAdd k j)) ∈ ball b E.radius) (positive : ∀ l, 0 < x (Fin.natAdd n l)) :
    (fun j => (x j : ℂ)) ∈ flagLogDomain E none :=
  ⟨fun l => Complex.ofReal_mem_slitPlane.mpr (positive l), E.ball_domain _ ordinary⟩

/-- The principal logarithms are real at positive real inputs. Source: `02-flags.tex:33–49`. -/
theorem flagLogarithms_im (E : FlagChartExtension C) {x : Space (n + k)}
    (ordinary : (fun j => x (Fin.castAdd k j)) ∈ ball b E.radius) (positive : ∀ l, 0 < x (Fin.natAdd n l)) (i : Fin m) :
    (flagLogarithms E none (fun j => (x j : ℂ)) i).im = 0 := by
  have back : E.background (complexOrdinaryPart (fun j => (x j : ℂ))) =
      fun l => (C.background (fun j => x (Fin.castAdd k j)) l : ℂ) :=
    funext fun l => E.real_agreement _ ordinary l
  have free : flagFreeLog (F := F) (n := n) none (fun j => (x j : ℂ)) =
      fun l => (Real.log (x (Fin.natAdd n l)) : ℂ) :=
    funext fun l => (Complex.ofReal_log (positive l).le).symm
  unfold flagLogarithms
  rw [back, free]
  exact flagLogVector_im_eq_zero F _ _ i

/-- The real values of the initial frame over a ball and the first far region.
Source: `02-flags.tex:33–71`; `04-calculus.tex:141–158`. -/
def rootFrameRoom (E : FlagChartExtension C) (reg : FlagChartRegular E) (K : PacketCore (FlagLift F) F n b)
    (logs : K.logarithm = fun (_ : Bool) (_ : Fin m) i => flagFrameLogarithm E reg i)
    (atlas : K.backgroundAtlas = flagFrameBackgroundAtlas E reg) :
    FrameRoom K (ball b (E.radius / 2)) (farFree F 0) where
  open_ordinary := isOpen_ball
  contains := mem_ball_self (half_pos E.radius_positive)
  open_free := isOpen_farFree F 0
  tag := fun _ => none
  fixed := fun _ _ => Eventually.of_forall fun _ => rfl
  logs := fun x i => (flagLogarithms E none (fun j => (x j : ℂ)) i).re
  logs_analytic := fun x hx => analyticAt_pi_iff.mpr fun i => by
    have inside := positive_mem_flagLogDomain E (ball_subset_ball (by linarith [E.radius_positive]) hx.1) hx.2.1
    have outer := ((reg.log_analytic none i _ inside).restrictScalars (𝕜 := ℝ))
    exact (Complex.reCLM.analyticAt _).comp (outer.comp_of_eq ((complexifyLinear (n + k)).analyticAt x) rfl)
  logarithm := fun x hx i => by
    have ordinary := ball_subset_ball (show E.radius / 2 ≤ E.radius by linarith [E.radius_positive]) hx.1
    rw [logs]
    refine ⟨⟨none, positive_mem_flagLogDomain E ordinary hx.2.1, rfl⟩, ?_⟩
    change flagLogarithms E none (fun j => (x j : ℂ)) i = _
    exact Complex.ext rfl ((flagLogarithms_im E ordinary hx.2.1 i).trans (Complex.ofReal_im _).symm)
  backs := fun x => C.background fun j => x (Fin.castAdd k j)
  backs_analytic := fun x hx => by
    have inside := E.ball_inside (ball_subset_closedBall
      (ball_subset_ball (show E.radius / 2 ≤ E.radius by linarith [E.radius_positive]) hx.1))
    have project : AnalyticAt ℝ (fun y : Space (n + k) => fun j : Fin n => y (Fin.castAdd k j)) x :=
      analyticAt_pi_iff.mpr fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + k) => ℝ)
        (Fin.castAdd k j)).analyticAt x
    exact (C.background_analytic _ inside).comp_of_eq project rfl
  background := fun x hx i => by
    have ordinary := ball_subset_ball (show E.radius / 2 ≤ E.radius by linarith [E.radius_positive]) hx.1
    rw [K.background_raw_identity, atlas]
    refine ⟨⟨none, E.ball_domain _ ordinary, rfl⟩, ?_⟩
    change (if (0 : Space K.firstBand.castSucc.val) = 0 then
      E.background (complexOrdinaryPart (fun j => (x j : ℂ))) i else 0) = _
    rw [if_pos rfl]
    exact E.real_agreement _ ordinary i
  bound := ⟨C.backgroundBound, C.backgroundBound_positive, fun x hx i => by
    have inside := E.ball_inside (ball_subset_closedBall
      (ball_subset_ball (show E.radius / 2 ≤ E.radius by linarith [E.radius_positive]) hx.1))
    exact (norm_le_pi_norm _ i).trans (C.background_bounded _ inside)⟩

/-- The frame of the initial chart has a served chart with one neighbourhood for all finite requests, and retains the root-frame identity,
mark, order and power needed to serve its bounded windows.
Source: `02-flags.tex:25–71,305–336`; `03-separation.tex:91–112`; `04-calculus.tex:34–39,46–77,141–158,223–241,660–694`. -/
theorem RootFrame.roomService_frame {K : PacketCore Tag F n b} (h : RootFrame C K)
    (anchors : PacketRegimeWitness C₀) :
    ∃ (V : ServedChart K) (near : Set (ComplexSpace n)), JointGrowth.RoomService V near ∧
      JointGrowth.OneCeilingRooms V near ∧ RootFrame C V.chart ∧
      HEq V.mark (RootFrame.rootMark F) ∧ V.order = 7 ∧ V.power = 4 ∧
      ((∀ sign α t t' y, JointGrowth.SameGermAt (K.raw sign α) t t' y) →
        ∀ chart : FamilyCarrier K, JointGrowth.ReadsAtMarks chart V.mark K) := by
  have tag := h.1
  subst tag
  have reads := h.readsAtMarks
  obtain ⟨_, E, reg, logs, atlas, real⟩ := h
  let R := rootFrameRoom E reg K (eq_of_heq logs) (eq_of_heq atlas)
  have frame : RootFrame C (frameCore K R) := ⟨rfl, E, reg, logs, atlas, fun _ _ => HEq.rfl⟩
  obtain ⟨near, opened, contains, rooms⟩ := frame.served_inOneRoomAtPowers anchors
  obtain ⟨near₁, first, slow⟩ := frame.slowBackgrounds_inOneRoom
  let V : ServedChart K := {
    chart := frameCore K R
    background := rfl
    logarithm := rfl
    lift := fun x hx => (eq_of_heq (real x hx)).symm
    level := 0
    level_nonneg := le_rfl
    region := subset_rfl
    slow := frame.slowBackgrounds
    served := frame.chartFrameServed anchors
    mark := RootFrame.rootMark F
    order := 7
    power := 4
    room := by norm_num
    serves_at_power p low high := OrderCeilings.of_ceiling (fun _ => 1) (fun _ => one_pos) fun W _ => by
      obtain ⟨_, serves⟩ := rooms
      exact (serves p low.le high W).servesFrameAt opened contains
    first_mark := fun _ _ _ _ => if_pos (frameCore K R).firstBand_zero }
  have one : JointGrowth.OneCeilingRooms V near := by
    obtain ⟨_, serve⟩ := rooms
    exact .of_all (fun T => 9 + 2 * T) fun T p low high W jet taylor => (serve p low.le high W).moreJets (by omega)
  exact ⟨V, _, .of_parts (V := V) first slow opened contains one.serviceRooms, one.mono inter_subset_right,
    frame, HEq.rfl, rfl, rfl, fun raws chart => reads chart raws⟩

/-- The frame of the initial chart has a served chart with one neighbourhood for all finite requests, whose rooms are
served at all angles and so below the one ceiling one (`OneCeilingRooms`). When its own raw functions do not depend on
the mark, it is read at the marks of the free paths.
Source: `02-flags.tex:25–71,305–336`; `03-separation.tex:91–112`; `04-calculus.tex:34–39,46–77,141–158,223–241,660–694`. -/
theorem RootFrame.roomService_oneCeiling {K : PacketCore Tag F n b} (h : RootFrame C K)
    (anchors : PacketRegimeWitness C₀) :
    ∃ (V : ServedChart K) (near : Set (ComplexSpace n)), JointGrowth.RoomService V near ∧
      JointGrowth.OneCeilingRooms V near ∧
      ((∀ sign α t t' y, JointGrowth.SameGermAt (K.raw sign α) t t' y) →
        ∀ chart : FamilyCarrier K, JointGrowth.ReadsAtMarks chart V.mark K) := by
  obtain ⟨V, near, service, one, _, _, _, _, reads⟩ := h.roomService_frame anchors
  exact ⟨V, near, service, one, reads⟩

/-- The frame of the initial chart has a served chart with one neighbourhood for all finite requests. When its own raw
functions do not depend on the mark, it is read at the marks of the free paths.
Source: `02-flags.tex:25–71,305–336`; `03-separation.tex:91–112`; `04-calculus.tex:46–77,141–158,223–241,663–694`. -/
theorem RootFrame.roomService {K : PacketCore Tag F n b} (h : RootFrame C K) (anchors : PacketRegimeWitness C₀) :
    ∃ (V : ServedChart K) (near : Set (ComplexSpace n)), JointGrowth.RoomService V near ∧
      ((∀ sign α t t' y, JointGrowth.SameGermAt (K.raw sign α) t t' y) →
        ∀ chart : FamilyCarrier K, JointGrowth.ReadsAtMarks chart V.mark K) := by
  obtain ⟨V, near, service, -, reads⟩ := h.roomService_oneCeiling anchors
  exact ⟨V, near, service, reads⟩

/-- The frame of the initial chart is wide. Source: `02-flags.tex:25–71,305–336`; `04-calculus.tex:46–77,141–158,663–694`. -/
theorem RootFrame.wideFrame {K : PacketCore Tag F n b} (h : RootFrame C K) (anchors : PacketRegimeWitness C₀) :
    WideFrame K := by
  obtain ⟨V, _, _⟩ := h.roomService anchors
  exact ⟨V.toWideChart⟩

#print axioms rootFrameRoom
#print axioms RootFrame.roomService_frame
#print axioms RootFrame.roomService_oneCeiling
#print axioms RootFrame.roomService
#print axioms RootFrame.wideFrame

end Hilbert16.CleanRoom
