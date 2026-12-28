import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalFlagSeed
import Hilbert16.CleanRoom.Calculus.ThinnerRooms
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.FlagContours.PhaseRoot
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryChartCut
/-! # The initial chart on a native contour, read at the lift of the free logarithm

A contour on the native determination of the chart becomes a packet test after the two laterals are
cut. The determination, the good contours, the side parameters and the common start are kept, and the
chart is evaluated at the lift which the free logarithm alone determines.
Source: `02-flags.tex:581–619,659–697`; `03-separation.tex:114–120`; `04-calculus.tex:93–122,223–241,751–812`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- The extension of the initial chart evaluates the chart canonically, and its complex background
has the values of the real background function on the real domain.
Source: `04-calculus.tex:93–122,141–173`. -/
theorem RootFrame.canonicalFrame {K : PacketCore (FlagLift F) F n b} (h : RootFrame C K) :
    ∃ E : FlagChartExtension C, RootFrame.SuppliesCanonically K E ∧
      ∀ x ∈ K.realDomain, ∀ i,
        ((K.realBackgroundFunction x i : ℝ) : ℂ) = E.background (fun j => (x (Fin.castAdd k j) : ℂ)) i := by
  obtain ⟨_, E, reg, logs, atlas, mark⟩ := h
  refine ⟨E, ?_, ?_⟩
  · intro W t rules rooms inside hlog
    obtain ⟨e, lift⟩ := RootFrame.canonicalSeed K reg (eq_of_heq logs) (eq_of_heq atlas) t rules rooms inside hlog
    refine ⟨e, lift, ?_⟩
    intro sign x hx
    rw [lift, eq_of_heq (mark x hx)]
    simp [RootFrame.rootMark, K.firstBand_zero]
  · intro x hx i
    have formula : K.background true K.firstBand i = flagFrameBackgroundRaw E reg i ⟨K.firstBand.castSucc, 0⟩ := by
      rw [K.background_raw_identity, eq_of_heq atlas]
      rfl
    rw [← K.realBackground_identity x hx i]
    have read : ∀ r : RepresentativeAt (K.background true K.firstBand i) (K.realLift x) (fun j => (x j : ℂ)),
        r.value = E.background (fun j => (x (Fin.castAdd k j) : ℂ)) i := by
      rw [formula]
      intro r
      change (if (0 : Space K.firstBand.castSucc.val) = 0 then
        E.background (complexOrdinaryPart (fun j => (x j : ℂ))) i else 0) = _
      rw [ite_eq_left rfl]
      rfl
    exact read _

variable {R : PacketRequest m n k b}

/-- A native contour becomes a test of the request with the canonical evaluation of the chart.
Source: `02-flags.tex:581–619,659–697`; `04-calculus.tex:93–122,223–241,751–812`. -/
theorem canonicalNativeChartTest (E : FlagChartExtension C)
    (core : PacketCore (FlagLift F) F n b) (supplies : RootFrame.SuppliesCanonically core E)
    (P : FreePath F) (D : BandDetermination P) (G : AngularGeometry P)
    (O : OrdinaryTest n b R.jetOrder) (rules : FollowsFreeRules P)
    (determination : G.determination = fun _ _ => D)
    (hdom : D.domain ⊆ O.domain)
    (fit : MapsTo O.value O.domain (E.domain ∩ R.ordinary.larger))
    (bg : ∀ z ∈ D.domain, D.background z = E.background (O.value z))
    (hlog : ∀ sign j z, z ∈ (G.room sign j).domain → ChartLogRegion P j z)
    (afterTune : P.anchor ≤ G.commonStart + R.backstep) (afterOrdinary : O.start ≤ G.commonStart)
    (order : R.jetOrder + R.taylorOrder ≤ G.jetOrder) (side : R.minimumSideWeight ≤ G.sideWeight)
    (ceiling : ∀ j, G.epsilon j ≤ R.maximumJoinEpsilon j)
    (buffer : G.sidePower + 2 ≤ G.bufferPower) :
    ∃ G' : AngularGeometry P, G'.determination = (fun _ _ => D) ∧
      G'.commonStart = G.commonStart ∧ G'.sideWeight = G.sideWeight ∧
      G'.sidePower = G.sidePower ∧ G'.epsilon = G.epsilon ∧
      G'.constant = G.constant ∧ G'.error = G.error ∧
      G'.polylogPower = G.polylogPower ∧ G'.bufferPower = max G.bufferPower 6 ∧
      (∀ sign j, (G'.room sign j).domain ⊆ (G.room sign j).domain) ∧
      (∀ sign (j : Fin m), j.val = 0 → ∀ u, G.commonStart < u →
        (G'.room sign j).lower u = max ((G.room sign j).lower u) (-(1 / P.rate j u))) ∧
      ∃ (T : PacketTest F n b R) (path : T.path = P) (evaluation : PacketFlagEvaluation core T),
        HEq T.geometry G' ∧ T.ordinary = O ∧ T.workingAnchor = G.commonStart + R.backstep ∧
        ChartTestRooms E T ∧ evaluation.lift = RootFrame.rootMark F P.freeLog ∧
        ∀ sign, ∀ x ∈ core.realDomain, evaluation.lift sign core.firstBand = core.realLift x := by
  -- the first rooms are cut at the reciprocal of the rate
  let speed (u : ℝ) : ℝ := max (P.rate core.firstBand u) (1 / G.constant)
  have fast (u : ℝ) : 0 < speed u := (div_pos one_pos G.constant_positive).trans_le (le_max_right _ _)
  obtain ⟨G', thin⟩ := exists_thinnerRooms G (power := max G.bufferPower 6) (le_max_left _ _)
    (edge := fun u => -(1 / speed u))
    (continuous_const.div ((Hilbert16.FlagContours.rate_continuous P core.firstBand).max continuous_const)
      fun u => (fast u).ne').neg fun u _ => neg_lt_zero.mpr (div_pos one_pos (fast u))
  have lowest (sign : Bool) (j : Fin m) (zero : j.val = 0) (u : ℝ) (late : G.commonStart < u) :
      (G'.room sign j).lower u = max ((G.room sign j).lower u) (-(1 / P.rate j u)) := by
    obtain rfl : j = core.firstBand := Fin.ext (zero.trans core.firstBand_zero.symm)
    have began : (G.room sign core.firstBand).start < u := by rw [G.common_start]; exact late
    have log := G.reference_positive sign core.firstBand core.firstBand u began
    have rate := (G.real_rate_bounds sign core.firstBand core.firstBand u began).1
    have same : speed u = P.rate core.firstBand u :=
      max_eq_left ((div_lt_div_of_pos_right log G.constant_positive).le.trans rate)
    rw [thin.first sign core.firstBand zero u, same]
  have calcStart : G'.commonStart = G.commonStart + R.backstep - R.backstep := by
    rw [thin.start, add_sub_cancel_right]
  have into (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (G'.room sign j).domain) : z ∈ D.domain := by
    have inside := G'.domain_inside sign j hz
    rwa [thin.determination, determination] at inside
  let T : PacketTest F n b R := {
    path := P
    ordinary := O
    workingAnchor := G.commonStart + R.backstep
    working_anchor_after_tuning := afterTune
    geometry := G'
    geometry_order := thin.jetOrder.symm ▸ order
    side_weight_guard := thin.sideWeight.symm ▸ side
    join_epsilon_guard := fun j => by rw [thin.epsilon]; exact ceiling j
    full_ordinary_range := fun sign j z hz _ =>
      ⟨hdom (into sign j z hz), (fit (hdom (into sign j z hz))).2⟩
    backstep_room := by rw [add_sub_cancel_right]; exact afterOrdinary
    path_backstep := calcStart ▸ G'.path_start
    geometry_backstep := calcStart }
  have rooms : ChartTestRooms E T := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign j z hz l
      change (G'.determination sign j).background z l = E.background (O.value z) l
      rw [thin.determination, determination]
      exact congrFun (bg z (into sign j z hz)) l
    · intro sign j u past
      exact thin.outer sign j u ((G'.common_start sign j).ge.trans_lt past)
    · change G'.sidePower + 2 ≤ G'.bufferPower
      rw [thin.sidePower, thin.bufferPower]
      exact buffer.trans (by exact_mod_cast (le_max_left G.bufferPower 6))
    · intro sign j root u past
      change _ ≤ (G'.room sign j).lower u
      rw [lowest sign j root u (thin.start.symm.trans_lt ((G'.common_start sign j).ge.trans_lt past))]
      exact le_max_right _ _
  have chart (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (T.geometry.room sign j).domain) :
      T.ordinary.value z ∈ E.domain := (fit (hdom (into sign j z hz))).1
  have logs (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (T.geometry.room sign j).domain) :
      ChartLogRegion T.path j z := hlog sign j z (thin.domains sign j hz)
  obtain ⟨evaluation, lift, mark⟩ := supplies R T rules rooms chart logs
  exact ⟨G', thin.determination.trans determination, thin.start, thin.sideWeight, thin.sidePower, thin.epsilon,
    thin.constant, thin.error, thin.polylogPower, thin.bufferPower, thin.domains, lowest, T, rfl, evaluation, HEq.rfl, rfl, rfl, rooms, lift, mark⟩

#print axioms RootFrame.canonicalFrame
#print axioms canonicalNativeChartTest

end Hilbert16.CleanRoom
