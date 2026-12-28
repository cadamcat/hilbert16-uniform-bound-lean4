import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Tools.PassivePolynomialTerminal
import Hilbert16.CleanRoom.Tools.ProjectedRetestChart
import Hilbert16.CleanRoom.Tools.RetestChart
import Hilbert16.CleanRoom.Tools.RetestChartBackgrounds
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The test of a rebuilt recipe on its common slice -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField (FlagLift F) F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b}
  {S : FlagSaturation (packetOrdinaryFlag P.core A)} {free : Fin k ↪o Fin S.freeCount}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {K : PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit}

/-- A rebuilt recipe on the projected chart gives a test at the very
anchor regime used for the rebuild.
Source: `04-calculus.tex:1107–1136`. -/
theorem test_of_canonical_rebuild_on_slice
    (e : Joint.Presented (FlagLift F) C)
    (identity : FieldFlagIdentity P C) (oldFrame : RootFrame C P.core)
    (positive : P.Positive) (eligible : FloorPlan.eligible S free)
    (maps : MapsTo (project S free) D.domain P.core.realDomain)
    (newFrame : RootFrame D K) (inside : K.realDomain ⊆ D.domain)
    (newSlice : slice S free K.freeDomain)
    (reads : ∀ x ∈ K.realDomain, K.realScaleFunction x = D.scale x ∧
      K.realBackgroundFunction x = D.background (packetOrdinaryInput x))
    (backgrounds : ∀ t i, D.background t (S.oldNode i) = C.background (ordinary S t) i)
    (added : ∀ i, i ∉ range S.oldNode → i ∉ range S.signature.freeNode →
      ∀ t ∈ D.ordinaryDomain, ∀ y ∈ S.flag.chart,
        (fun j => y (Fin.castAdd S.scaleCount j)) = t →
        S.flag.backgroundValue i y = D.background t i)
    (N : ℕ) (refs : ∀ q, D.reference q = point S (q + N))
    (scales : ∀ q, D.flag.scale q = S.flag.sequence.scale (q + N))
    (terminal : Terminal S P.core.toPacketAtlas K.toPacketAtlas)
    (real : ∀ x ∈ K.realDomain, K.realFunction x = (P.value (project S free x) : ℂ))
    (rebuilt : ∃ (M : ℕ) (B : PacketRegimeWitness K),
      (∀ q, B.point q = D.reference (q + M)) ∧
      Joint.Rebuilt (P := P) (A := A) rfl e S free (fun _ _ => none) B) :
    Joint.Test (P := P) (A := A) rfl e S free (fun _ _ => none) K := by
  obtain ⟨base, anchors⟩ := retest_chart_projection S free eligible
  obtain ⟨M, B, atRef, rebuild⟩ := rebuilt
  have keptScale := retest_projected_scales eligible D (maps.mono_right identity.domain) backgrounds
  have atPoint (q : ℕ) : B.point q = point S (q + (M + N)) := by
    rw [atRef, refs, Nat.add_assoc]
  refine ⟨eligible.1, base, ?_, ⟨terminal, added_of_chart_frame newFrame added
    (fun x hx => (reads x hx).2)⟩, terminal_background_of_frames oldFrame newFrame base backgrounds,
    terminal.positive_of_old base positive, newSlice, M + N, B, atPoint, ?_,
    fun q => (congrArg (project S free) (atPoint q)).trans (anchors _), rebuild⟩
  · intro x hx
    have oldRoom := maps (inside hx)
    obtain ⟨_, _, _, _, _, oldMarks⟩ := oldFrame
    refine ⟨oldRoom, (eq_of_heq (oldMarks _ oldRoom)).symm, real x hx, fun i => ⟨?_, ?_⟩⟩
    · rw [(reads x hx).1, keptScale x (inside hx) i, identity.scales _ oldRoom]
    · have oldBackground :=
        (P.core.realBackground_identity _ oldRoom i).symm.trans (identity.backgrounds _ oldRoom i)
      have projection : (fun j : Fin n => project S free x (Fin.castAdd k j)) =
          ordinary S (packetOrdinaryInput (n := S.ordinaryCount) (k := S.freeCount) x) := by
        funext j
        unfold project
        exact Fin.append_left _ _ j
      rw [(reads x hx).2, backgrounds, ← projection]
      simpa only [Complex.ofReal_re] using (congrArg Complex.re oldBackground).symm
  · intro q
    calc
      B.flag.scale q = K.realScaleFunction (B.point q) := funext fun i =>
        (B.flag_scale q i).trans (K.realScale_identity _ (B.admissible q) i).symm
      _ = D.scale (B.point q) := (reads _ (B.admissible q)).1
      _ = D.flag.scale (q + M) := by rw [atRef, D.reference_scale]
      _ = S.flag.sequence.scale (q + (M + N)) := by
        simpa only [Nat.add_assoc] using scales (q + M)

#print axioms test_of_canonical_rebuild_on_slice

end Hilbert16.CleanRoom.Refinement
