import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CloseColumns
import Hilbert16.CleanRoom.Calculus.PatchedDetermination
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.ProvisionalBands
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.SolvedFirstBand
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.FlagContours.Slice
/-! # The horizontal phase of the solved determinations on a band region

A bound of the horizontal phase of the solved determinations at the far upward points of the usable bands of a test
holds on a region of heights whose upward points are usable: below the real ray the first band of one sign is the
first band of the other sign above it, with the same marks and so the same solved determination near the point, and on
the real ray the phase is the limit of the phase at the points above.
Source: `02-flags.tex:352–364,401–407,581–634`; `03-separation.tex:276–277`; `04-calculus.tex:905–922`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open Hilbert16.FlagContours (atHeight_re signedHeight_atHeight atHeight_signedHeight)
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- The horizontal phase of the solved determinations on a region of heights, from the bound at the far upward usable
points. Source: `02-flags.tex:352–364,401–407,581–634`; `03-separation.tex:276–277`; `04-calculus.tex:905–922`. -/
theorem horizontal_on_region {Q : PacketRequest m n k b} (T : PacketTest F n b Q) {low high : Bool → Fin m → ℝ → ℝ}
    {start s : ℝ} (lowCont : ∀ sign j, Continuous (low sign j)) (highCont : ∀ sign j, Continuous (high sign j))
    (startLe : s ≤ start)
    (positive : ∀ sign j z, z ∈ heightRegion (low sign j) (high sign j) start sign → 0 ≤ T.path.referenceLog j z.re)
    (inSolved : ∀ sign j z, z ∈ heightRegion (low sign j) (high sign j) start sign →
      z ∈ (solvedDetermination G T sign j).domain)
    (posUsable : ∀ sign j z, z ∈ heightRegion (low sign j) (high sign j) start sign → 0 < signedHeight sign z →
      z ∈ usablePacketBand T sign j)
    (negFlip : ∀ sign j z, z ∈ heightRegion (low sign j) (high sign j) start sign → signedHeight sign z < 0 →
      j = S.context.firstBand ∧ z ∈ usablePacketBand T (!sign) j ∧ z ∈ (solvedDetermination G T sign j).domain ∧
        ∀ s₁ s₃ : Bool, G.old T.path.freeLog s₁ S.context.firstBand = G.old T.path.freeLog s₃ S.context.firstBand)
    (upDomain : ∀ sign j z, s < z.re → z ∈ usablePacketBand T sign j → 0 < signedHeight sign z →
      z ∈ (solvedDetermination G T sign j).domain)
    (horizontal : ∀ sign j, ∃ b' U : ℝ, ∀ z : ℂ, s < z.re → z ∈ usablePacketBand T sign j → 0 < signedHeight sign z →
      U < z.re → |fderiv ℝ (fun w => ((solvedDetermination G T sign j).logarithm j w).im) z 1| ≤
        Real.exp (b' * T.path.referenceLog j z.re)) :
    ∀ sign j, ∃ b' U : ℝ, ∀ z : ℂ, z ∈ heightRegion (low sign j) (high sign j) start sign → U < z.re →
      |fderiv ℝ (fun w => ((solvedDetermination G T sign j).logarithm j w).im) z 1| ≤
        Real.exp (b' * T.path.referenceLog j z.re) := by
  intro sign j
  obtain ⟨b₁, U₁, h₁⟩ := horizontal sign j
  obtain ⟨b₂, U₂, h₂⟩ := horizontal (!sign) j
  refine ⟨max b₁ b₂, max U₁ U₂, fun z hz far => ?_⟩
  have f0 := positive sign j z hz
  have mono₁ : Real.exp (b₁ * T.path.referenceLog j z.re) ≤ Real.exp (max b₁ b₂ * T.path.referenceLog j z.re) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) f0)
  have mono₂ : Real.exp (b₂ * T.path.referenceLog j z.re) ≤ Real.exp (max b₁ b₂ * T.path.referenceLog j z.re) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) f0)
  have late : s < z.re := lt_of_le_of_lt startLe hz.1
  rcases lt_trichotomy (signedHeight sign z) 0 with neg | zero | pos
  · obtain ⟨j0, usable', inDom, marks⟩ := negFlip sign j z hz neg
    subst j0
    have flipHeight : signedHeight (!sign) z = -signedHeight sign z := by
      cases sign <;> simp [signedHeight, lateralSign]
    have up' : 0 < signedHeight (!sign) z := by rw [flipHeight]; linarith
    have dom' := upDomain (!sign) _ z late usable' up'
    have bgs : ∀ l, (fun w => (solvedDetermination G T sign S.context.firstBand).background w l) =ᶠ[𝓝 z]
        fun w => (solvedDetermination G T (!sign) S.context.firstBand).background w l := fun l =>
      G.solvedFirstBand_eventually T l (marks sign (!sign)) inDom dom'
    have logs : (fun w => ((solvedDetermination G T sign S.context.firstBand).logarithm S.context.firstBand w).im)
        =ᶠ[𝓝 z] fun w => ((solvedDetermination G T (!sign) S.context.firstBand).logarithm S.context.firstBand w).im := by
      filter_upwards [(solvedDetermination G T sign S.context.firstBand).domain_open.mem_nhds inDom,
        (solvedDetermination G T (!sign) S.context.firstBand).domain_open.mem_nhds dom',
        Filter.eventually_all.mpr bgs] with w h₁' h₂' h₃
      rw [logarithm_eq_of_background h₁' h₂' rfl (fun i _ => h₃ i) S.context.firstBand le_rfl]
    rw [logs.fderiv_eq]
    exact (h₂ z late usable' up' (lt_of_le_of_lt (le_max_right _ _) far)).trans mono₂
  · -- on the real ray: the limit of the points above
    have region := heightRegion_open (lowCont sign j) (highCont sign j) start sign
    have inDom := inSolved sign j z hz
    let D := solvedDetermination G T sign j
    have smooth : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => (D.logarithm j w).im) z :=
      Complex.imCLM.contDiff.contDiffAt.comp z
        ((D.logarithm_smooth j).contDiffAt (D.domain_open.mem_nhds inDom))
    have cont : ContinuousAt (fun w => fderiv ℝ (fun w => (D.logarithm j w).im) w 1) z :=
      ((smooth.fderiv_right (m := 0) (by simp)).continuousAt).clm_apply continuousAt_const
    have path : Tendsto (fun t : ℝ => atHeight sign z.re t) (𝓝[>] 0) (𝓝 z) := by
      have c : Continuous fun t : ℝ => atHeight sign z.re t := by
        unfold atHeight
        fun_prop
      have e : atHeight sign z.re 0 = z := by
        have h := atHeight_signedHeight sign z
        rw [zero] at h
        exact h
      have t := c.tendsto 0
      rw [e] at t
      exact t.mono_left nhdsWithin_le_nhds
    have limit := (continuous_abs.tendsto _).comp (cont.tendsto.comp path)
    refine le_of_tendsto limit ?_
    have inRegion : ∀ᶠ t in 𝓝[>] (0 : ℝ), atHeight sign z.re t ∈ heightRegion (low sign j) (high sign j) start sign :=
      path.eventually (region.mem_nhds hz)
    filter_upwards [inRegion, self_mem_nhdsWithin] with t ht tpos
    have up : 0 < signedHeight sign (atHeight sign z.re t) := by
      rw [signedHeight_atHeight]
      exact tpos
    have re : (atHeight sign z.re t).re = z.re := atHeight_re sign z.re t
    have h := h₁ (atHeight sign z.re t) (by rw [re]; exact late) (posUsable sign j _ ht up) up
      (by rw [re]; exact lt_of_le_of_lt (le_max_left _ _) far)
    rw [re] at h
    exact h.trans mono₁
  · exact (h₁ z late (posUsable sign j z hz pos) pos (lt_of_le_of_lt (le_max_left _ _) far)).trans mono₁

#print axioms SheetGraph.horizontal_on_region

end SheetGraph

end Hilbert16.CleanRoom
