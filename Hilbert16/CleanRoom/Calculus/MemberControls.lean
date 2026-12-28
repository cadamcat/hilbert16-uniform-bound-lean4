import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ColumnContours
import Hilbert16.CleanRoom.Calculus.CurvePath
import Hilbert16.CleanRoom.Calculus.ProvisionalGeometry
import Hilbert16.CleanRoom.Calculus.ProvisionalMember
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.SolvedBands
import Hilbert16.CleanRoom.Calculus.SolvedControls
import Hilbert16.CleanRoom.Calculus.SolvedFirstBand
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.PackageProofs.TerminalIsolation.CoupledOpenDomain
/-! # Controlled backgrounds of a geometry of solved determinations

A geometry whose backgrounds are the solved backgrounds of a provisional member, with rooms in the close-band
regions, has controlled backgrounds on its rooms: the vertical jets of the solved backgrounds follow the Taylor
polynomial of the real background at the far upward points of the usable bands, and below the real ray of the first
band they are those of the other sign.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–77,927–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- The backgrounds of a geometry of the solved determinations of a provisional member, on rooms in the close-band
regions, are controlled backgrounds with the real background of the member as reference.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–77,927–1004`. -/
theorem member_controls {c : ContourSettings m} {R : PacketRequest m n k b} {old : FreePath F}
    {rules : FollowsFreeRules old} {O : OrdinaryTest n b R.jetOrder} {g : ℝ → Space m} {smooth : ContDiff ℝ ∞ g}
    {N : ℕ} {e M p₂ p₁ thin : ℝ} {error : VanishingModulus} {lower time : ℝ}
    (Pm : ProvisionalMember c R old rules O g smooth N e M p₂ p₁ thin error lower time)
    {region : Bool → Fin m → Set ℂ} {s₂ : ℝ} (late : ∀ sign j z, z ∈ region sign j → s₂ < z.re)
    {G' : AngularGeometry (curvePath old rules g smooth)}
    (background : ∀ sign j z l, (G'.determination sign j).background z l =
      (solvedDetermination G Pm.test sign j).background z l)
    (rooms : ∀ sign j, (G'.room sign j).domain ⊆ (solvedDetermination G Pm.test sign j).domain ∩ region sign j)
    (posUsable : ∀ sign j z, z ∈ region sign j → 0 < signedHeight sign z → z ∈ usablePacketBand Pm.test sign j)
    (negFlip : ∀ sign j z, z ∈ region sign j → signedHeight sign z < 0 →
      j = S.context.firstBand ∧ z ∈ usablePacketBand Pm.test (!sign) j ∧
        z ∈ (solvedDetermination G Pm.test sign j).domain ∧
        ∀ s₁ s₃ : Bool, G.old Pm.test.path.freeLog s₁ S.context.firstBand =
          G.old Pm.test.path.freeLog s₃ S.context.firstBand)
    {Nc T : ℕ} (order : Nc ≤ T) {C Mg : ℝ} (C0 : 0 ≤ C) (Mg0 : 0 ≤ Mg)
    (unit : ∀ sign j z, z ∈ (G'.room sign j).domain → |z.im| ≤ 1)
    (jets : ∀ t : ℝ, s₂ < t → ∀ l, ∀ a ≤ T + 1, ‖realJet a (fun t => (g t l : ℂ)) t‖ ≤ Mg)
    (upJets : ∀ sign j z, s₂ < z.re → z ∈ usablePacketBand Pm.test sign j → 0 < signedHeight sign z →
      z ∈ (solvedDetermination G Pm.test sign j).domain ∧
      ∀ l, ∀ p ≤ Nc, ‖realJet p (fun w : ℝ => (solvedDetermination G Pm.test sign j).background
          ((z.re : ℂ) + Complex.I * w) l) z.im - realJet p (realTaylor T (fun t => (g t l : ℂ)) z.re) z.im‖ ≤
        C * |z.im| ^ (T + 1 - p))
    (sign : Bool) (j : Fin m) (l : Fin m) :
    ∃ B : ControlledBackground Nc, B.domain = (G'.room sign j).domain ∧
      B.value = (fun z => (G'.determination sign j).background z l) ∧ B.reference = (fun t => (g t l : ℂ)) ∧
      B.constant = C + ((T - Nc : ℕ) : ℝ) * Mg + Mg + 1 := by
  have flipHeight (s : Bool) (z : ℂ) : signedHeight (!s) z = -signedHeight s z := by
    cases s <;> simp [signedHeight, lateralSign]
  have smoothG : ContDiff ℝ (⊤ : ℕ∞) (fun t => (g t l : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_pi.mp smooth l)
  have pointOf (x y : ℝ) : ((x : ℂ) + Complex.I * (y : ℂ)).re = x ∧ ((x : ℂ) + Complex.I * (y : ℂ)).im = y := by
    simp
  obtain ⟨B, dom, val, ref, const⟩ := exists_controlOfBounds (solvedDetermination G Pm.test sign j) l
    (Hilbert16.PackageProofs.TerminalIsolation.bandRoom_domain_isOpen (G'.room sign j))
    (fun z hz => (rooms sign j hz).1) (fun t => (g t l : ℂ)) smoothG order C0 Mg0
    (fun z hz => unit sign j z hz)
    (fun x ⟨y, hy⟩ a ha => jets x (by
      have h := late sign j _ (rooms sign j hy).2
      rwa [(pointOf x y).1] at h) l a ha)
    (fun x y hxy hy p hp => by
      set z : ℂ := (x : ℂ) + Complex.I * (y : ℂ) with hz
      have hre : z.re = x := (pointOf x y).1
      have him : z.im = y := (pointOf x y).2
      have inRegion := (rooms sign j hxy).2
      have zre : s₂ < z.re := late sign j z inRegion
      have nonzero : signedHeight sign z ≠ 0 := by
        intro h0
        have h := abs_signedHeight sign z
        rw [h0, abs_zero, him] at h
        exact hy (abs_eq_zero.mp h.symm)
      rcases lt_or_gt_of_ne nonzero with neg | pos
      · obtain ⟨j0, usable', inSign, sameMark⟩ := negFlip sign j z inRegion neg
        have upward' : 0 < signedHeight (!sign) z := by rw [flipHeight]; linarith
        obtain ⟨inFlip, close⟩ := upJets (!sign) j z zre usable' upward'
        have h := close l p hp
        subst j0
        have agree := G.solvedFirstBand_eventually Pm.test l (sameMark sign (!sign)) inSign inFlip
        have line : Tendsto (fun w : ℝ => (z.re : ℂ) + Complex.I * (w : ℂ)) (𝓝 z.im) (𝓝 z) := by
          have hc : Continuous fun w : ℝ => (z.re : ℂ) + Complex.I * (w : ℂ) :=
            continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
          have e := hc.tendsto z.im
          rwa [vertical_line_eq] at e
        have vertical : (fun w : ℝ => (solvedDetermination G Pm.test sign S.context.firstBand).background
              ((z.re : ℂ) + Complex.I * w) l) =ᶠ[𝓝 z.im]
            fun w : ℝ => (solvedDetermination G Pm.test (!sign) S.context.firstBand).background
              ((z.re : ℂ) + Complex.I * w) l := by
          filter_upwards [line.eventually agree] with w hw
          exact hw
        have same : realJet p (fun w : ℝ => (solvedDetermination G Pm.test sign S.context.firstBand).background
              ((z.re : ℂ) + Complex.I * w) l) z.im =
            realJet p (fun w : ℝ => (solvedDetermination G Pm.test (!sign) S.context.firstBand).background
              ((z.re : ℂ) + Complex.I * w) l) z.im := by
          simp only [realJet, ← iteratedDeriv_eq_iterate]
          exact vertical.iteratedDeriv_eq p
        rw [← same, hre, him] at h
        exact h
      · obtain ⟨-, close⟩ := upJets sign j z zre (posUsable sign j z inRegion pos) pos
        have h := close l p hp
        rw [hre, him] at h
        exact h)
  refine ⟨B, dom, ?_, ref, const⟩
  rw [val]
  funext z
  exact (background sign j z l).symm

end SheetGraph

end Hilbert16.CleanRoom
