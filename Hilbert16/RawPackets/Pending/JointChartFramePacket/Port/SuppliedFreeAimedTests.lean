import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorForwardStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.BackgroundRealPoint
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.PathEstimates
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Tail
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.ChartPath
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.OneRateLayers.PathSupply.FreeRuleStateData
import Hilbert16.OneRateLayers.PathSupply.Interpolant
import Hilbert16.OneRateLayers.PathSupply.PathStart
import Hilbert16.OneRateLayers.PathSupply.Pending.AngularRangeOpen
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartBackgroundDefect
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantAnalytic
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantReal
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.PathSupply.RealRates
import Hilbert16.OneRateLayers.PathSupply.SeedBackgrounds
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialStripData
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.PacketCalculus.ValueOffsetProfiles
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.AimedChartPathData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.AimedControlledFamilyGeometry
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.AimedTestGeometry
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Context
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FamilyStarts
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FreeRuleStateData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Members
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Seeds
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFamilies
import Hilbert16.TerminalAtlas.Pending.InitialChartData.GaussianProfileBounds
/-! # Chart path supply in a chart frame: `SuppliedFreeAimedTests`

The declarations of the chart path supply that read a chart dispersal, for a dispersal in a
chart frame (`FrameDispersal`). Source: `02-flags.tex:288–774`; `03-separation.tex:78–112`. -/

noncomputable section

namespace Hilbert16.RawPackets.FrameDispersal
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply Hilbert16.RawPackets
open Hilbert16.RawPackets.FramePathSupply
open private AimedContours.dominanceWeight AimedContours.exists_uniformContours_seed Regime Setup StandardKind aimedCeiling aimedCeiling_pos aimedCenter aimedExpInterpolant_constraint aimedOrdinary aimedRate aimedRate_le aimedRate_pos aimedSupply_followsFreeRules aimed_backgrounds aimed_estimates aimed_tail_ready angularGeometry_exists_chartCut_real angularGeometry_exists_chartCut_real_at chartRooms_logRegion_of eval_withStart exists_aimedContext exists_aimedPaths exists_fullStrip_expInterpolant_test exists_standardThreshold exp_le_rate exp_le_rate_of_estimates explicit_smallestFree gauss_taylor_comparison geometry norm_deriv_expInterpolant_le norm_gauss_le_two_of_small ordinaryRoom_bounded pathEstimates_laterKeep pathEstimates_transfer pathEstimates_transfer_bounds pathEstimates_wS rateExpression_eval_eq_of_referenceLog roomGrowth_of_derivBound scalar_gauss_value seedJet_bounds_aimed standardKind_clockFree standardKind_diverges standardKind_of_chartComparison from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests

open private AimedChartPaths
  from Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.AimedChartPathData

open Set Filter Hilbert16.Blueprint Hilbert16.RawPackets.FramePathSupply
open scoped Topology

namespace AimedContours

section
open Hilbert16.FlagContours

open Real

open Complex in
open Complex in
end

section
open Hilbert16.FlagContours

open Real

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}

namespace Regime

variable {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin u : ℝ}

end Regime

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin u : ℝ}

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin u : ℝ}

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

variable {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin u : ℝ}

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}

namespace Setup

variable {H : PathEstimates P D N width start} (T : Setup H)

end Setup

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin u : ℝ}

namespace Setup

variable (T : Setup H)

end Setup

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start}

namespace Setup

variable (T : Setup H)

end Setup

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start}

namespace Setup

end Setup

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start}

namespace Setup

variable (T : Setup H)

variable {T}

end Setup

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start}

namespace Setup

end Setup

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start}

namespace Setup

variable {T : Setup H}

end Setup

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start}

namespace Setup

variable {T : Setup H}

end Setup

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

variable {P : FreePath F} {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}

end

section
open Hilbert16.FlagContours

open Real

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin : ℝ}

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint Hilbert16.FlagPaths
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J N : ℕ} {V : ControlledPathVariations X J}

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint Hilbert16.FlagPaths
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint Hilbert16.FlagPaths
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J N : ℕ} {V : ControlledPathVariations X J}

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint Hilbert16.FlagPaths
open Set Filter
open scoped Topology NNReal

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J N : ℕ} {V : ControlledPathVariations X J}

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint Hilbert16.FlagPaths
open Set Filter
open scoped Topology NNReal

variable {m k : ℕ} {F : FlagSignature m k}

variable {A : FlagSequence F} {B : ℝ} {X : ExplicitFlagPaths A B} {J N : ℕ}
  {V : ControlledPathVariations X J}

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint Hilbert16.FlagPaths
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J N : ℕ} {V : ControlledPathVariations X J}

end

section
open Hilbert16.FlagContours

open Hilbert16.Blueprint Hilbert16.FlagPaths
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J N : ℕ} {V : ControlledPathVariations X J}

end

section

open Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.FlagContours
open Set Filter
open scoped Topology

end

end AimedContours

section

open Set Filter Hilbert16.Blueprint

end

section

open Set Filter Hilbert16.Blueprint

end

section

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

end

section

open Set Filter Hilbert16.Blueprint Hilbert16.FlagContours
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}

end

section

open Set Filter Hilbert16.Blueprint Hilbert16.FlagContours
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

end

section

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {d : ℕ}

end

section
end

section

end

section

open Set Filter Hilbert16.Blueprint

end

section

open Set Filter Hilbert16.Blueprint

end

section

open Set Filter Hilbert16.Blueprint

end

section

open Set Filter Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k}

end

section
end

section

open Set Filter Hilbert16.Blueprint

end

section

open Set Filter Hilbert16.Blueprint

end

section

open Set Filter Hilbert16.Blueprint Hilbert16.FlagPaths

end

section

open Set Filter Hilbert16.Blueprint

end

section

open Set Filter Hilbert16.Blueprint
open scoped Topology

end

section

open Set Filter Hilbert16.Blueprint
open scoped Topology
open Asymptotics

end

section

open Set Filter Hilbert16.Blueprint
open scoped Topology

end

section AimedPaths

open Set Filter Hilbert16.Blueprint Hilbert16.RawPackets.FramePathSupply
open scoped Topology

end AimedPaths

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

section

open Set Filter Hilbert16.Blueprint


end

section AimedFamily


private theorem exists_aimedChartPaths (X : FrameDispersal E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working)) :
    ∃ P, AimedChartPaths X R T σ₀ X₀ P := by
  classical
  have hq : ∀ q, ∃ P : FreePath F, P.domain = (X₀.path q).domain ∧
      P.start < (X₀.path q).anchor - seedBackstep (X.plan R).working ∧
      P.anchor = (X₀.path q).anchor ∧
      P.freeLog = (X₀.path q).freeLog ∧
      P.uncappedAnchor = (X₀.path q).uncappedAnchor ∧
      P.smallestNode = (X₀.path q).smallestNode ∧
      ∀ u, P.start < u → ∀ l,
        (P.referenceBackground u l : ℂ) = E.background (aimedOrdinary T σ₀ X₀ q u) l := by
    intro q
    set P₀ := X₀.path q
    set s := max P₀.start (P₀.anchor - seedBackstep (X.plan R).working - 1)
    have hback := X₀.backstep q
    have hsB : s < P₀.anchor - seedBackstep (X.plan R).working := max_lt hback (by linarith)
    have hsa : s < P₀.anchor := by
      have := seedBackstep_pos (X.plan R).working
      linarith
    set x : Space n := fun j => T.point (σ₀ q) (Fin.castAdd k j)
    set δ := aimedRate (X.plan R).working X₀ q
    set τ := aimedCenter X₀ q
    have hrate := seedRate_spec (X.plan R).working
    have hδpos : 0 < δ := aimedRate_pos (X.plan R).working X₀ q
    have hδle : δ ≤ seedRate (X.plan R).working := aimedRate_le (X.plan R).working X₀ q
    have hxs : (fun j => (x j : ℂ)) ∈ (X.plan R).working.ordinary.smaller :=
      T.ordinary_range (σ₀ q)
    have hfq : aimedOrdinary T σ₀ X₀ q = expInterpolant b x δ τ := rfl
    have hlarger : ∀ u : ℝ, aimedOrdinary T σ₀ X₀ q u ∈ (X.plan R).working.ordinary.larger := by
      intro u
      rw [hfq]
      exact hrate.2 x hxs δ τ hδpos hδle u (by simp)
    obtain ⟨P, h1, h2, h3, h4, h5, h6, h7⟩ := exists_chartPath E P₀ (aimedOrdinary T σ₀ X₀ q)
      (s := s) (le_max_left _ _) hsa
      (fun u => ⟨X.ordinary_chart R (hlarger u), by
        rw [hfq]; exact expInterpolant_analyticAt b x δ τ u⟩)
      (fun u l => by
        have hreal := expInterpolant_real b x δ τ u
        set t : Space n := fun j => b j + (x j - b j) * Real.exp (-(δ * (u - τ)) ^ 2)
        have hct : aimedOrdinary T σ₀ X₀ q u = fun j => (t j : ℂ) := by rw [hfq, hreal]
        have hball := X.ordinaryDomain_frame ▸ X.ordinary_room R t (by rw [← hct]; exact hlarger u)
        have := E.real_agreement t hball l
        rw [hct]
        change (E.background (complexify t) l).im = 0
        rw [this, Complex.ofReal_im])
    exact ⟨P, h1, h2 ▸ hsB, h3, h4, h5, h6, fun u hu => h7 u (h2 ▸ hu)⟩
  choose P hP using hq
  exact ⟨P, hP⟩

private theorem aimed_controlledBackgrounds (X : FrameDispersal E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (P : ℕ → FreePath F) (hP : AimedChartPaths X R T σ₀ X₀ P) (J : ℕ) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (q : ℕ) (l : Fin m) (D : Set ℂ), IsOpen D →
      D ⊆ {z | (P q).anchor - seedBackstep (X.plan R).working < z.re ∧ |z.im| < 1 / 2} →
      ∃ c : ControlledBackground J, c.domain = D ∧
        c.value = (fun z => E.background (aimedOrdinary T σ₀ X₀ q z) l) ∧
        c.reference = (fun u => ((P q).referenceBackground u l : ℂ)) ∧ c.constant ≤ Cst := by
  obtain ⟨_, K, hK, hKL, hKv⟩ := seedRate_compact (X.plan R).working
  obtain ⟨Cst, hC, hCst⟩ := controlledBackground_of_compact E hK
    (hKL.trans (X.ordinary_chart R)) J
  refine ⟨Cst, hC, fun q l D hD hDs => ?_⟩
  obtain ⟨_, hstart, hanchor, -, -, -, hbg⟩ := hP q
  have hδ : 0 < aimedRate (X.plan R).working X₀ q := aimedRate_pos (X.plan R).working X₀ q
  have hδle : aimedRate (X.plan R).working X₀ q ≤ seedRate (X.plan R).working :=
    aimedRate_le (X.plan R).working X₀ q
  refine hCst (aimedOrdinary T σ₀ X₀ q) ((P q).anchor - seedBackstep (X.plan R).working)
    (fun u => ((P q).referenceBackground u l : ℂ)) l D
    (fun z => expInterpolant_analyticAt b _ _ _ z) (fun z _ him => ?_) hD hDs ?_ ?_
  · exact hKv _ (T.ordinary_range _) _ _ hδ hδle z him
  · have h1 : ContDiff ℝ (J + 1) (fun u => (P q).referenceBackground u l) :=
      ((contDiff_apply ℝ ℝ l).comp (P q).referenceBackground_smooth).of_le (by exact_mod_cast le_top)
    exact Complex.ofRealCLM.contDiff.comp h1
  · intro w hw
    show ((P q).referenceBackground w l : ℂ) = E.background (aimedOrdinary T σ₀ X₀ q w) l
    exact hbg w (by linarith) l

private theorem aimed_ranges_domain (X : FrameDispersal E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (hX₀_dom : ∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re})
    (P : ℕ → FreePath F) (hP : AimedChartPaths X R T σ₀ X₀ P)
    (q : ℕ) (j : Fin m) (width : ℝ) :
    angularRange (P q) j width ((P q).anchor - seedBackstep (X.plan R).working) ⊆
      (P q).domain := by
  obtain ⟨hdom, -, hanchor, -⟩ := hP q
  intro z hz
  rw [hdom, hX₀_dom q]
  refine lt_trans ?_ hz.1
  have h1 := X₀.backstep q
  rw [hanchor]
  linarith

private theorem exists_aimedFirst (X : FrameDispersal E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (hX₀_dom : ∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re})
    (P : ℕ → FreePath F) (hP : AimedChartPaths X R T σ₀ X₀ P) :
    ∃ q₀ : ℕ, ∀ q, q₀ ≤ q → ∀ j : Fin m,
      angularRange (P q) j 4 ((P q).anchor - seedBackstep (X.plan R).working) ⊆
        {z | |z.im| < 1 / 2} := by
  obtain ⟨Cst, hC, hCst⟩ := aimed_controlledBackgrounds X R T σ₀ X₀ P hP 1
  have hjet : ∀ q (l : Fin m) (r : ℕ), r ≤ 2 → ∀ u : ℝ,
      (P q).anchor - seedBackstep (X.plan R).working < u →
      ‖realJet r (fun t => ((P q).referenceBackground t l : ℂ)) u‖ ≤ Cst := by
    intro q l r hr u hu
    have hDo : IsOpen {z : ℂ |
        (P q).anchor - seedBackstep (X.plan R).working < z.re ∧ |z.im| < 1 / 2} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    obtain ⟨c, hcd, -, hcr, hcC⟩ := hCst q l _ hDo subset_rfl
    have hmem : (u : ℂ) ∈ c.domain := by
      rw [hcd]; exact ⟨by simpa using hu, by simp⟩
    have h := c.realJetBound_at_real r hr u hmem
    rw [hcr] at h
    exact h.trans hcC
  have hdom : ∀ q,
      {z : ℂ | (P q).anchor - seedBackstep (X.plan R).working < z.re} ⊆ (P q).domain := by
    intro q z hz
    obtain ⟨hd, -, ha, -⟩ := hP q
    rw [hd, hX₀_dom q]
    refine lt_trans ?_ (show (P q).anchor - seedBackstep (X.plan R).working < z.re from hz)
    have h1 := X₀.backstep q
    rw [ha]
    linarith
  obtain ⟨q₀, hq₀⟩ := exists_rate_tail hA' X₀ P
    (fun q => (hP q).2.2.2.1) (fun q => (hP q).2.2.1) (fun q => (hP q).2.2.2.2.1)
    (fun q => by rw [(hP q).2.2.1]; exact (hP q).2.1) hdom Cst hC hjet 8
  refine ⟨q₀, fun q hq j z hz => ?_⟩
  have h8 := hq₀ q hq j z.re hz.1
  have hlt := hz.2
  have hle : 4 / (P q).rate j z.re ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  show |z.im| < 1 / 2
  linarith

private def aimedFirst (X : FrameDispersal E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (hX₀_dom : ∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re})
    (P : ℕ → FreePath F) (hP : AimedChartPaths X R T σ₀ X₀ P) : ℕ :=
  Classical.choose (exists_aimedFirst X R T σ₀ hA' X₀ hX₀_dom P hP)

private theorem aimed_ranges_strip (X : FrameDispersal E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (hX₀_dom : ∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re})
    (P : ℕ → FreePath F) (hP : AimedChartPaths X R T σ₀ X₀ P)
    (q : ℕ) (hq : aimedFirst X R T σ₀ hA' X₀ hX₀_dom P hP ≤ q) (j : Fin m) :
    angularRange (P q) j 4 ((P q).anchor - seedBackstep (X.plan R).working) ⊆
      {z | |z.im| < 1 / 2} :=
  Classical.choose_spec (exists_aimedFirst X R T σ₀ hA' X₀ hX₀_dom P hP) q hq j

private theorem aimed_ranges (X : FrameDispersal E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (hX₀_dom : ∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re})
    (P : ℕ → FreePath F) (hP : AimedChartPaths X R T σ₀ X₀ P)
    (q : ℕ) (hq : aimedFirst X R T σ₀ hA' X₀ hX₀_dom P hP ≤ q) (j : Fin m) :
    angularRange (P q) j 4 ((P q).anchor - seedBackstep (X.plan R).working) ⊆
      (P q).domain ∩ {z | |z.im| < 1 / 2} :=
  fun _ hz =>
    ⟨aimed_ranges_domain X R T σ₀ X₀ hX₀_dom P hP q j 4 hz,
     aimed_ranges_strip X R T σ₀ hA' X₀ hX₀_dom P hP q hq j hz⟩

private theorem chartVariationSupply_of_aimedPaths (X : FrameDispersal E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (hX₀_dom : ∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re})
    (P : ℕ → FreePath F) (hP : AimedChartPaths X R T σ₀ X₀ P) :
    ∃ S : ChartVariationSupply E X₀ (aimedOrdinary T σ₀ X₀), S.path = P := by
  classical
  have hfa : ∀ q, AnalyticOnNhd ℂ (aimedOrdinary T σ₀ X₀ q) univ := fun q z _ =>
    expInterpolant_analyticAt b _ _ _ z
  obtain ⟨_, K, -, hKL, hKv⟩ := seedRate_compact (X.plan R).working
  set qFirst := aimedFirst X R T σ₀ hA' X₀ hX₀_dom P hP
  refine ⟨{ path := P
            region := fun _ => univ
            region_open := fun _ => isOpen_univ
            analytic := hfa
            region_strip := fun _ => subset_univ _
            width := 4
            width_large := le_rfl
            first := qFirst
            variations := fun J => ?_ }, rfl⟩
  obtain ⟨Cst, hC, hCst⟩ := aimed_controlledBackgrounds X R T σ₀ X₀ P hP J
  have hc : ∀ (q : ℕ) (_ : Bool) (j l : Fin m), ∃ c : ControlledBackground J,
      c.domain = (if qFirst ≤ q then
        angularRange (P q) j 4 ((P q).anchor - seedBackstep (X.plan R).working) else ∅) ∧
      c.value = (fun z => E.background (aimedOrdinary T σ₀ X₀ q z) l) ∧
      c.reference = (fun u => ((P q).referenceBackground u l : ℂ)) ∧ c.constant ≤ Cst := by
    intro q _ j l
    by_cases hq : qFirst ≤ q
    · rw [if_pos hq]
      exact hCst q l _ (isOpen_angularRange _ j _ _ (by norm_num))
        (fun z hz => ⟨hz.1, (aimed_ranges X R T σ₀ hA' X₀ hX₀_dom P hP q hq j hz).2⟩)
    · rw [if_neg hq]
      exact hCst q l ∅ isOpen_empty (empty_subset _)
  choose c hcd hcv hcr hcC using hc
  have hval : ∀ q, qFirst ≤ q → ∀ j z, z ∈ angularRange (P q) j 4 ((P q).anchor -
      seedBackstep (X.plan R).working) → aimedOrdinary T σ₀ X₀ q z ∈ E.domain := by
    intro q hq j z hz
    have hδ : 0 < aimedRate (X.plan R).working X₀ q := aimedRate_pos (X.plan R).working X₀ q
    have hδle : aimedRate (X.plan R).working X₀ q ≤ seedRate (X.plan R).working :=
      aimedRate_le (X.plan R).working X₀ q
    exact X.ordinary_chart R (hKL (hKv _ (T.ordinary_range _) _ _ hδ hδle z
      (by
        have h2 : |z.im| < 1 / 2 := (aimed_ranges X R T σ₀ hA' X₀ hX₀_dom P hP q hq j hz).2
        linarith)))
  exact ⟨{ path := P
           same_free := fun q => (hP q).2.2.2.1
           same_anchor := fun q => (hP q).2.2.1
           same_exceptional := fun q => (hP q).2.2.2.2.1
           backstep := fun q => by rw [(hP q).2.2.1]; exact (hP q).2.1
           first := qFirst
           width := 4
           width_large := le_rfl
           constant := Cst
           constant_positive := hC
           determination := fun q _ _ =>
             chartDetermination E (P q) (aimedOrdinary T σ₀ X₀ q) univ isOpen_univ (hfa q)
           background := c
           path_domain := fun q _ j _ hz => aimed_ranges_domain X R T σ₀ X₀ hX₀_dom P hP q j 4 hz
           domain := fun q hq _ j z hz =>
             ⟨aimed_ranges_domain X R T σ₀ X₀ hX₀_dom P hP q j 4 hz, mem_univ _, hval q hq j z hz⟩
           background_domain := fun q hq sign j l => by rw [hcd q sign j l, if_pos hq]
           current_background := fun q _ sign j l => by
             rw [hcv q sign j l]
             exact fun _ _ => rfl
           real_background := fun q sign j l u => by rw [hcr q sign j l]
           background_bound := hcC
           background_defect := fun q hq _ j l => ⟨0, fun z hz =>
             chartBackground_defect E (aimedOrdinary T σ₀ X₀ q) l z (hval q hq j z hz)
               (hfa q z (mem_univ _))⟩ }, rfl, rfl, rfl, fun _ _ _ => rfl⟩

/-- Properties recorded for each selected late member of an aimed family. -/
private structure AimedMemberSpec (X : FrameDispersal E) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    {J : ℕ} {V : ControlledPathVariations X₀ J}
    {U : UniformPathEstimates V ((X.plan R).working.jetOrder + (X.plan R).working.taylorOrder)}
    (UC : UniformContourConstruction U (X.plan R).working.minimumSideWeight 2
      (aimedCeiling (X.plan R).working))
    (q : ℕ) (t : PacketTest F n b (X.plan R).working) (Ev : PacketEvaluation X.core t) : Prop where
  path_start : t.path.start = (V.path q).anchor - (X.plan R).working.backstep
  path_anchor : t.path.anchor = (V.path q).anchor
  path_freeLog : t.path.freeLog = (V.path q).freeLog
  path_referenceLog : t.path.referenceLog = (V.path q).referenceLog
  path_referenceBackground : t.path.referenceBackground = (V.path q).referenceBackground
  ord_value : t.ordinary.value = aimedOrdinary T σ₀ X₀ q
  ord_start : t.ordinary.start = (V.path q).anchor - (X.plan R).working.backstep - 1
  ord_halfWidth : t.ordinary.halfWidth = 1
  ord_domain : t.ordinary.domain = {z : ℂ | |z.im| < 1}
  ord_real_ref : t.ordinary.real_reference = fun u j => b j +
    (T.point (σ₀ q) (Fin.castAdd k j) - b j) *
      Real.exp (-(aimedRate (X.plan R).working X₀ q * (u - aimedCenter X₀ q)) ^ 2)
  workingAnchor_eq : t.workingAnchor = (V.path q).anchor
  geom_commonStart : t.geometry.commonStart = (V.path q).anchor - (X.plan R).working.backstep
  geom_constant : t.geometry.constant ≤ UC.constant
  geom_error : ∀ u, t.geometry.error.value u ≤ UC.error.value u
  geom_polylog : t.geometry.polylogPower ≤ UC.polylogPower
  geom_buffer : t.geometry.bufferPower ≤ max UC.bufferPower 6
  geom_sideWeight : t.geometry.sideWeight =
    max (X.plan R).working.minimumSideWeight (AimedContours.dominanceWeight F)
  geom_epsilon : ∀ j, t.geometry.epsilon j = aimedCeiling (X.plan R).working j
  room_broad : ∀ sign j, (t.geometry.room sign j).domain ⊆
    angularRange (V.path q) j V.width ((V.path q).anchor - seedBackstep (X.plan R).working)
  det_background : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → ∀ l,
    (t.geometry.determination sign j).background z l = E.background (aimedOrdinary T σ₀ X₀ q z) l
  ev_lift : Ev.lift = (fun _ j => flagBandLift t.path j)
  chart_bg_eval : ChartFrameBackgroundEvaluation E X.regular Ev
  supplied_test : SuppliedTest E t Ev.lift
  follows_free : FollowsFreeRules t.path
  rooms : ChartTestRooms E t

private theorem aimedMemberSpec_of_geometry (X : FrameDispersal E) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    {J : ℕ} {V : ControlledPathVariations X₀ J}
    {U : UniformPathEstimates V ((X.plan R).working.jetOrder + (X.plan R).working.taylorOrder)}
    (UC : UniformContourConstruction U (X.plan R).working.minimumSideWeight 2
      (aimedCeiling (X.plan R).working))
    (q : ℕ) (t : PacketTest F n b (X.plan R).working) (Ev : PacketEvaluation X.core t)
    (g : AimedGeometrySpec X R T σ₀ X₀ UC q t)
    (hEvl : Ev.lift = (fun _ j => flagBandLift t.path j))
    (hEvc : ChartFrameBackgroundEvaluation E X.regular Ev) :
    AimedMemberSpec X R T σ₀ X₀ UC q t Ev := by
  refine {
    path_start := g.path_start
    path_anchor := g.path_anchor
    path_freeLog := g.path_freeLog
    path_referenceLog := g.path_referenceLog
    path_referenceBackground := g.path_referenceBackground
    ord_value := g.ord_value
    ord_start := g.ord_start
    ord_halfWidth := g.ord_halfWidth
    ord_domain := g.ord_domain
    ord_real_ref := g.ord_real_ref
    workingAnchor_eq := g.workingAnchor_eq
    geom_commonStart := g.geom_commonStart
    geom_constant := g.geom_constant
    geom_error := g.geom_error
    geom_polylog := g.geom_polylog
    geom_buffer := g.geom_buffer
    geom_sideWeight := g.geom_sideWeight
    geom_epsilon := g.geom_epsilon
    room_broad := g.room_broad
    det_background := g.det_background
    ev_lift := hEvl
    chart_bg_eval := hEvc
    supplied_test := by simpa only [hEvl] using g.supplied_test
    follows_free := g.follows_free
    rooms := g.rooms }

private theorem exists_aimedMember (X : FrameDispersal E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (hX₀_glob : X₀.GlobalRules)
    (P : ℕ → FreePath F) (hP : AimedChartPaths X R T σ₀ X₀ P)
    (Sup : ChartVariationSupply E X₀ (aimedOrdinary T σ₀ X₀)) (hSup : Sup.path = P)
    {J : ℕ} (V : ControlledPathVariations X₀ J) (hVw : V.width = Sup.width)
    (hVp : V.path = Sup.path) (hVf : V.first = Sup.first)
    (hVd : ∀ q sign j, V.determination q sign j =
      chartDetermination E (V.path q) (aimedOrdinary T σ₀ X₀ q) (Sup.region q)
        (Sup.region_open q) (Sup.analytic q))
    (U : UniformPathEstimates V ((X.plan R).working.jetOrder + (X.plan R).working.taylorOrder))
    (UC : UniformContourConstruction U (X.plan R).working.minimumSideWeight 2
      (aimedCeiling (X.plan R).working))
    (hUC : ∀ q h, (UC.construction q h).geometry.commonStart =
        (V.path q).anchor - seedBackstep (X.plan R).working / 2 ∧
      (UC.construction q h).geometry.sideWeight =
        max (X.plan R).working.minimumSideWeight (AimedContours.dominanceWeight F))
    (Hc : RateThreshold m)
    (hHc : ∀ t : PacketTest F n b (X.plan R).working, ChartTestRooms E t →
      t.geometry.constant ≤ UC.constant →
      t.geometry.bufferPower ≤ max (max UC.bufferPower 6) UC.polylogPower →
      t.geometry.polylogPower ≤ max (max UC.bufferPower 6) UC.polylogPower →
      (∀ u, t.geometry.error.value u ≤ UC.error.value u) → ChartRawCovered X.core.toPacketAtlas t Hc)
    (q : ℕ) (h : UC.first ≤ q)
    (herr : ∀ u, (V.path q).anchor - seedBackstep (X.plan R).working / 2 < u →
      UC.error.value u < 1 / 4)
    (hexp : 4 ≤ Real.exp ((V.path q).anchor - seedBackstep (X.plan R).working / 2))
    (hthin : UC.constant < Real.exp ((V.path q).anchor - seedBackstep (X.plan R).working / 2))
    (hready : ∀ u, (V.path q).anchor - seedBackstep (X.plan R).working / 2 < u →
      Hc.Ready (V.path q) u) :
    ∃ t : PacketTest F n b (X.plan R).working, ∃ Ev : PacketEvaluation X.core t,
      AimedMemberSpec X R T σ₀ X₀ UC q t Ev := by
  classical
  have hB0 : 0 < seedBackstep (X.plan R).working := seedBackstep_pos (X.plan R).working
  have hB2 : seedBackstep (X.plan R).working / 2 = (X.plan R).working.backstep + 3 := by
    unfold seedBackstep; ring
  have hbs := (X.plan R).working.backstep_nonnegative
  set s := (V.path q).anchor - (X.plan R).working.backstep with hs_def
  have hs : (V.path q).start ≤ s := by have := V.backstep q; linarith
  have hsa : s < (V.path q).anchor := by
    have := (X.plan R).working.backstep_positive; linarith
  have hs0s : (V.path q).anchor - seedBackstep (X.plan R).working / 2 ≤ s := by linarith
  have hes0 : Real.exp ((V.path q).anchor - seedBackstep (X.plan R).working / 2) ≤ Real.exp s := Real.exp_le_exp.2 hs0s
  let CC := UC.construction q h
  have hG₀s : CC.geometry.commonStart ≤ s := by rw [(hUC q h).1]; exact hs0s
  have hG₀w : CC.geometry.sideWeight =
      max (X.plan R).working.minimumSideWeight (AimedContours.dominanceWeight F) := (hUC q h).2
  obtain ⟨G₁, hG₁s, hG₁d, hG₁w, hG₁p, hG₁e, hG₁c, hG₁err, hG₁j, hG₁pl, hG₁b, hG₁r, hG₁cut,
    hG₁low, _⟩ := angularGeometry_exists_chartCut_real_at CC.geometry s hG₀s
  have hsG₁ : s ≤ G₁.commonStart := le_of_eq hG₁s.symm
  let P' := FreePath.withStart (V.path q) s hs hsa
  let G : AngularGeometry P' := AngularGeometry.withStart G₁ hs hsa hsG₁
  have hGcs : G.commonStart = s := by change G₁.commonStart = s; exact hG₁s
  have hG₁det : ∀ sign j, G₁.determination sign j = chartDetermination E (V.path q)
      (aimedOrdinary T σ₀ X₀ q) (Sup.region q) (Sup.region_open q) (Sup.analytic q) := by
    intro sign j
    rw [hG₁d]
    exact (CC.determination sign j).trans (hVd q sign j)
  have hGdet : ∀ sign j, G.determination sign j = chartDetermination E P'
      (aimedOrdinary T σ₀ X₀ q) (Sup.region q) (Sup.region_open q) (Sup.analytic q) := by
    intro sign j
    change BandDetermination.withStart (G₁.determination sign j) hs hsa = _
    rw [hG₁det sign j]
    rfl
  have hroom_re : ∀ sign j z, z ∈ (G.room sign j).domain → s < z.re := by
    intro sign j z hz
    have h1 := hz.1
    rw [G.common_start, hGcs] at h1
    exact h1
  have hGc : G.constant ≤ UC.constant := by
    change G₁.constant ≤ _; rw [hG₁c]; exact UC.bound q h
  have hthinz : ∀ sign j z, z ∈ (G.room sign j).domain → |z.im| < 1 := by
    intro sign j z hz
    have hre := hroom_re sign j z hz
    have h1 := G.angular_width sign j z hz
    have hr := exp_le_rate G sign j (show G.commonStart < z.re by rw [hGcs]; exact hre)
    have hexpre : Real.exp s ≤ Real.exp z.re := Real.exp_le_exp.2 hre.le
    have hpos : 0 < Real.exp z.re := Real.exp_pos _
    have hG0 := G.constant_positive
    calc |z.im| ≤ G.constant / P'.rate j z.re := h1
      _ ≤ G.constant / Real.exp z.re := div_le_div_of_nonneg_left hG0.le hpos hr
      _ < 1 := (div_lt_one hpos).mpr (hGc.trans_lt (hthin.trans_le (hes0.trans hexpre)))
  set x : Space n := fun j => T.point (σ₀ q) (Fin.castAdd k j)
  set δ := aimedRate (X.plan R).working X₀ q
  have hrate := seedRate_spec (X.plan R).working
  have hδpos : 0 < δ := aimedRate_pos (X.plan R).working X₀ q
  have hδle : δ ≤ seedRate (X.plan R).working := aimedRate_le (X.plan R).working X₀ q
  have hxs : (fun j => (x j : ℂ)) ∈ (X.plan R).working.ordinary.smaller := T.ordinary_range _
  obtain ⟨O, hOv, hOs, hOw, hOd, hOr⟩ := exists_fullStrip_expInterpolant_test b x hδpos
    (aimedCenter X₀ q) (X.plan R).working.jetOrder (s - 1)
  have hOf : O.value = aimedOrdinary T σ₀ X₀ q := hOv
  let t : PacketTest F n b (X.plan R).working :=
    { path := P'
      ordinary := O
      workingAnchor := (V.path q).anchor
      working_anchor_after_tuning := le_rfl
      geometry := G
      geometry_order := by change _ ≤ G₁.jetOrder; rw [hG₁j]; exact CC.order
      side_weight_guard := by change _ ≤ G₁.sideWeight; rw [hG₁w]; exact CC.side_weight
      join_epsilon_guard := fun j => by
        change G₁.epsilon j ≤ _
        rw [hG₁e]
        exact (CC.epsilon_bound j).trans (min_le_left _ _)
      full_ordinary_range := fun sign j z hz _ => by
        have him := hthinz sign j z hz
        refine ⟨by rw [hOd]; exact him, ?_⟩
        rw [hOv]
        exact hrate.2 x hxs δ _ hδpos hδle z him.le
      backstep_room := by rw [hOs]; linarith
      path_backstep := by change s ≤ _; linarith
      geometry_backstep := by change G₁.commonStart = _; exact hG₁s }
  have hrooms : ChartTestRooms E t := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign j z _ l
      change (G.determination sign j).background z l = E.background (O.value z) l
      rw [hGdet, hOf]
      rfl
    · intro sign j u hu
      change (G₁.room sign j).start < u at hu
      rw [G₁.common_start] at hu
      exact hG₁cut sign j u hu
    · change G₁.sidePower + 2 ≤ (G₁.bufferPower : ℝ)
      rw [hG₁p, CC.side_power, hG₁b]
      have : (6 : ℝ) ≤ ((max CC.geometry.bufferPower 6 : ℕ) : ℝ) := by
        exact_mod_cast le_max_right _ _
      linarith
    · intro sign j hj u hu
      change (G₁.room sign j).start < u at hu
      rw [G₁.common_start] at hu
      exact hG₁low sign j hj u hu
  have hcov : ChartRawCovered X.core.toPacketAtlas t Hc :=
    hHc t hrooms hGc
      (by
        change G₁.bufferPower ≤ _
        rw [hG₁b]
        exact (max_le_max (UC.buffer_bound q h) le_rfl).trans (le_max_left _ _))
      (by
        change G₁.polylogPower ≤ _
        rw [hG₁pl]
        exact (UC.polylog_bound q h).trans (le_max_right _ _))
      (fun u => by
        change G₁.error.value u ≤ _
        rw [hG₁err]
        exact UC.error_bound q h u)
  have hfa : AnalyticOnNhd ℂ t.ordinary.value (Sup.region q) := by
    change AnalyticOnNhd ℂ O.value _
    rw [hOf]
    exact Sup.analytic q
  have hdet' : ∀ sign j, t.geometry.determination sign j =
      chartDetermination E t.path t.ordinary.value (Sup.region q) (Sup.region_open q) hfa := by
    intro sign j
    change G.determination sign j = _
    rw [hGdet sign j]
    exact chartDetermination_congr E P' hOf.symm rfl _ _ _ _
  have hdomX : (V.path q).domain = (X₀.path q).domain := by
    rw [hVp, hSup]; exact (hP q).1
  have hsmall : ∀ z ∈ t.path.domain,
      t.path.freeLog z (pathSmallestFree t.path) = Complex.exp z :=
    explicit_smallestFree X₀ q t.path hdomX (V.same_free q)
  have hlowG : ∀ sign (j : Fin m), j.val = 0 → ∀ u, G.commonStart < u →
      -(1 / P'.rate j u) ≤ (G.room sign j).lower u := fun sign j hj u hu =>
    hG₁low sign j hj u hu
  have hlog : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z := by
    intro sign j z hz
    refine chartRooms_logRegion_of G hGdet hlowG s ?_ sign j z hz (hroom_re sign j z hz)
    intro u hu
    have hcs : G.commonStart < u := by rw [hGcs]; exact hu
    refine ⟨⟨?_, fun j => ?_⟩, hcs⟩
    · change G₁.error.value u < 1 / 4
      rw [hG₁err]
      exact lt_of_le_of_lt (UC.error_bound q h u) (herr u (by linarith))
    · exact le_trans hexp (le_trans (Real.exp_le_exp.2 (by linarith)) (exp_le_rate G true j hcs))
  have hready' : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → Hc.Ready t.path z.re := by
    intro sign j z hz e he
    have h1 := hready z.re (hs0s.trans_lt (hroom_re sign j z hz)) e he
    change e.2 ≤ e.1.eval P' z.re
    rw [eval_withStart]
    exact h1
  obtain ⟨Ev, hEvl, hEvc⟩ := X.chart_evaluation (X.ordinary_chart R) t (Sup.region_open q)
    hfa hsmall hdet' hlog Hc hcov hready'
  have hctx : ∃ Cx : ChartPathContext E (V.path q) (aimedOrdinary T σ₀ X₀ q),
      Cx.region = Sup.region q := by
    have h1 := exists_aimedContext hA' Sup q
      (hVf ▸ (U.first_after.trans (UC.first_after.trans h))) (by rw [← hVp]; exact hdomX)
      (by rw [← hVp]; exact V.same_free q)
    rw [← hVp] at h1
    exact h1
  obtain ⟨Cx₀, hCx₀⟩ := hctx
  obtain ⟨Cx, hCx⟩ := (Cx₀.withStart hs hsa).congr hOf.symm
  have heps : ∀ j, t.geometry.epsilon j = aimedCeiling (X.plan R).working j := by
    intro j
    change G₁.epsilon j = _
    rw [hG₁e]
    exact CC.epsilon_eq j (min_le_right _ _)
  have hCxreg : Cx.region = Sup.region q := hCx.trans hCx₀
  have hchart :
      chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic =
        chartDetermination E t.path t.ordinary.value (Sup.region q)
          (Sup.region_open q) hfa :=
    chartDetermination_congr E t.path rfl hCxreg Cx.region_open (Sup.region_open q)
      Cx.analytic hfa
  have hsupplied : SuppliedTest E t Ev.lift := by
    refine ⟨hEvl, ?_, ⟨Cx, ?_⟩⟩
    · intro j
      rw [heps j]
      exact min_le_right _ _
    · intro sign j
      change t.geometry.determination sign j =
        chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic
      rw [hchart]
      exact hdet' sign j
  have hfree_rules : FollowsFreeRules t.path := by
    have hvar : FollowsFreeRules (V.path q) := by
      rw [hVp]
      exact aimedSupply_followsFreeRules hX₀_glob Sup q
    change FollowsFreeRules (FreePath.withStart (V.path q) s hs hsa)
    rw [followsFreeRules_withStart]
    exact hvar
  exact ⟨t, Ev, {
    path_start := rfl
    path_anchor := rfl
    path_freeLog := rfl
    path_referenceLog := rfl
    path_referenceBackground := rfl
    ord_value := hOf
    ord_start := by rw [hOs]
    ord_halfWidth := hOw
    ord_domain := hOd
    ord_real_ref := hOr
    workingAnchor_eq := rfl
    geom_commonStart := hGcs
    geom_constant := hGc
    geom_error := fun u => by change G₁.error.value u ≤ _; rw [hG₁err]; exact UC.error_bound q h u
    geom_polylog := by change G₁.polylogPower ≤ _; rw [hG₁pl]; exact UC.polylog_bound q h
    geom_buffer := by change G₁.bufferPower ≤ _; rw [hG₁b]; exact max_le_max (UC.buffer_bound q h) le_rfl
    geom_sideWeight := by change G₁.sideWeight = _; rw [hG₁w]; exact hG₀w
    geom_epsilon := heps
    room_broad := fun sign j z hz => CC.broad_range sign j ((hG₁r sign j).2 hz)
    det_background := fun sign j z _ l => by
      change (G.determination sign j).background z l = _
      rw [hGdet]
      rfl
    ev_lift := hEvl
    chart_bg_eval := hEvc
    supplied_test := hsupplied
    follows_free := hfree_rules
    rooms := hrooms }⟩

end AimedFamily

/- Proof sketch. Let `τ_q` be the target time of `T q` (the smallest free scale has
`referenceLog = e^u`, so `τ_q = log log` of the target's smallest scale) and choose `Λ_q → ∞` with
`τ_q − Λ_q → ∞` (for instance `Λ_q = √τ_q` on a tail; `σ` passes to that tail and to the
subsequence of the explicit paths). The explicit free path anchored at `a_q = τ_q − Λ_q` whose
free-rule coefficients (uncapped gap, cap calibration `x₀`, tower remainder; `FreeNodeRule`,
Blueprint/FlagCalculus/Paths.lean) are their values at `τ_q` times `e^{−Λ_q}` passes through the
target scales at `τ_q`: each coefficient multiplies `e^{z − a_q}`, which is `e^{Λ_q}` at
`z = τ_q`; the child scales read by the cap pass through theirs too. It follows the free rules
(`FollowsFreeRules` is existential in the anchor data) with the data read at `a_q`; on late members
the cap conditions at `a_q − B` hold since the child scales at `a_q − B` tend to infinity, and the
gaps stay positive. Ordinary tests: interpolants through the ordinary target point at `τ_q` with
scale `δ_q` (as `seedOrdinary`, centred at `τ_q`, entire, on the full strip `|Im z| < 1`),
`δ_q Λ_q → 0` (e.g. `δ_q ≍ 1/(1 + τ_q)`); on `Re z ≥ a_q − B_*` the rescaled variable
`δ_q (z − τ_q)` stays in a fixed half-strip, so the derivatives are `O(δ_q)` for every fixed
backstep `B_*`. Chart paths, chart variations of every order, uniform estimates and contours,
the chart cut, evaluations from the chart coverage, clock-free readiness on forward rays, common
angular controls and the rate constant `2` as for the seed family
(`exists_chart_seedFamily_of_supply`, PathSupply/Pending/SeedFamilyFreeRules.lean); the path
estimates are relative to the anchor.
Source: 02-flags.tex:288–336,429–487; 03-separation.tex:911–919,1211–1299,1335–1392;
04-calculus.tex:704–790. -/
/-- Aimed families of selected chart tests with explicit free-node paths through every target
sequence of a planned request: path anchors at the working anchors, the targets one receding lead
later, and ordinary tests slow on a common strip from every fixed backstep.
Source: 02-flags.tex:288–336,429–487; 03-separation.tex:911–919,1211–1299,1335–1392;
04-calculus.tex:704–790. -/
theorem suppliedFree_aimedTests (X : FrameDispersal E) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working) :
    ∃ (σ : ℕ → ℕ) (lead : ℕ → ℝ) (I : ControlledPacketTests F b (X.plan R).working ℕ)
      (Ev : ∀ q, PacketEvaluation X.core (I.test q)),
      SuppliedFreeFamily X I Ev ∧ StrictMono σ ∧ (∀ q, 0 ≤ lead q) ∧
      Tendsto lead atTop atTop ∧
      (∀ q, (I.test q).path.anchor = (I.test q).workingAnchor) ∧
      (∀ q, (I.test q).input (((I.test q).workingAnchor + lead q : ℝ) : ℂ) =
        fun j => (T.point (σ q) j : ℂ)) ∧
      (∀ q, (Ev q).lift true X.core.firstBand = T.lift (σ q)) ∧
      ∀ backstep : ℝ, ∃ (width : ℝ) (slope : ℕ → ℝ), 0 < width ∧ Tendsto slope atTop (𝓝 0) ∧
        ∀ q (z : ℂ), (I.test q).workingAnchor - backstep ≤ z.re → |z.im| < width →
          z ∈ (I.test q).ordinary.domain ∧ ‖deriv (I.test q).ordinary.value z‖ ≤ slope q := by
  classical
  have hB0 : 0 < seedBackstep (X.plan R).working := seedBackstep_pos (X.plan R).working
  have hB2 : seedBackstep (X.plan R).working / 2 = (X.plan R).working.backstep + 3 := by
    unfold seedBackstep; ring
  have hbs := (X.plan R).working.backstep_nonnegative
  obtain ⟨σ₀, A', hA', X₀, hσ₀, _, hX₀_glob, hX₀_dom, hX₀_hit⟩ :=
    exists_aimedPaths T.flag T.flag_saturated X.nodes_pos (seedBackstep (X.plan R).working) hB0
  obtain ⟨P, hP⟩ := exists_aimedChartPaths X R T σ₀ X₀
  obtain ⟨Sup, hSup⟩ := chartVariationSupply_of_aimedPaths X R T σ₀ hA' X₀ hX₀_dom P hP
  set N := (X.plan R).working.jetOrder + (X.plan R).working.taylorOrder
  obtain ⟨J, hJ, hU⟩ := Packages.flag_path_estimates_proof hA' hB0.le X₀ N
  have hJ1 : 1 ≤ J := by omega
  obtain ⟨V, hVw, hVp, hVf, hVd⟩ := Sup.variations J
  obtain ⟨U⟩ := hU V
  obtain ⟨UC, hUC⟩ := AimedContours.exists_uniformContours_seed U hB0
    (X.plan R).working.minimumSideWeight 2 (X.plan R).working.minimumSideWeight_positive
    ⟨le_rfl, by norm_num⟩ (aimedCeiling (X.plan R).working) (aimedCeiling_pos (X.plan R).working)
    hA' (by omega)
  obtain ⟨qBase, TfBase, hBaseFirst, hBaseKind, hBaseForward, hBaseGeometry⟩ :=
    exists_aimedControlledFamily_geometry X R T σ₀ hA' X₀ hX₀_glob P hP Sup hSup
      hJ1 V hVw hVp hVf hVd U UC hUC
  have hBaseRooms : ∀ i, ChartTestRooms E (TfBase.test i) := fun i =>
    (hBaseGeometry i).1.rooms
  obtain ⟨Hc, hHc_cmp, hHc⟩ := X.family_coverage R TfBase hBaseRooms
  obtain ⟨qCore, hCore⟩ := aimed_tail_ready V hA' hJ1 Hc
    (fun e he => standardKind_of_chartComparison (hHc_cmp e he))
  let shift := qCore
  set q₀ := shift + qBase with hq₀
  let Tf := TfBase.reindex (fun i : ℕ => i + shift)
  let t := Tf.test
  set Th := Tf.threshold with hTh
  have hThk : ∀ e ∈ Th.comparisons, StandardKind e.1 := hBaseKind
  have hfirst : ∀ i, UC.first ≤ i + q₀ := fun i => by dsimp [q₀]; omega
  have hgeo : ∀ i,
      let q := i + q₀
      let t := Tf.test i
      AimedGeometrySpec X R T σ₀ X₀ UC q t ∧
      (∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z) ∧
      (∃ (hs' : (V.path q).start ≤ (V.path q).anchor - (X.plan R).working.backstep)
        (hsa' : (V.path q).anchor - (X.plan R).working.backstep < (V.path q).anchor),
        t.path = FreePath.withStart (V.path q)
          ((V.path q).anchor - (X.plan R).working.backstep) hs' hsa') ∧
      ∃ Cx : ChartPathContext E t.path t.ordinary.value, Cx.region = Sup.region q ∧
        ∀ sign j, t.geometry.determination sign j =
          chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open
            Cx.analytic := by
    intro i
    simpa only [Tf, ControlledPacketTests.reindex, q₀, Nat.add_assoc]
      using hBaseGeometry (i + shift)
  have hmem : ∀ i, ∃ Ev : PacketEvaluation X.core (t i),
      AimedMemberSpec X R T σ₀ X₀ UC (i + q₀) (t i) Ev := by
    intro i
    obtain ⟨g, hlog, -, Cx, -, hdet⟩ := hgeo i
    have hready : ∀ sign j z, z ∈ ((t i).geometry.room sign j).domain →
        Hc.Ready (t i).path z.re := by
      intro sign j z hz e he
      have hre := hz.1
      rw [(t i).geometry.common_start sign j, g.geom_commonStart] at hre
      rw [rateExpression_eval_eq_of_referenceLog g.path_referenceLog g.path_anchor]
      exact hCore (i + q₀) (by dsimp [q₀, shift]; omega) z.re (by
        change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < z.re
        linarith) e he
    obtain ⟨Ev, hEvl, hEvc⟩ := X.chart_evaluation (X.ordinary_chart R) (t i)
      Cx.region_open Cx.analytic Cx.smallest_free hdet hlog Hc (hHc (i + shift)) hready
    exact ⟨Ev, aimedMemberSpec_of_geometry X R T σ₀ X₀ UC (i + q₀) (t i) Ev g hEvl hEvc⟩
  choose Ev ht using hmem
  obtain ⟨Kb, _, hKb⟩ := ordinaryRoom_bounded (X.plan R).working.ordinary
  let σ : ℕ → ℕ := fun q => σ₀ (q + q₀)
  let lead : ℕ → ℝ := fun q => ((q + q₀ : ℕ) : ℝ)
  refine ⟨σ, lead, Tf, Ev, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- SuppliedFreeFamily X Tf Ev
    refine ⟨fun q => (ht q).chart_bg_eval, fun q => (ht q).supplied_test,
      fun q => (ht q).follows_free, ?_, ?_, ⟨?_⟩, ?_, ?_, fun q => (ht q).rooms⟩
    · refine ControlledPacketTests.UniformForwardThresholds.clockFree fun H hH bk hbk => ?_
      have hHk : ∀ e ∈ H.comparisons, StandardKind e.1 := by
        intro e he
        obtain ⟨t', ht', heq⟩ := hH e he
        rw [heq]
        exact hThk t' ht'
      obtain ⟨q₃, hq₃⟩ := aimed_tail_ready V hA' hJ1 H hHk
      refine ⟨q₃, fun i hi u hu e he => ?_⟩
      change (t i).workingAnchor - bk ≤ u at hu
      change e.2 ≤ e.1.eval (t i).path u
      rw [rateExpression_eval_eq_of_referenceLog (ht i).path_referenceLog (ht i).path_anchor]
      rw [(ht i).workingAnchor_eq] at hu
      exact hq₃ (i + q₀) (by omega) u (by
        change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < u
        linarith) e he
    · exact fun e he => Or.inl (standardKind_clockFree (hThk e he))
    · exact
        { start := 0
          start_bound := fun i => by
            have hstrong : (t i).geometry.commonStart ≤ max (t i).path.start 0 := by
              rw [(ht i).geom_commonStart, (ht i).path_start]
              exact le_max_left _ _
            exact le_trans hstrong (max_le_max (le_max_left _ _) le_rfl)
          path_bound := fun i => by
            change (t i).path.start ≤ max ((t i).workingAnchor - (X.plan R).working.backstep) 0
            rw [(ht i).path_start, (ht i).workingAnchor_eq]
            exact le_trans (by linarith) (le_max_left _ _)
          polylogPower := UC.polylogPower
          polylog_bound := fun i => (ht i).geom_polylog
          bufferPower := max UC.bufferPower 6
          buffer_bound := fun i => (ht i).geom_buffer
          sideWeight := max (X.plan R).working.minimumSideWeight (AimedContours.dominanceWeight F)
          side_weight_bound := fun i => le_of_eq (ht i).geom_sideWeight
          epsilon := aimedCeiling (X.plan R).working
          epsilon_positive := aimedCeiling_pos (X.plan R).working
          epsilon_fixed := fun i j => (ht i).geom_epsilon j }
    · refine tendsto_atTop.2 fun M => ?_
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (X₀.anchors_diverge.eventually_ge_atTop M)
      refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
      change M ≤ (t q).workingAnchor
      rw [(ht q).workingAnchor_eq, V.same_anchor]
      exact hN₀ (q + q₀) (by omega)
    · intro i j u hu
      change (t i).geometry.commonStart < u at hu
      rw [(ht i).geom_commonStart] at hu
      have H := U.estimate (i + q₀) (UC.first_after.trans (hfirst i))
      have h1 := (H.first_bounds j u (by linarith)).1
      change (t i).path.referenceLog j u ≤ 2 * deriv ((t i).path.referenceLog j) u
      rw [(ht i).path_referenceLog]
      unfold FreePath.rate at h1
      linarith
  · -- StrictMono σ
    exact hσ₀.comp (fun _ _ h => Nat.add_lt_add_right h q₀)
  · -- ∀ q, 0 ≤ lead q
    exact fun q => Nat.cast_nonneg (q + q₀)
  · -- Tendsto lead atTop atTop
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge M
    refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
    have h1 : (N₀ : ℝ) ≤ ((q + q₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ q + q₀)
    exact hN₀.trans h1
  · -- ∀ q, (I.test q).path.anchor = (I.test q).workingAnchor
    exact fun q => ((ht q).path_anchor).trans ((ht q).workingAnchor_eq).symm
  · -- Target hit at workingAnchor + lead q
    intro q
    have hcenter : (t q).workingAnchor + lead q = aimedCenter X₀ (q + q₀) := by
      change (t q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
      rw [(ht q).workingAnchor_eq, V.same_anchor]
      rfl
    funext j
    change (t q).input (((t q).workingAnchor + lead q : ℝ) : ℂ) j = (T.point (σ q) j : ℂ)
    unfold PacketTest.input
    rw [hcenter, (ht q).ord_value, (ht q).path_freeLog, V.same_free]
    refine Fin.addCases ?_ ?_ j
    · intro j₀
      rw [Fin.append_left]
      unfold aimedOrdinary
      rw [expInterpolant_anchor]
    · intro l
      rw [Fin.append_right]
      let Q := σ₀ (q + q₀)
      have hhit : (X₀.path (q + q₀)).freeLog ((aimedCenter X₀ (q + q₀) : ℝ) : ℂ) l =
          ((Real.log (T.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) :=
        hX₀_hit (q + q₀) l
      have hlog_eq : ((Real.log (T.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) =
          (T.logarithm Q (F.freeNode l)).value := by
        apply Complex.ext
        · rw [Complex.ofReal_re, T.flag_scale Q (F.freeNode l), Real.log_exp]
        · rw [Complex.ofReal_im, T.logarithm_real Q (F.freeNode l)]
      have hflag := (X.core.flag_identity true T.firstBand (T.lift Q)
        (fun i => (T.point Q i : ℂ)) (T.logarithm Q) (T.background Q)).1 l
      rw [hhit, hlog_eq]
      exact hflag
  · -- Lift identity
    intro q
    rw [(ht q).ev_lift]
    show flagBandLift (t q).path X.core.firstBand = T.lift (σ q)
    rw [T.lift_real]
    unfold flagBandLift
    rw [if_pos X.core.firstBand_zero, X.realLift_frame]
  · -- SlowStrips
    intro _backstep
    let C_deriv : ℝ :=
      2 * max Kb 0 * Real.exp (seedRate (X.plan R).working ^ 2) * (1 + seedRate (X.plan R).working)
    let slope : ℕ → ℝ := fun q => C_deriv * aimedRate (X.plan R).working X₀ (q + q₀)
    have hden_top : Tendsto (fun q : ℕ => 1 + |aimedCenter X₀ (q + q₀)|) atTop atTop := by
      refine tendsto_atTop.2 fun M => ?_
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (X₀.anchors_diverge.eventually_ge_atTop M)
      refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
      have ha := hN₀ (q + q₀) (by omega)
      have hq0 : (0 : ℝ) ≤ ((q + q₀ : ℕ) : ℝ) := Nat.cast_nonneg _
      have ha' : M ≤ aimedCenter X₀ (q + q₀) := by dsimp [aimedCenter]; linarith
      have hle : aimedCenter X₀ (q + q₀) ≤ |aimedCenter X₀ (q + q₀)| := le_abs_self _
      linarith
    have hrate_zero : Tendsto (fun q => aimedRate (X.plan R).working X₀ (q + q₀)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden_top
    have hslope_zero : Tendsto slope atTop (𝓝 0) := by
      simpa only [mul_zero] using hrate_zero.const_mul C_deriv
    refine ⟨1, slope, one_pos, hslope_zero, fun q z _ him => ?_⟩
    refine ⟨by change z ∈ (t q).ordinary.domain; rw [(ht q).ord_domain]; exact him, ?_⟩
    change ‖deriv (t q).ordinary.value z‖ ≤ C_deriv * aimedRate (X.plan R).working X₀ (q + q₀)
    rw [(ht q).ord_value]
    exact norm_deriv_expInterpolant_le b
      (fun j => T.point (σ₀ (q + q₀)) (Fin.castAdd k j))
      (aimedRate_pos (X.plan R).working X₀ (q + q₀)) (aimedRate_le (X.plan R).working X₀ (q + q₀))
      (fun j => (hKb _ (T.ordinary_range (σ₀ (q + q₀))) j).1)
      (aimedCenter X₀ (q + q₀)) him


private theorem suppliedFree_aimedTestsIn_construct
    (X : FrameDispersal E) {p : ℕ} (M : Fin p → Fin n → ℝ)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working)
    (hT : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ (σ : ℕ → ℕ) (lead : ℕ → ℝ) (I : ControlledPacketTests F b (X.plan R).working ℕ)
      (Ev : ∀ q, PacketEvaluation X.core (I.test q)),
      SuppliedFreeFamily X I Ev ∧ StrictMono σ ∧ (∀ q, 0 ≤ lead q) ∧
      Tendsto lead atTop atTop ∧
      (∀ q, (I.test q).path.anchor = (I.test q).workingAnchor) ∧
      (∀ q, (I.test q).input (((I.test q).workingAnchor + lead q : ℝ) : ℂ) =
        fun j => (T.point (σ q) j : ℂ)) ∧
      (∀ q, (Ev q).lift true X.core.firstBand = T.lift (σ q)) ∧
      (∀ backstep : ℝ, ∃ (width : ℝ) (slope : ℕ → ℝ), 0 < width ∧ Tendsto slope atTop (𝓝 0) ∧
        ∀ q (z : ℂ), (I.test q).workingAnchor - backstep ≤ z.re → |z.im| < width →
          z ∈ (I.test q).ordinary.domain ∧ ‖deriv (I.test q).ordinary.value z‖ ≤ slope q) ∧
      ∀ q z, OrdinaryConstraint b M ((I.test q).ordinary.value z) := by
  classical
  have hB0 : 0 < seedBackstep (X.plan R).working := seedBackstep_pos (X.plan R).working
  have hB2 : seedBackstep (X.plan R).working / 2 = (X.plan R).working.backstep + 3 := by
    unfold seedBackstep; ring
  have hbs := (X.plan R).working.backstep_nonnegative
  obtain ⟨σ₀, A', hA', X₀, hσ₀, _, hX₀_glob, hX₀_dom, hX₀_hit⟩ :=
    exists_aimedPaths T.flag T.flag_saturated X.nodes_pos (seedBackstep (X.plan R).working) hB0
  obtain ⟨P, hP⟩ := exists_aimedChartPaths X R T σ₀ X₀
  obtain ⟨Sup, hSup⟩ := chartVariationSupply_of_aimedPaths X R T σ₀ hA' X₀ hX₀_dom P hP
  set N := (X.plan R).working.jetOrder + (X.plan R).working.taylorOrder
  obtain ⟨J, hJ, hU⟩ := Packages.flag_path_estimates_proof hA' hB0.le X₀ N
  have hJ1 : 1 ≤ J := by omega
  obtain ⟨V, hVw, hVp, hVf, hVd⟩ := Sup.variations J
  obtain ⟨U⟩ := hU V
  obtain ⟨UC, hUC⟩ := AimedContours.exists_uniformContours_seed U hB0
    (X.plan R).working.minimumSideWeight 2 (X.plan R).working.minimumSideWeight_positive
    ⟨le_rfl, by norm_num⟩ (aimedCeiling (X.plan R).working) (aimedCeiling_pos (X.plan R).working)
    hA' (by omega)
  obtain ⟨qBase, TfBase, hBaseFirst, hBaseKind, hBaseForward, hBaseGeometry⟩ :=
    exists_aimedControlledFamily_geometry X R T σ₀ hA' X₀ hX₀_glob P hP Sup hSup
      hJ1 V hVw hVp hVf hVd U UC hUC
  have hBaseRooms : ∀ i, ChartTestRooms E (TfBase.test i) := fun i =>
    (hBaseGeometry i).1.rooms
  obtain ⟨Hc, hHc_cmp, hHc⟩ := X.family_coverage R TfBase hBaseRooms
  obtain ⟨qCore, hCore⟩ := aimed_tail_ready V hA' hJ1 Hc
    (fun e he => standardKind_of_chartComparison (hHc_cmp e he))
  let shift := qCore
  set q₀ := shift + qBase with hq₀
  let Tf := TfBase.reindex (fun i : ℕ => i + shift)
  let t := Tf.test
  set Th := Tf.threshold with hTh
  have hThk : ∀ e ∈ Th.comparisons, StandardKind e.1 := hBaseKind
  have hfirst : ∀ i, UC.first ≤ i + q₀ := fun i => by dsimp [q₀]; omega
  have hgeo : ∀ i,
      let q := i + q₀
      let t := Tf.test i
      AimedGeometrySpec X R T σ₀ X₀ UC q t ∧
      (∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z) ∧
      (∃ (hs' : (V.path q).start ≤ (V.path q).anchor - (X.plan R).working.backstep)
        (hsa' : (V.path q).anchor - (X.plan R).working.backstep < (V.path q).anchor),
        t.path = FreePath.withStart (V.path q)
          ((V.path q).anchor - (X.plan R).working.backstep) hs' hsa') ∧
      ∃ Cx : ChartPathContext E t.path t.ordinary.value, Cx.region = Sup.region q ∧
        ∀ sign j, t.geometry.determination sign j =
          chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open
            Cx.analytic := by
    intro i
    simpa only [Tf, ControlledPacketTests.reindex, q₀, Nat.add_assoc]
      using hBaseGeometry (i + shift)
  have hmem : ∀ i, ∃ Ev : PacketEvaluation X.core (t i),
      AimedMemberSpec X R T σ₀ X₀ UC (i + q₀) (t i) Ev := by
    intro i
    obtain ⟨g, hlog, -, Cx, -, hdet⟩ := hgeo i
    have hready : ∀ sign j z, z ∈ ((t i).geometry.room sign j).domain →
        Hc.Ready (t i).path z.re := by
      intro sign j z hz e he
      have hre := hz.1
      rw [(t i).geometry.common_start sign j, g.geom_commonStart] at hre
      rw [rateExpression_eval_eq_of_referenceLog g.path_referenceLog g.path_anchor]
      exact hCore (i + q₀) (by dsimp [q₀, shift]; omega) z.re (by
        change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < z.re
        linarith) e he
    obtain ⟨Ev, hEvl, hEvc⟩ := X.chart_evaluation (X.ordinary_chart R) (t i)
      Cx.region_open Cx.analytic Cx.smallest_free hdet hlog Hc (hHc (i + shift)) hready
    exact ⟨Ev, aimedMemberSpec_of_geometry X R T σ₀ X₀ UC (i + q₀) (t i) Ev g hEvl hEvc⟩
  choose Ev ht using hmem
  obtain ⟨Kb, _, hKb⟩ := ordinaryRoom_bounded (X.plan R).working.ordinary
  let σ : ℕ → ℕ := fun q => σ₀ (q + q₀)
  let lead : ℕ → ℝ := fun q => ((q + q₀ : ℕ) : ℝ)
  refine ⟨σ, lead, Tf, Ev, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- SuppliedFreeFamily X Tf Ev
    refine ⟨fun q => (ht q).chart_bg_eval, fun q => (ht q).supplied_test,
      fun q => (ht q).follows_free, ?_, ?_, ⟨?_⟩, ?_, ?_, fun q => (ht q).rooms⟩
    · refine ControlledPacketTests.UniformForwardThresholds.clockFree fun H hH bk hbk => ?_
      have hHk : ∀ e ∈ H.comparisons, StandardKind e.1 := by
        intro e he
        obtain ⟨t', ht', heq⟩ := hH e he
        rw [heq]
        exact hThk t' ht'
      obtain ⟨q₃, hq₃⟩ := aimed_tail_ready V hA' hJ1 H hHk
      refine ⟨q₃, fun i hi u hu e he => ?_⟩
      change (t i).workingAnchor - bk ≤ u at hu
      change e.2 ≤ e.1.eval (t i).path u
      rw [rateExpression_eval_eq_of_referenceLog (ht i).path_referenceLog (ht i).path_anchor]
      rw [(ht i).workingAnchor_eq] at hu
      exact hq₃ (i + q₀) (by omega) u (by
        change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < u
        linarith) e he
    · exact fun e he => Or.inl (standardKind_clockFree (hThk e he))
    · exact
        { start := 0
          start_bound := fun i => by
            have hstrong : (t i).geometry.commonStart ≤ max (t i).path.start 0 := by
              rw [(ht i).geom_commonStart, (ht i).path_start]
              exact le_max_left _ _
            exact le_trans hstrong (max_le_max (le_max_left _ _) le_rfl)
          path_bound := fun i => by
            change (t i).path.start ≤ max ((t i).workingAnchor - (X.plan R).working.backstep) 0
            rw [(ht i).path_start, (ht i).workingAnchor_eq]
            exact le_trans (by linarith) (le_max_left _ _)
          polylogPower := UC.polylogPower
          polylog_bound := fun i => (ht i).geom_polylog
          bufferPower := max UC.bufferPower 6
          buffer_bound := fun i => (ht i).geom_buffer
          sideWeight := max (X.plan R).working.minimumSideWeight (AimedContours.dominanceWeight F)
          side_weight_bound := fun i => le_of_eq (ht i).geom_sideWeight
          epsilon := aimedCeiling (X.plan R).working
          epsilon_positive := aimedCeiling_pos (X.plan R).working
          epsilon_fixed := fun i j => (ht i).geom_epsilon j }
    · refine tendsto_atTop.2 fun M => ?_
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (X₀.anchors_diverge.eventually_ge_atTop M)
      refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
      change M ≤ (t q).workingAnchor
      rw [(ht q).workingAnchor_eq, V.same_anchor]
      exact hN₀ (q + q₀) (by omega)
    · intro i j u hu
      change (t i).geometry.commonStart < u at hu
      rw [(ht i).geom_commonStart] at hu
      have H := U.estimate (i + q₀) (UC.first_after.trans (hfirst i))
      have h1 := (H.first_bounds j u (by linarith)).1
      change (t i).path.referenceLog j u ≤ 2 * deriv ((t i).path.referenceLog j) u
      rw [(ht i).path_referenceLog]
      unfold FreePath.rate at h1
      linarith
  · -- StrictMono σ
    exact hσ₀.comp (fun _ _ h => Nat.add_lt_add_right h q₀)
  · -- ∀ q, 0 ≤ lead q
    exact fun q => Nat.cast_nonneg (q + q₀)
  · -- Tendsto lead atTop atTop
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge M
    refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
    have h1 : (N₀ : ℝ) ≤ ((q + q₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ q + q₀)
    exact hN₀.trans h1
  · -- ∀ q, (I.test q).path.anchor = (I.test q).workingAnchor
    exact fun q => ((ht q).path_anchor).trans ((ht q).workingAnchor_eq).symm
  · -- Target hit at workingAnchor + lead q
    intro q
    have hcenter : (t q).workingAnchor + lead q = aimedCenter X₀ (q + q₀) := by
      change (t q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
      rw [(ht q).workingAnchor_eq, V.same_anchor]
      rfl
    funext j
    change (t q).input (((t q).workingAnchor + lead q : ℝ) : ℂ) j = (T.point (σ q) j : ℂ)
    unfold PacketTest.input
    rw [hcenter, (ht q).ord_value, (ht q).path_freeLog, V.same_free]
    refine Fin.addCases ?_ ?_ j
    · intro j₀
      rw [Fin.append_left]
      unfold aimedOrdinary
      rw [expInterpolant_anchor]
    · intro l
      rw [Fin.append_right]
      let Q := σ₀ (q + q₀)
      have hhit : (X₀.path (q + q₀)).freeLog ((aimedCenter X₀ (q + q₀) : ℝ) : ℂ) l =
          ((Real.log (T.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) :=
        hX₀_hit (q + q₀) l
      have hlog_eq : ((Real.log (T.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) =
          (T.logarithm Q (F.freeNode l)).value := by
        apply Complex.ext
        · rw [Complex.ofReal_re, T.flag_scale Q (F.freeNode l), Real.log_exp]
        · rw [Complex.ofReal_im, T.logarithm_real Q (F.freeNode l)]
      have hflag := (X.core.flag_identity true T.firstBand (T.lift Q)
        (fun i => (T.point Q i : ℂ)) (T.logarithm Q) (T.background Q)).1 l
      rw [hhit, hlog_eq]
      exact hflag
  · -- Lift identity
    intro q
    rw [(ht q).ev_lift]
    show flagBandLift (t q).path X.core.firstBand = T.lift (σ q)
    rw [T.lift_real]
    unfold flagBandLift
    rw [if_pos X.core.firstBand_zero, X.realLift_frame]
  · -- SlowStrips
    intro _backstep
    let C_deriv : ℝ :=
      2 * max Kb 0 * Real.exp (seedRate (X.plan R).working ^ 2) * (1 + seedRate (X.plan R).working)
    let slope : ℕ → ℝ := fun q => C_deriv * aimedRate (X.plan R).working X₀ (q + q₀)
    have hden_top : Tendsto (fun q : ℕ => 1 + |aimedCenter X₀ (q + q₀)|) atTop atTop := by
      refine tendsto_atTop.2 fun M => ?_
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (X₀.anchors_diverge.eventually_ge_atTop M)
      refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
      have ha := hN₀ (q + q₀) (by omega)
      have hq0 : (0 : ℝ) ≤ ((q + q₀ : ℕ) : ℝ) := Nat.cast_nonneg _
      have ha' : M ≤ aimedCenter X₀ (q + q₀) := by dsimp [aimedCenter]; linarith
      have hle : aimedCenter X₀ (q + q₀) ≤ |aimedCenter X₀ (q + q₀)| := le_abs_self _
      linarith
    have hrate_zero : Tendsto (fun q => aimedRate (X.plan R).working X₀ (q + q₀)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden_top
    have hslope_zero : Tendsto slope atTop (𝓝 0) := by
      simpa only [mul_zero] using hrate_zero.const_mul C_deriv
    refine ⟨1, slope, one_pos, hslope_zero, fun q z _ him => ?_⟩
    refine ⟨by change z ∈ (t q).ordinary.domain; rw [(ht q).ord_domain]; exact him, ?_⟩
    change ‖deriv (t q).ordinary.value z‖ ≤ C_deriv * aimedRate (X.plan R).working X₀ (q + q₀)
    rw [(ht q).ord_value]
    exact norm_deriv_expInterpolant_le b
      (fun j => T.point (σ₀ (q + q₀)) (Fin.castAdd k j))
      (aimedRate_pos (X.plan R).working X₀ (q + q₀)) (aimedRate_le (X.plan R).working X₀ (q + q₀))
      (fun j => (hKb _ (T.ordinary_range (σ₀ (q + q₀))) j).1)
      (aimedCenter X₀ (q + q₀)) him
  · intro q z
    rw [(ht q).ord_value]
    unfold aimedOrdinary
    exact aimedExpInterpolant_constraint b _ M (hT (σ q)) _ _ z

/- Proof sketch. The proof of `suppliedFree_aimedTests` above, unchanged; in addition, the ordinary
tests are the interpolants `expInterpolant b x_q δ_q τ_q` with `x_q` the ordinary part of the
target `T.point (σ q)` (the `ord_value` field of the member specification), and
`expInterpolant b x δ a z j - b j = (x j - b j) * Complex.exp (-((δ : ℂ) * (z - a)) ^ 2)`
(Interpolant.lean), so every equation `∑ i, M e i (w i − b i) = 0` holds at their values: it is
the equation at the target's ordinary part (`hT (σ q)`) times that scalar.
Source: 02-flags.tex:288–336; 04-calculus.tex:704–790; 05-elimination.tex:724–727. -/
/-- Aimed families of selected chart tests through targets whose ordinary parts lie in a real
affine ordinary subspace through the germ point, with ordinary tests in that subspace.
Source: 02-flags.tex:288–336,429–487; 03-separation.tex:911–919,1211–1299,1335–1392;
04-calculus.tex:704–790; 05-elimination.tex:724–727. -/
theorem suppliedFree_aimedTestsIn (X : FrameDispersal E) {p : ℕ}
    (M : Fin p → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working)
    (hT : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ (σ : ℕ → ℕ) (lead : ℕ → ℝ) (I : ControlledPacketTests F b (X.plan R).working ℕ)
      (Ev : ∀ q, PacketEvaluation X.core (I.test q)),
      SuppliedFreeFamily X I Ev ∧ StrictMono σ ∧ (∀ q, 0 ≤ lead q) ∧
      Tendsto lead atTop atTop ∧
      (∀ q, (I.test q).path.anchor = (I.test q).workingAnchor) ∧
      (∀ q, (I.test q).input (((I.test q).workingAnchor + lead q : ℝ) : ℂ) =
        fun j => (T.point (σ q) j : ℂ)) ∧
      (∀ q, (Ev q).lift true X.core.firstBand = T.lift (σ q)) ∧
      (∀ backstep : ℝ, ∃ (width : ℝ) (slope : ℕ → ℝ), 0 < width ∧ Tendsto slope atTop (𝓝 0) ∧
        ∀ q (z : ℂ), (I.test q).workingAnchor - backstep ≤ z.re → |z.im| < width →
          z ∈ (I.test q).ordinary.domain ∧ ‖deriv (I.test q).ordinary.value z‖ ≤ slope q) ∧
      ∀ q z, OrdinaryConstraint b M ((I.test q).ordinary.value z) := by
  exact suppliedFree_aimedTestsIn_construct X M R T hT

private theorem suppliedFree_aimedTestsProfile_construct (X : FrameDispersal E) {p : ℕ}
    (M : Fin p → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working)
    (hT : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ (σ : ℕ → ℕ) (lead : ℕ → ℝ) (I : ControlledPacketTests F b (X.plan R).working ℕ)
      (Ev : ∀ q, PacketEvaluation X.core (I.test q)),
      SuppliedFreeFamily X I Ev ∧ StrictMono σ ∧ (∀ q, 0 ≤ lead q) ∧
      Tendsto lead atTop atTop ∧
      (∀ q, (I.test q).path.anchor = (I.test q).workingAnchor) ∧
      (∀ q, (I.test q).input (((I.test q).workingAnchor + lead q : ℝ) : ℂ) =
        fun j => (T.point (σ q) j : ℂ)) ∧
      (∀ q, (Ev q).lift true X.core.firstBand = T.lift (σ q)) ∧
      (∀ backstep : ℝ, ∃ (width : ℝ) (slope : ℕ → ℝ), 0 < width ∧ Tendsto slope atTop (𝓝 0) ∧
        ∀ q (z : ℂ), (I.test q).workingAnchor - backstep ≤ z.re → |z.im| < width →
          z ∈ (I.test q).ordinary.domain ∧ ‖deriv (I.test q).ordinary.value z‖ ≤ slope q) ∧
      (∀ q z, OrdinaryConstraint b M ((I.test q).ordinary.value z)) ∧
      Hilbert16.PacketCalculus.TestsValueOffsetProfile I
        (fun q i => T.point (σ q) (Fin.castAdd k i))
        (fun q => (I.test q).workingAnchor + lead q) := by
  classical
  have hB0 : 0 < seedBackstep (X.plan R).working := seedBackstep_pos (X.plan R).working
  have hB2 : seedBackstep (X.plan R).working / 2 = (X.plan R).working.backstep + 3 := by
    unfold seedBackstep; ring
  have hbs := (X.plan R).working.backstep_nonnegative
  obtain ⟨σ₀, A', hA', X₀, hσ₀, _, hX₀_glob, hX₀_dom, hX₀_hit⟩ :=
    exists_aimedPaths T.flag T.flag_saturated X.nodes_pos (seedBackstep (X.plan R).working) hB0
  obtain ⟨P, hP⟩ := exists_aimedChartPaths X R T σ₀ X₀
  obtain ⟨Sup, hSup⟩ := chartVariationSupply_of_aimedPaths X R T σ₀ hA' X₀ hX₀_dom P hP
  set N := (X.plan R).working.jetOrder + (X.plan R).working.taylorOrder
  obtain ⟨J, hJ, hU⟩ := Packages.flag_path_estimates_proof hA' hB0.le X₀ N
  have hJ1 : 1 ≤ J := by omega
  obtain ⟨V, hVw, hVp, hVf, hVd⟩ := Sup.variations J
  obtain ⟨U⟩ := hU V
  obtain ⟨UC, hUC⟩ := AimedContours.exists_uniformContours_seed U hB0
    (X.plan R).working.minimumSideWeight 2 (X.plan R).working.minimumSideWeight_positive
    ⟨le_rfl, by norm_num⟩ (aimedCeiling (X.plan R).working) (aimedCeiling_pos (X.plan R).working)
    hA' (by omega)
  obtain ⟨qBase, TfBase, hBaseFirst, hBaseKind, hBaseForward, hBaseGeometry⟩ :=
    exists_aimedControlledFamily_geometry X R T σ₀ hA' X₀ hX₀_glob P hP Sup hSup
      hJ1 V hVw hVp hVf hVd U UC hUC
  have hBaseRooms : ∀ i, ChartTestRooms E (TfBase.test i) := fun i =>
    (hBaseGeometry i).1.rooms
  obtain ⟨Hc, hHc_cmp, hHc⟩ := X.family_coverage R TfBase hBaseRooms
  obtain ⟨qCore, hCore⟩ := aimed_tail_ready V hA' hJ1 Hc
    (fun e he => standardKind_of_chartComparison (hHc_cmp e he))
  set L : ℝ := 0 with hL_def
  obtain ⟨qAnchor, hAnchor⟩ := eventually_atTop.1
    ((Hilbert16.FlagPaths.tendsto_anchorOf V).eventually_ge_atTop
      (max L (2 * seedRate (X.plan R).working)))
  let shift := max (qCore) qAnchor
  set q₀ := shift + qBase with hq₀
  let Tf := TfBase.reindex (fun i : ℕ => i + shift)
  let t := Tf.test
  set Th := Tf.threshold with hTh
  have hThk : ∀ e ∈ Th.comparisons, StandardKind e.1 := hBaseKind
  have hfirst : ∀ i, UC.first ≤ i + q₀ := fun i => by dsimp [q₀]; omega
  have hlate : ∀ i, max L (2 * seedRate (X.plan R).working) ≤
      (V.path (i + q₀)).anchor := by
    intro i
    simpa [Hilbert16.FlagPaths.anchorOf] using
      hAnchor (i + q₀) (by dsimp [q₀, shift]; omega)
  have hgeo : ∀ i,
      let q := i + q₀
      let t := Tf.test i
      AimedGeometrySpec X R T σ₀ X₀ UC q t ∧
      (∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z) ∧
      (∃ (hs' : (V.path q).start ≤ (V.path q).anchor - (X.plan R).working.backstep)
        (hsa' : (V.path q).anchor - (X.plan R).working.backstep < (V.path q).anchor),
        t.path = FreePath.withStart (V.path q)
          ((V.path q).anchor - (X.plan R).working.backstep) hs' hsa') ∧
      ∃ Cx : ChartPathContext E t.path t.ordinary.value, Cx.region = Sup.region q ∧
        ∀ sign j, t.geometry.determination sign j =
          chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open
            Cx.analytic := by
    intro i
    simpa only [Tf, ControlledPacketTests.reindex, q₀, Nat.add_assoc]
      using hBaseGeometry (i + shift)
  have hmem : ∀ i, ∃ Ev : PacketEvaluation X.core (t i),
      AimedMemberSpec X R T σ₀ X₀ UC (i + q₀) (t i) Ev := by
    intro i
    obtain ⟨g, hlog, -, Cx, -, hdet⟩ := hgeo i
    have hready : ∀ sign j z, z ∈ ((t i).geometry.room sign j).domain →
        Hc.Ready (t i).path z.re := by
      intro sign j z hz e he
      have hre := hz.1
      rw [(t i).geometry.common_start sign j, g.geom_commonStart] at hre
      rw [rateExpression_eval_eq_of_referenceLog g.path_referenceLog g.path_anchor]
      exact hCore (i + q₀) (by dsimp [q₀, shift]; omega) z.re (by
        change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < z.re
        linarith) e he
    obtain ⟨Ev, hEvl, hEvc⟩ := X.chart_evaluation (X.ordinary_chart R) (t i)
      Cx.region_open Cx.analytic Cx.smallest_free hdet hlog Hc (hHc (i + shift)) hready
    exact ⟨Ev, aimedMemberSpec_of_geometry X R T σ₀ X₀ UC (i + q₀) (t i) Ev g hEvl hEvc⟩
  choose Ev ht using hmem
  obtain ⟨Kb, _, hKb⟩ := ordinaryRoom_bounded (X.plan R).working.ordinary
  let σ : ℕ → ℕ := fun q => σ₀ (q + q₀)
  let lead : ℕ → ℝ := fun q => ((q + q₀ : ℕ) : ℝ)
  refine ⟨σ, lead, Tf, Ev, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- SuppliedFreeFamily X Tf Ev
    refine ⟨fun q => (ht q).chart_bg_eval, fun q => (ht q).supplied_test,
      fun q => (ht q).follows_free, ?_, ?_, ⟨?_⟩, ?_, ?_, fun q => (ht q).rooms⟩
    · refine ControlledPacketTests.UniformForwardThresholds.clockFree fun H hH bk hbk => ?_
      have hHk : ∀ e ∈ H.comparisons, StandardKind e.1 := by
        intro e he
        obtain ⟨t', ht', heq⟩ := hH e he
        rw [heq]
        exact hThk t' ht'
      obtain ⟨q₃, hq₃⟩ := aimed_tail_ready V hA' hJ1 H hHk
      refine ⟨q₃, fun i hi u hu e he => ?_⟩
      change (t i).workingAnchor - bk ≤ u at hu
      change e.2 ≤ e.1.eval (t i).path u
      rw [rateExpression_eval_eq_of_referenceLog (ht i).path_referenceLog (ht i).path_anchor]
      rw [(ht i).workingAnchor_eq] at hu
      exact hq₃ (i + q₀) (by omega) u (by
        change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < u
        linarith) e he
    · exact fun e he => Or.inl (standardKind_clockFree (hThk e he))
    · exact
        { start := 0
          start_bound := fun i => by
            have hstrong : (t i).geometry.commonStart ≤ max (t i).path.start 0 := by
              rw [(ht i).geom_commonStart, (ht i).path_start]
              exact le_max_left _ _
            exact le_trans hstrong (max_le_max (le_max_left _ _) le_rfl)
          path_bound := fun i => by
            change (t i).path.start ≤ max ((t i).workingAnchor - (X.plan R).working.backstep) 0
            rw [(ht i).path_start, (ht i).workingAnchor_eq]
            exact le_trans (by linarith) (le_max_left _ _)
          polylogPower := UC.polylogPower
          polylog_bound := fun i => (ht i).geom_polylog
          bufferPower := max UC.bufferPower 6
          buffer_bound := fun i => (ht i).geom_buffer
          sideWeight := max (X.plan R).working.minimumSideWeight (AimedContours.dominanceWeight F)
          side_weight_bound := fun i => le_of_eq (ht i).geom_sideWeight
          epsilon := aimedCeiling (X.plan R).working
          epsilon_positive := aimedCeiling_pos (X.plan R).working
          epsilon_fixed := fun i j => (ht i).geom_epsilon j }
    · refine tendsto_atTop.2 fun M => ?_
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (X₀.anchors_diverge.eventually_ge_atTop M)
      refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
      change M ≤ (t q).workingAnchor
      rw [(ht q).workingAnchor_eq, V.same_anchor]
      exact hN₀ (q + q₀) (by omega)
    · intro i j u hu
      change (t i).geometry.commonStart < u at hu
      rw [(ht i).geom_commonStart] at hu
      have H := U.estimate (i + q₀) (UC.first_after.trans (hfirst i))
      have h1 := (H.first_bounds j u (by linarith)).1
      change (t i).path.referenceLog j u ≤ 2 * deriv ((t i).path.referenceLog j) u
      rw [(ht i).path_referenceLog]
      unfold FreePath.rate at h1
      linarith
  · -- StrictMono σ
    exact hσ₀.comp (fun _ _ h => Nat.add_lt_add_right h q₀)
  · -- ∀ q, 0 ≤ lead q
    exact fun q => Nat.cast_nonneg (q + q₀)
  · -- Tendsto lead atTop atTop
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge M
    refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
    have h1 : (N₀ : ℝ) ≤ ((q + q₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ q + q₀)
    exact hN₀.trans h1
  · -- ∀ q, (I.test q).path.anchor = (I.test q).workingAnchor
    exact fun q => ((ht q).path_anchor).trans ((ht q).workingAnchor_eq).symm
  · -- Target hit at workingAnchor + lead q
    intro q
    have hcenter : (t q).workingAnchor + lead q = aimedCenter X₀ (q + q₀) := by
      change (t q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
      rw [(ht q).workingAnchor_eq, V.same_anchor]
      rfl
    funext j
    change (t q).input (((t q).workingAnchor + lead q : ℝ) : ℂ) j = (T.point (σ q) j : ℂ)
    unfold PacketTest.input
    rw [hcenter, (ht q).ord_value, (ht q).path_freeLog, V.same_free]
    refine Fin.addCases ?_ ?_ j
    · intro j₀
      rw [Fin.append_left]
      unfold aimedOrdinary
      rw [expInterpolant_anchor]
    · intro l
      rw [Fin.append_right]
      let Q := σ₀ (q + q₀)
      have hhit : (X₀.path (q + q₀)).freeLog ((aimedCenter X₀ (q + q₀) : ℝ) : ℂ) l =
          ((Real.log (T.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) :=
        hX₀_hit (q + q₀) l
      have hlog_eq : ((Real.log (T.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) =
          (T.logarithm Q (F.freeNode l)).value := by
        apply Complex.ext
        · rw [Complex.ofReal_re, T.flag_scale Q (F.freeNode l), Real.log_exp]
        · rw [Complex.ofReal_im, T.logarithm_real Q (F.freeNode l)]
      have hflag := (X.core.flag_identity true T.firstBand (T.lift Q)
        (fun i => (T.point Q i : ℂ)) (T.logarithm Q) (T.background Q)).1 l
      rw [hhit, hlog_eq]
      exact hflag
  · -- Lift identity
    intro q
    rw [(ht q).ev_lift]
    show flagBandLift (t q).path X.core.firstBand = T.lift (σ q)
    rw [T.lift_real]
    unfold flagBandLift
    rw [if_pos X.core.firstBand_zero, X.realLift_frame]
  · -- SlowStrips
    intro _backstep
    let C_deriv : ℝ :=
      2 * max Kb 0 * Real.exp (seedRate (X.plan R).working ^ 2) * (1 + seedRate (X.plan R).working)
    let slope : ℕ → ℝ := fun q => C_deriv * aimedRate (X.plan R).working X₀ (q + q₀)
    have hden_top : Tendsto (fun q : ℕ => 1 + |aimedCenter X₀ (q + q₀)|) atTop atTop := by
      refine tendsto_atTop.2 fun M => ?_
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (X₀.anchors_diverge.eventually_ge_atTop M)
      refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
      have ha := hN₀ (q + q₀) (by omega)
      have hq0 : (0 : ℝ) ≤ ((q + q₀ : ℕ) : ℝ) := Nat.cast_nonneg _
      have ha' : M ≤ aimedCenter X₀ (q + q₀) := by dsimp [aimedCenter]; linarith
      have hle : aimedCenter X₀ (q + q₀) ≤ |aimedCenter X₀ (q + q₀)| := le_abs_self _
      linarith
    have hrate_zero : Tendsto (fun q => aimedRate (X.plan R).working X₀ (q + q₀)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden_top
    have hslope_zero : Tendsto slope atTop (𝓝 0) := by
      simpa only [mul_zero] using hrate_zero.const_mul C_deriv
    refine ⟨1, slope, one_pos, hslope_zero, fun q z _ him => ?_⟩
    refine ⟨by change z ∈ (t q).ordinary.domain; rw [(ht q).ord_domain]; exact him, ?_⟩
    change ‖deriv (t q).ordinary.value z‖ ≤ C_deriv * aimedRate (X.plan R).working X₀ (q + q₀)
    rw [(ht q).ord_value]
    exact norm_deriv_expInterpolant_le b
      (fun j => T.point (σ₀ (q + q₀)) (Fin.castAdd k j))
      (aimedRate_pos (X.plan R).working X₀ (q + q₀)) (aimedRate_le (X.plan R).working X₀ (q + q₀))
      (fun j => (hKb _ (T.ordinary_range (σ₀ (q + q₀))) j).1)
      (aimedCenter X₀ (q + q₀)) him
  · intro q z
    rw [(ht q).ord_value]
    unfold aimedOrdinary
    exact aimedExpInterpolant_constraint b _ M (hT (σ q)) _ _ z
  · -- value-offset profile: the ordinary tests are `b + φ (x − b)` with the centred Gaussian `φ`
    -- of rate `aimedRate`, which is at most one half because the anchors exceed `2 seedRate`
    have hδhalf : ∀ q, aimedRate (X.plan R).working X₀ (q + q₀) ≤ 1 / 2 := by
      intro q
      have h1 : 2 * seedRate (X.plan R).working ≤ (V.path (q + q₀)).anchor :=
        (le_max_right L (2 * seedRate (X.plan R).working)).trans (hlate q)
      rw [V.same_anchor] at h1
      have h4 : 2 * seedRate (X.plan R).working ≤ aimedCenter X₀ (q + q₀) := by
        unfold aimedCenter
        have h5 : (0 : ℝ) ≤ ((q + q₀ : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hρ := (seedRate_spec (X.plan R).working).1
      unfold aimedRate
      rw [div_le_iff₀ (by positivity)]
      linarith [le_abs_self (aimedCenter X₀ (q + q₀))]
    have hroom : ∀ (q : ℕ) (sign : Bool) (j : Fin m) (z : ℂ),
        z ∈ ((t q).geometry.room sign j).domain → |z.im| < 1 := by
      intro q sign j z hz
      have h := ((t q).room_ordinary_range hz).1
      rw [(ht q).ord_domain] at h
      exact h
    have hcen : ∀ q, (t q).workingAnchor + lead q = aimedCenter X₀ (q + q₀) := by
      intro q
      change (t q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
      rw [(ht q).workingAnchor_eq, V.same_anchor]
      rfl
    choose φ hφval hφstart hφhw hφdom hφreal using fun q =>
      exists_fullStrip_expInterpolant_test (0 : Space 1) (1 : Space 1)
        (aimedRate_pos (X.plan R).working X₀ (q + q₀)) (aimedCenter X₀ (q + q₀))
        (X.plan R).working.jetOrder ((t q).workingAnchor - (X.plan R).working.backstep)
    have hval : ∀ (q : ℕ) (z : ℂ) (j : Fin 1), (φ q).value z j =
        Complex.exp (-((aimedRate (X.plan R).working X₀ (q + q₀) : ℂ) *
          (z - (aimedCenter X₀ (q + q₀) : ℂ))) ^ 2) := by
      intro q z j
      rw [hφval q, scalar_gauss_value]
    have hreal_fun : ∀ (q : ℕ) (j : Fin 1),
        (fun w : ℝ => (((φ q).real_reference w j : ℝ) : ℂ)) =
          fun w : ℝ => ((Real.exp (-(aimedRate (X.plan R).working X₀ (q + q₀) *
            (w - aimedCenter X₀ (q + q₀))) ^ 2) : ℝ) : ℂ) := by
      intro q j
      funext w
      rw [hφreal q]
      simp
    refine ⟨φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q sign j z hz
      rw [hφdom q]
      exact hroom q sign j z hz
    · intro q
      exact (hφstart q).le
    · intro q
      show (φ q).value (((t q).workingAnchor + lead q : ℝ) : ℂ) 0 = 1
      rw [hval q, hcen q]
      simp
    · intro q sign j z hz
      rw [hval q]
      exact norm_gauss_le_two_of_small (aimedRate_pos (X.plan R).working X₀ (q + q₀)).le
        (hδhalf q) (hroom q sign j z hz)
    · intro q z i
      show (t q).ordinary.value z i = _
      rw [(ht q).ord_value, hval q]
      simp only [aimedOrdinary, expInterpolant]
      push_cast
      ring
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro M
        obtain ⟨μ, Mseed, hMseed, hseed⟩ :=
          seedJet_bounds_aimed (seedRate (X.plan R).working) 1
            (seedRate_spec (X.plan R).working).1 M
        refine ⟨{ constant := max Mseed (((M + 1).factorial : ℝ) * 3)
                  constant_positive := lt_of_lt_of_le hMseed (le_max_left _ _)
                  smallJets := fun _ => μ
                  real_jet_bound := ?_
                  positive_jet_small := ?_
                  comparison := ?_ }⟩
        · intro q j a ha u _ _
          rw [hreal_fun q j]
          have e := (hseed 0 1 (aimedCenter X₀ (q + q₀)) (aimedRate (X.plan R).working X₀ (q + q₀))
            (aimedRate_pos (X.plan R).working X₀ (q + q₀)) le_rfl (by norm_num) (by norm_num)
            a u ha).1
          simp only [zero_add, one_mul] at e
          exact e.trans (le_max_left _ _)
        · intro _ q j a ha0 ha u _ _ _
          rw [hreal_fun q j]
          have e := (hseed 0 1 (aimedCenter X₀ (q + q₀)) (aimedRate (X.plan R).working X₀ (q + q₀))
            (aimedRate_pos (X.plan R).working X₀ (q + q₀)) le_rfl (by norm_num) (by norm_num)
            a u ha).2 ha0
          simp only [zero_add, one_mul] at e
          exact e
        · intro q sign band j u v hz _
          have hv : |v| ≤ 1 := by
            have h := hroom q sign band _ hz
            have him : ((u : ℂ) + Complex.I * (v : ℂ)).im = v := by simp
            rw [him] at h
            exact h.le
          rw [hval q, hreal_fun q j]
          refine (gauss_taylor_comparison (aimedRate_pos (X.plan R).working X₀ (q + q₀))
            (hδhalf q) M u v hv).trans ?_
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · intro M
        obtain ⟨μ, Mseed, hMseed, hseed⟩ :=
          seedJet_bounds_aimed (seedRate (X.plan R).working) 1
            (seedRate_spec (X.plan R).working).1 M
        refine ⟨{ constant := max Mseed (((M + 1).factorial : ℝ) * 3)
                  constant_positive := lt_of_lt_of_le hMseed (le_max_left _ _)
                  smallJets := μ
                  real_jet_bound := ?_
                  positive_jet_small := ?_
                  comparison := ?_ }⟩
        · intro q a ha u _ _
          rw [hreal_fun q 0]
          have e := (hseed 0 1 (aimedCenter X₀ (q + q₀)) (aimedRate (X.plan R).working X₀ (q + q₀))
            (aimedRate_pos (X.plan R).working X₀ (q + q₀)) le_rfl (by norm_num) (by norm_num)
            a u ha).1
          simp only [zero_add, one_mul] at e
          exact e.trans (le_max_left _ _)
        · intro q a ha0 ha u _ _
          rw [hreal_fun q 0]
          have e := (hseed 0 1 (aimedCenter X₀ (q + q₀)) (aimedRate (X.plan R).working X₀ (q + q₀))
            (aimedRate_pos (X.plan R).working X₀ (q + q₀)) le_rfl (by norm_num) (by norm_num)
            a u ha).2 ha0
          simp only [zero_add, one_mul] at e
          exact e
        · intro q u v hz _
          have hv : |v| ≤ 1 := by
            have h : |((u : ℂ) + Complex.I * (v : ℂ)).im| < 1 := by
              have hd := hz
              rw [hφdom q] at hd
              exact hd
            have him : ((u : ℂ) + Complex.I * (v : ℂ)).im = v := by simp
            rw [him] at h
            exact h.le
          rw [hval q, hreal_fun q 0]
          refine (gauss_taylor_comparison (aimedRate_pos (X.plan R).working X₀ (q + q₀))
            (hδhalf q) M u v hv).trans ?_
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · refine ⟨{ forward_strip := ?_, room_width := ?_ }, ?_⟩
        · intro q z _ him
          rw [hφdom q]
          rwa [hφhw q] at him
        · intro q sign j z hz
          rw [hφhw q]
          exact hroom q sign j z hz
        · let C₁ : ℝ :=
            2 * max (1 : ℝ) 0 * Real.exp (seedRate (X.plan R).working ^ 2) *
              (1 + seedRate (X.plan R).working)
          refine ⟨C₁ * seedRate (X.plan R).working, ?_⟩
          intro q sign j z hz _
          have hρ := (seedRate_spec (X.plan R).working).1
          rw [hφval q]
          exact (norm_deriv_expInterpolant_le (0 : Space 1) (1 : Space 1)
            (aimedRate_pos (X.plan R).working X₀ (q + q₀))
            (aimedRate_le (X.plan R).working X₀ (q + q₀))
            (fun _ => by show |(1 : ℝ) - 0| ≤ 1; norm_num)
            (aimedCenter X₀ (q + q₀)) (hroom q sign j z hz)).trans
              (mul_le_mul_of_nonneg_left
                (aimedRate_le (X.plan R).working X₀ (q + q₀)) (by positivity))
      · intro M
        refine Hilbert16.TerminalAtlas.InitialChartData.gaussianDerivativeTaylor φ
          (fun q sign j => ((t q).geometry.room sign j).domain)
          (fun _ => 1) (fun q => aimedRate (X.plan R).working X₀ (q + q₀))
          (fun q => aimedCenter X₀ (q + q₀)) (seedRate (X.plan R).working) 1
          (fun q => (aimedRate_pos (X.plan R).working X₀ (q + q₀)).le)
          (fun q => aimedRate_le (X.plan R).working X₀ (q + q₀))
          (fun _ _ => by simp) hroom hφval (fun q => ?_) M
        simpa using hφreal q


/-- `suppliedFree_aimedTestsIn` with the value-offset profile of the aimed interpolants through the
ordinary parts of the targets, centred at the target times.
Source: 02-flags.tex:288–336,429–487; 03-separation.tex:911–919,1211–1299,1335–1392;
04-calculus.tex:704–790; 05-elimination.tex:724–727. -/
theorem suppliedFree_aimedTestsProfile (X : FrameDispersal E) {p : ℕ}
    (M : Fin p → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working)
    (hT : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ (σ : ℕ → ℕ) (lead : ℕ → ℝ) (I : ControlledPacketTests F b (X.plan R).working ℕ)
      (Ev : ∀ q, PacketEvaluation X.core (I.test q)),
      SuppliedFreeFamily X I Ev ∧ StrictMono σ ∧ (∀ q, 0 ≤ lead q) ∧
      Tendsto lead atTop atTop ∧
      (∀ q, (I.test q).path.anchor = (I.test q).workingAnchor) ∧
      (∀ q, (I.test q).input (((I.test q).workingAnchor + lead q : ℝ) : ℂ) =
        fun j => (T.point (σ q) j : ℂ)) ∧
      (∀ q, (Ev q).lift true X.core.firstBand = T.lift (σ q)) ∧
      (∀ backstep : ℝ, ∃ (width : ℝ) (slope : ℕ → ℝ), 0 < width ∧ Tendsto slope atTop (𝓝 0) ∧
        ∀ q (z : ℂ), (I.test q).workingAnchor - backstep ≤ z.re → |z.im| < width →
          z ∈ (I.test q).ordinary.domain ∧ ‖deriv (I.test q).ordinary.value z‖ ≤ slope q) ∧
      (∀ q z, OrdinaryConstraint b M ((I.test q).ordinary.value z)) ∧
      Hilbert16.PacketCalculus.TestsValueOffsetProfile I
        (fun q i => T.point (σ q) (Fin.castAdd k i))
        (fun q => (I.test q).workingAnchor + lead q) := by
  exact suppliedFree_aimedTestsProfile_construct X M R T hT

private theorem exists_aimedMemberPath (X : FrameDispersal E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (hX₀_glob : X₀.GlobalRules)
    (P : ℕ → FreePath F) (hP : AimedChartPaths X R T σ₀ X₀ P)
    (Sup : ChartVariationSupply E X₀ (aimedOrdinary T σ₀ X₀)) (hSup : Sup.path = P)
    {J : ℕ} (V : ControlledPathVariations X₀ J) (hVw : V.width = Sup.width)
    (hVp : V.path = Sup.path) (hVf : V.first = Sup.first)
    (hVd : ∀ q sign j, V.determination q sign j =
      chartDetermination E (V.path q) (aimedOrdinary T σ₀ X₀ q) (Sup.region q)
        (Sup.region_open q) (Sup.analytic q))
    (U : UniformPathEstimates V ((X.plan R).working.jetOrder + (X.plan R).working.taylorOrder))
    (UC : UniformContourConstruction U (X.plan R).working.minimumSideWeight 2
      (aimedCeiling (X.plan R).working))
    (hUC : ∀ q h, (UC.construction q h).geometry.commonStart =
        (V.path q).anchor - seedBackstep (X.plan R).working / 2 ∧
      (UC.construction q h).geometry.sideWeight =
        max (X.plan R).working.minimumSideWeight (AimedContours.dominanceWeight F))
    (Hc : RateThreshold m)
    (hHc : ∀ t : PacketTest F n b (X.plan R).working, ChartTestRooms E t →
      t.geometry.constant ≤ UC.constant →
      t.geometry.bufferPower ≤ max (max UC.bufferPower 6) UC.polylogPower →
      t.geometry.polylogPower ≤ max (max UC.bufferPower 6) UC.polylogPower →
      (∀ u, t.geometry.error.value u ≤ UC.error.value u) → ChartRawCovered X.core.toPacketAtlas t Hc)
    (q : ℕ) (h : UC.first ≤ q)
    (herr : ∀ u, (V.path q).anchor - seedBackstep (X.plan R).working / 2 < u →
      UC.error.value u < 1 / 4)
    (hexp : 4 ≤ Real.exp ((V.path q).anchor - seedBackstep (X.plan R).working / 2))
    (hthin : UC.constant < Real.exp ((V.path q).anchor - seedBackstep (X.plan R).working / 2))
    (hready : ∀ u, (V.path q).anchor - seedBackstep (X.plan R).working / 2 < u →
      Hc.Ready (V.path q) u) :
    ∃ t : PacketTest F n b (X.plan R).working, ∃ Ev : PacketEvaluation X.core t,
      AimedMemberSpec X R T σ₀ X₀ UC q t Ev ∧
      (∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z) ∧
      (∃ (hs' : (V.path q).start ≤ (V.path q).anchor - (X.plan R).working.backstep)
        (hsa' : (V.path q).anchor - (X.plan R).working.backstep < (V.path q).anchor),
        t.path = FreePath.withStart (V.path q)
          ((V.path q).anchor - (X.plan R).working.backstep) hs' hsa') ∧
      ∃ Cx : ChartPathContext E t.path t.ordinary.value, Cx.region = Sup.region q ∧
        ∀ sign j, t.geometry.determination sign j =
          chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic := by
  classical
  have hB0 : 0 < seedBackstep (X.plan R).working := seedBackstep_pos (X.plan R).working
  have hB2 : seedBackstep (X.plan R).working / 2 = (X.plan R).working.backstep + 3 := by
    unfold seedBackstep; ring
  have hbs := (X.plan R).working.backstep_nonnegative
  set s := (V.path q).anchor - (X.plan R).working.backstep with hs_def
  have hs : (V.path q).start ≤ s := by have := V.backstep q; linarith
  have hsa : s < (V.path q).anchor := by
    have := (X.plan R).working.backstep_positive; linarith
  have hs0s : (V.path q).anchor - seedBackstep (X.plan R).working / 2 ≤ s := by linarith
  have hes0 : Real.exp ((V.path q).anchor - seedBackstep (X.plan R).working / 2) ≤ Real.exp s := Real.exp_le_exp.2 hs0s
  let CC := UC.construction q h
  have hG₀s : CC.geometry.commonStart ≤ s := by rw [(hUC q h).1]; exact hs0s
  have hG₀w : CC.geometry.sideWeight =
      max (X.plan R).working.minimumSideWeight (AimedContours.dominanceWeight F) := (hUC q h).2
  obtain ⟨G₁, hG₁s, hG₁d, hG₁w, hG₁p, hG₁e, hG₁c, hG₁err, hG₁j, hG₁pl, hG₁b, hG₁r, hG₁cut,
    hG₁low, _⟩ := angularGeometry_exists_chartCut_real_at CC.geometry s hG₀s
  have hsG₁ : s ≤ G₁.commonStart := le_of_eq hG₁s.symm
  let P' := FreePath.withStart (V.path q) s hs hsa
  let G : AngularGeometry P' := AngularGeometry.withStart G₁ hs hsa hsG₁
  have hGcs : G.commonStart = s := by change G₁.commonStart = s; exact hG₁s
  have hG₁det : ∀ sign j, G₁.determination sign j = chartDetermination E (V.path q)
      (aimedOrdinary T σ₀ X₀ q) (Sup.region q) (Sup.region_open q) (Sup.analytic q) := by
    intro sign j
    rw [hG₁d]
    exact (CC.determination sign j).trans (hVd q sign j)
  have hGdet : ∀ sign j, G.determination sign j = chartDetermination E P'
      (aimedOrdinary T σ₀ X₀ q) (Sup.region q) (Sup.region_open q) (Sup.analytic q) := by
    intro sign j
    change BandDetermination.withStart (G₁.determination sign j) hs hsa = _
    rw [hG₁det sign j]
    rfl
  have hroom_re : ∀ sign j z, z ∈ (G.room sign j).domain → s < z.re := by
    intro sign j z hz
    have h1 := hz.1
    rw [G.common_start, hGcs] at h1
    exact h1
  have hGc : G.constant ≤ UC.constant := by
    change G₁.constant ≤ _; rw [hG₁c]; exact UC.bound q h
  have hthinz : ∀ sign j z, z ∈ (G.room sign j).domain → |z.im| < 1 := by
    intro sign j z hz
    have hre := hroom_re sign j z hz
    have h1 := G.angular_width sign j z hz
    have hr := exp_le_rate G sign j (show G.commonStart < z.re by rw [hGcs]; exact hre)
    have hexpre : Real.exp s ≤ Real.exp z.re := Real.exp_le_exp.2 hre.le
    have hpos : 0 < Real.exp z.re := Real.exp_pos _
    have hG0 := G.constant_positive
    calc |z.im| ≤ G.constant / P'.rate j z.re := h1
      _ ≤ G.constant / Real.exp z.re := div_le_div_of_nonneg_left hG0.le hpos hr
      _ < 1 := (div_lt_one hpos).mpr (hGc.trans_lt (hthin.trans_le (hes0.trans hexpre)))
  set x : Space n := fun j => T.point (σ₀ q) (Fin.castAdd k j)
  set δ := aimedRate (X.plan R).working X₀ q
  have hrate := seedRate_spec (X.plan R).working
  have hδpos : 0 < δ := aimedRate_pos (X.plan R).working X₀ q
  have hδle : δ ≤ seedRate (X.plan R).working := aimedRate_le (X.plan R).working X₀ q
  have hxs : (fun j => (x j : ℂ)) ∈ (X.plan R).working.ordinary.smaller := T.ordinary_range _
  obtain ⟨O, hOv, hOs, hOw, hOd, hOr⟩ := exists_fullStrip_expInterpolant_test b x hδpos
    (aimedCenter X₀ q) (X.plan R).working.jetOrder (s - 1)
  have hOf : O.value = aimedOrdinary T σ₀ X₀ q := hOv
  let t : PacketTest F n b (X.plan R).working :=
    { path := P'
      ordinary := O
      workingAnchor := (V.path q).anchor
      working_anchor_after_tuning := le_rfl
      geometry := G
      geometry_order := by change _ ≤ G₁.jetOrder; rw [hG₁j]; exact CC.order
      side_weight_guard := by change _ ≤ G₁.sideWeight; rw [hG₁w]; exact CC.side_weight
      join_epsilon_guard := fun j => by
        change G₁.epsilon j ≤ _
        rw [hG₁e]
        exact (CC.epsilon_bound j).trans (min_le_left _ _)
      full_ordinary_range := fun sign j z hz _ => by
        have him := hthinz sign j z hz
        refine ⟨by rw [hOd]; exact him, ?_⟩
        rw [hOv]
        exact hrate.2 x hxs δ _ hδpos hδle z him.le
      backstep_room := by rw [hOs]; linarith
      path_backstep := by change s ≤ _; linarith
      geometry_backstep := by change G₁.commonStart = _; exact hG₁s }
  have hrooms : ChartTestRooms E t := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign j z _ l
      change (G.determination sign j).background z l = E.background (O.value z) l
      rw [hGdet, hOf]
      rfl
    · intro sign j u hu
      change (G₁.room sign j).start < u at hu
      rw [G₁.common_start] at hu
      exact hG₁cut sign j u hu
    · change G₁.sidePower + 2 ≤ (G₁.bufferPower : ℝ)
      rw [hG₁p, CC.side_power, hG₁b]
      have : (6 : ℝ) ≤ ((max CC.geometry.bufferPower 6 : ℕ) : ℝ) := by
        exact_mod_cast le_max_right _ _
      linarith
    · intro sign j hj u hu
      change (G₁.room sign j).start < u at hu
      rw [G₁.common_start] at hu
      exact hG₁low sign j hj u hu
  have hcov : ChartRawCovered X.core.toPacketAtlas t Hc :=
    hHc t hrooms hGc
      (by
        change G₁.bufferPower ≤ _
        rw [hG₁b]
        exact (max_le_max (UC.buffer_bound q h) le_rfl).trans (le_max_left _ _))
      (by
        change G₁.polylogPower ≤ _
        rw [hG₁pl]
        exact (UC.polylog_bound q h).trans (le_max_right _ _))
      (fun u => by
        change G₁.error.value u ≤ _
        rw [hG₁err]
        exact UC.error_bound q h u)
  have hfa : AnalyticOnNhd ℂ t.ordinary.value (Sup.region q) := by
    change AnalyticOnNhd ℂ O.value _
    rw [hOf]
    exact Sup.analytic q
  have hdet' : ∀ sign j, t.geometry.determination sign j =
      chartDetermination E t.path t.ordinary.value (Sup.region q) (Sup.region_open q) hfa := by
    intro sign j
    change G.determination sign j = _
    rw [hGdet sign j]
    exact chartDetermination_congr E P' hOf.symm rfl _ _ _ _
  have hdomX : (V.path q).domain = (X₀.path q).domain := by
    rw [hVp, hSup]; exact (hP q).1
  have hsmall : ∀ z ∈ t.path.domain,
      t.path.freeLog z (pathSmallestFree t.path) = Complex.exp z :=
    explicit_smallestFree X₀ q t.path hdomX (V.same_free q)
  have hlowG : ∀ sign (j : Fin m), j.val = 0 → ∀ u, G.commonStart < u →
      -(1 / P'.rate j u) ≤ (G.room sign j).lower u := fun sign j hj u hu =>
    hG₁low sign j hj u hu
  have hlog : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z := by
    intro sign j z hz
    refine chartRooms_logRegion_of G hGdet hlowG s ?_ sign j z hz (hroom_re sign j z hz)
    intro u hu
    have hcs : G.commonStart < u := by rw [hGcs]; exact hu
    refine ⟨⟨?_, fun j => ?_⟩, hcs⟩
    · change G₁.error.value u < 1 / 4
      rw [hG₁err]
      exact lt_of_le_of_lt (UC.error_bound q h u) (herr u (by linarith))
    · exact le_trans hexp (le_trans (Real.exp_le_exp.2 (by linarith)) (exp_le_rate G true j hcs))
  have hready' : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → Hc.Ready t.path z.re := by
    intro sign j z hz e he
    have h1 := hready z.re (hs0s.trans_lt (hroom_re sign j z hz)) e he
    change e.2 ≤ e.1.eval P' z.re
    rw [eval_withStart]
    exact h1
  obtain ⟨Ev, hEvl, hEvc⟩ := X.chart_evaluation (X.ordinary_chart R) t (Sup.region_open q)
    hfa hsmall hdet' hlog Hc hcov hready'
  have hctx : ∃ Cx : ChartPathContext E (V.path q) (aimedOrdinary T σ₀ X₀ q),
      Cx.region = Sup.region q := by
    have h1 := exists_aimedContext hA' Sup q
      (hVf ▸ (U.first_after.trans (UC.first_after.trans h))) (by rw [← hVp]; exact hdomX)
      (by rw [← hVp]; exact V.same_free q)
    rw [← hVp] at h1
    exact h1
  obtain ⟨Cx₀, hCx₀⟩ := hctx
  obtain ⟨Cx, hCx⟩ := (Cx₀.withStart hs hsa).congr hOf.symm
  have heps : ∀ j, t.geometry.epsilon j = aimedCeiling (X.plan R).working j := by
    intro j
    change G₁.epsilon j = _
    rw [hG₁e]
    exact CC.epsilon_eq j (min_le_right _ _)
  have hCxreg : Cx.region = Sup.region q := hCx.trans hCx₀
  have hchart :
      chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic =
        chartDetermination E t.path t.ordinary.value (Sup.region q)
          (Sup.region_open q) hfa :=
    chartDetermination_congr E t.path rfl hCxreg Cx.region_open (Sup.region_open q)
      Cx.analytic hfa
  have hsupplied : SuppliedTest E t Ev.lift := by
    refine ⟨hEvl, ?_, ⟨Cx, ?_⟩⟩
    · intro j
      rw [heps j]
      exact min_le_right _ _
    · intro sign j
      change t.geometry.determination sign j =
        chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic
      rw [hchart]
      exact hdet' sign j
  have hfree_rules : FollowsFreeRules t.path := by
    have hvar : FollowsFreeRules (V.path q) := by
      rw [hVp]
      exact aimedSupply_followsFreeRules hX₀_glob Sup q
    change FollowsFreeRules (FreePath.withStart (V.path q) s hs hsa)
    rw [followsFreeRules_withStart]
    exact hvar
  exact ⟨t, Ev, {
    path_start := rfl
    path_anchor := rfl
    path_freeLog := rfl
    path_referenceLog := rfl
    path_referenceBackground := rfl
    ord_value := hOf
    ord_start := by rw [hOs]
    ord_halfWidth := hOw
    ord_domain := hOd
    ord_real_ref := hOr
    workingAnchor_eq := rfl
    geom_commonStart := hGcs
    geom_constant := hGc
    geom_error := fun u => by change G₁.error.value u ≤ _; rw [hG₁err]; exact UC.error_bound q h u
    geom_polylog := by change G₁.polylogPower ≤ _; rw [hG₁pl]; exact UC.polylog_bound q h
    geom_buffer := by change G₁.bufferPower ≤ _; rw [hG₁b]; exact max_le_max (UC.buffer_bound q h) le_rfl
    geom_sideWeight := by change G₁.sideWeight = _; rw [hG₁w]; exact hG₀w
    geom_epsilon := heps
    room_broad := fun sign j z hz => CC.broad_range sign j ((hG₁r sign j).2 hz)
    det_background := fun sign j z _ l => by
      change (G.determination sign j).background z l = _
      rw [hGdet]
      rfl
    ev_lift := hEvl
    chart_bg_eval := hEvc
    supplied_test := hsupplied
    follows_free := hfree_rules
    rooms := hrooms }, hlog, ⟨hs, hsa, rfl⟩, Cx, hCxreg,
    fun sign j => (hdet' sign j).trans hchart.symm⟩

private theorem suppliedFree_aimedTestsProfile_starts_construct (X : FrameDispersal E) {p : ℕ}
    (M : Fin p → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working)
    (hT : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ (σ : ℕ → ℕ) (lead : ℕ → ℝ) (I : ControlledPacketTests F b (X.plan R).working ℕ)
      (Ev : ∀ q, PacketEvaluation X.core (I.test q)),
      SuppliedFreeFamily X I Ev ∧ StrictMono σ ∧ (∀ q, 0 ≤ lead q) ∧
      Tendsto lead atTop atTop ∧
      (∀ q, (I.test q).path.anchor = (I.test q).workingAnchor) ∧
      (∀ q, (I.test q).input (((I.test q).workingAnchor + lead q : ℝ) : ℂ) =
        fun j => (T.point (σ q) j : ℂ)) ∧
      (∀ q, (Ev q).lift true X.core.firstBand = T.lift (σ q)) ∧
      (∀ backstep : ℝ, ∃ (width : ℝ) (slope : ℕ → ℝ), 0 < width ∧ Tendsto slope atTop (𝓝 0) ∧
        ∀ q (z : ℂ), (I.test q).workingAnchor - backstep ≤ z.re → |z.im| < width →
          z ∈ (I.test q).ordinary.domain ∧ ‖deriv (I.test q).ordinary.value z‖ ≤ slope q) ∧
      (∀ q z, OrdinaryConstraint b M ((I.test q).ordinary.value z)) ∧
      Hilbert16.PacketCalculus.TestsSlowValueOffsetProfile I
        (fun q i => T.point (σ q) (Fin.castAdd k i))
        (fun q => (I.test q).workingAnchor + lead q) ∧
      ChartFamilyStarts E I.test ∧ (∀ q, MemberReady X (I.test q)) := by
  classical
  have hB0 : 0 < seedBackstep (X.plan R).working := seedBackstep_pos (X.plan R).working
  have hB2 : seedBackstep (X.plan R).working / 2 = (X.plan R).working.backstep + 3 := by
    unfold seedBackstep; ring
  have hbs := (X.plan R).working.backstep_nonnegative
  obtain ⟨σ₀, A', hA', X₀, hσ₀, _, hX₀_glob, hX₀_dom, hX₀_hit⟩ :=
    exists_aimedPaths T.flag T.flag_saturated X.nodes_pos (seedBackstep (X.plan R).working) hB0
  obtain ⟨P, hP⟩ := exists_aimedChartPaths X R T σ₀ X₀
  obtain ⟨Sup, hSup⟩ := chartVariationSupply_of_aimedPaths X R T σ₀ hA' X₀ hX₀_dom P hP
  set N := (X.plan R).working.jetOrder + (X.plan R).working.taylorOrder
  obtain ⟨J, hJ, hU⟩ := Packages.flag_path_estimates_proof hA' hB0.le X₀ N
  have hJ1 : 1 ≤ J := by omega
  obtain ⟨V, hVw, hVp, hVf, hVd⟩ := Sup.variations J
  obtain ⟨U⟩ := hU V
  obtain ⟨UC, hUC⟩ := AimedContours.exists_uniformContours_seed U hB0
    (X.plan R).working.minimumSideWeight 2 (X.plan R).working.minimumSideWeight_positive
    ⟨le_rfl, by norm_num⟩ (aimedCeiling (X.plan R).working) (aimedCeiling_pos (X.plan R).working)
    hA' (by omega)
  obtain ⟨qBase, TfBase, hBaseFirst, hBaseKind, hBaseForward, hBaseGeometry⟩ :=
    exists_aimedControlledFamily_geometry X R T σ₀ hA' X₀ hX₀_glob P hP Sup hSup
      hJ1 V hVw hVp hVf hVd U UC hUC
  have hBaseRooms : ∀ i, ChartTestRooms E (TfBase.test i) := fun i =>
    (hBaseGeometry i).1.rooms
  obtain ⟨Hc, hHc_cmp, hHc⟩ := X.family_coverage R TfBase hBaseRooms
  obtain ⟨Hm, hHm_cmp, hHm_cov⟩ := X.member_cover R ℕ TfBase hBaseRooms
  obtain ⟨qCore, hCore⟩ := aimed_tail_ready V hA' hJ1 Hc
    (fun e he => standardKind_of_chartComparison (hHc_cmp e he))
  obtain ⟨qMember, hMember⟩ := aimed_tail_ready V hA' hJ1 Hm
    (fun e he => standardKind_of_chartComparison (hHm_cmp e he))
  set L : ℝ := 0 with hL_def
  obtain ⟨qAnchor, hAnchor⟩ := eventually_atTop.1
    ((Hilbert16.FlagPaths.tendsto_anchorOf V).eventually_ge_atTop
      (max L (2 * seedRate (X.plan R).working)))
  let shift := max (max qCore qMember) qAnchor
  set q₀ := shift + qBase with hq₀
  let Tf := TfBase.reindex (fun i : ℕ => i + shift)
  let t := Tf.test
  set Th := Tf.threshold with hTh
  have hThk : ∀ e ∈ Th.comparisons, StandardKind e.1 := hBaseKind
  have hfirst : ∀ i, UC.first ≤ i + q₀ := fun i => by dsimp [q₀]; omega
  have hlate : ∀ i, max L (2 * seedRate (X.plan R).working) ≤
      (V.path (i + q₀)).anchor := by
    intro i
    simpa [Hilbert16.FlagPaths.anchorOf] using
      hAnchor (i + q₀) (by dsimp [q₀, shift]; omega)
  have hgeo : ∀ i,
      let q := i + q₀
      let t := Tf.test i
      AimedGeometrySpec X R T σ₀ X₀ UC q t ∧
      (∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z) ∧
      (∃ (hs' : (V.path q).start ≤ (V.path q).anchor - (X.plan R).working.backstep)
        (hsa' : (V.path q).anchor - (X.plan R).working.backstep < (V.path q).anchor),
        t.path = FreePath.withStart (V.path q)
          ((V.path q).anchor - (X.plan R).working.backstep) hs' hsa') ∧
      ∃ Cx : ChartPathContext E t.path t.ordinary.value, Cx.region = Sup.region q ∧
        ∀ sign j, t.geometry.determination sign j =
          chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open
            Cx.analytic := by
    intro i
    simpa only [Tf, ControlledPacketTests.reindex, q₀, Nat.add_assoc]
      using hBaseGeometry (i + shift)
  have hmem : ∀ i, ∃ Ev : PacketEvaluation X.core (t i),
      AimedMemberSpec X R T σ₀ X₀ UC (i + q₀) (t i) Ev := by
    intro i
    obtain ⟨g, hlog, -, Cx, -, hdet⟩ := hgeo i
    have hready : ∀ sign j z, z ∈ ((t i).geometry.room sign j).domain →
        Hc.Ready (t i).path z.re := by
      intro sign j z hz e he
      have hre := hz.1
      rw [(t i).geometry.common_start sign j, g.geom_commonStart] at hre
      rw [rateExpression_eval_eq_of_referenceLog g.path_referenceLog g.path_anchor]
      exact hCore (i + q₀) (by dsimp [q₀, shift]; omega) z.re (by
        change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < z.re
        linarith) e he
    obtain ⟨Ev, hEvl, hEvc⟩ := X.chart_evaluation (X.ordinary_chart R) (t i)
      Cx.region_open Cx.analytic Cx.smallest_free hdet hlog Hc (hHc (i + shift)) hready
    exact ⟨Ev, aimedMemberSpec_of_geometry X R T σ₀ X₀ UC (i + q₀) (t i) Ev g hEvl hEvc⟩
  choose Ev ht using hmem
  have hlog := fun i => (hgeo i).2.1
  have hpath := fun i => (hgeo i).2.2.1
  have hCx := fun i => (hgeo i).2.2.2
  obtain ⟨Kb, _, hKb⟩ := ordinaryRoom_bounded (X.plan R).working.ordinary
  have hCd0 : 0 ≤ 2 * max Kb 0 * Real.exp (seedRate (X.plan R).working ^ 2) *
      (1 + seedRate (X.plan R).working) := by
    have he : 0 < Real.exp (seedRate (X.plan R).working ^ 2) := Real.exp_pos _
    have hK : 0 ≤ max Kb 0 := le_max_right _ _
    have h1 : 0 ≤ 2 * max Kb 0 := by linarith
    exact mul_nonneg (mul_nonneg h1 he.le) (by linarith [(seedRate_spec (X.plan R).working).1])
  obtain ⟨Dc, hDc⟩ : ∃ Dc : ℝ, Dc = 2 * max Kb 0 * Real.exp (seedRate (X.plan R).working ^ 2) *
      (1 + seedRate (X.plan R).working) * seedRate (X.plan R).working := ⟨_, rfl⟩
  have hDc0 : 0 ≤ Dc := by
    rw [hDc]; exact mul_nonneg hCd0 (seedRate_spec (X.plan R).working).1.le
  have hroomD : ∀ (i : ℕ) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((t i).geometry.room sign j).domain → ‖deriv (t i).ordinary.value z‖ ≤ Dc := by
    intro i sign j z hz
    have hz' := ((t i).room_ordinary_range hz).1
    rw [(ht i).ord_domain] at hz'
    have hbd : ‖deriv (t i).ordinary.value z‖ ≤
        (2 * max Kb 0 * Real.exp (seedRate (X.plan R).working ^ 2) *
          (1 + seedRate (X.plan R).working)) * aimedRate (X.plan R).working X₀ (i + q₀) := by
      rw [(ht i).ord_value]
      exact norm_deriv_expInterpolant_le b
        (fun j => T.point (σ₀ (i + q₀)) (Fin.castAdd k j))
        (aimedRate_pos (X.plan R).working X₀ (i + q₀))
        (aimedRate_le (X.plan R).working X₀ (i + q₀))
        (fun j => (hKb _ (T.ordinary_range (σ₀ (i + q₀))) j).1)
        (aimedCenter X₀ (i + q₀)) hz'
    have hle : (2 * max Kb 0 * Real.exp (seedRate (X.plan R).working ^ 2) *
          (1 + seedRate (X.plan R).working)) * aimedRate (X.plan R).working X₀ (i + q₀) ≤ Dc := by
      rw [hDc]
      exact mul_le_mul_of_nonneg_left (aimedRate_le (X.plan R).working X₀ (i + q₀)) hCd0
    exact hbd.trans hle
  let σ : ℕ → ℕ := fun q => σ₀ (q + q₀)
  let lead : ℕ → ℝ := fun q => ((q + q₀ : ℕ) : ℝ)
  refine ⟨σ, lead, Tf, Ev, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- SuppliedFreeFamily X Tf Ev
    refine ⟨fun q => (ht q).chart_bg_eval, fun q => (ht q).supplied_test,
      fun q => (ht q).follows_free, ?_, ?_, ⟨?_⟩, ?_, ?_, fun q => (ht q).rooms⟩
    · refine ControlledPacketTests.UniformForwardThresholds.clockFree fun H hH bk hbk => ?_
      have hHk : ∀ e ∈ H.comparisons, StandardKind e.1 := by
        intro e he
        obtain ⟨t', ht', heq⟩ := hH e he
        rw [heq]
        exact hThk t' ht'
      obtain ⟨q₃, hq₃⟩ := aimed_tail_ready V hA' hJ1 H hHk
      refine ⟨q₃, fun i hi u hu e he => ?_⟩
      change (t i).workingAnchor - bk ≤ u at hu
      change e.2 ≤ e.1.eval (t i).path u
      rw [rateExpression_eval_eq_of_referenceLog (ht i).path_referenceLog (ht i).path_anchor]
      rw [(ht i).workingAnchor_eq] at hu
      exact hq₃ (i + q₀) (by omega) u (by
        change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < u
        linarith) e he
    · exact fun e he => Or.inl (standardKind_clockFree (hThk e he))
    · exact
        { start := 0
          start_bound := fun i => by
            have hstrong : (t i).geometry.commonStart ≤ max (t i).path.start 0 := by
              rw [(ht i).geom_commonStart, (ht i).path_start]
              exact le_max_left _ _
            exact le_trans hstrong (max_le_max (le_max_left _ _) le_rfl)
          path_bound := fun i => by
            change (t i).path.start ≤ max ((t i).workingAnchor - (X.plan R).working.backstep) 0
            rw [(ht i).path_start, (ht i).workingAnchor_eq]
            exact le_trans (by linarith) (le_max_left _ _)
          polylogPower := UC.polylogPower
          polylog_bound := fun i => (ht i).geom_polylog
          bufferPower := max UC.bufferPower 6
          buffer_bound := fun i => (ht i).geom_buffer
          sideWeight := max (X.plan R).working.minimumSideWeight (AimedContours.dominanceWeight F)
          side_weight_bound := fun i => le_of_eq (ht i).geom_sideWeight
          epsilon := aimedCeiling (X.plan R).working
          epsilon_positive := aimedCeiling_pos (X.plan R).working
          epsilon_fixed := fun i j => (ht i).geom_epsilon j }
    · refine tendsto_atTop.2 fun M => ?_
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (X₀.anchors_diverge.eventually_ge_atTop M)
      refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
      change M ≤ (t q).workingAnchor
      rw [(ht q).workingAnchor_eq, V.same_anchor]
      exact hN₀ (q + q₀) (by omega)
    · intro i j u hu
      change (t i).geometry.commonStart < u at hu
      rw [(ht i).geom_commonStart] at hu
      have H := U.estimate (i + q₀) (UC.first_after.trans (hfirst i))
      have h1 := (H.first_bounds j u (by linarith)).1
      change (t i).path.referenceLog j u ≤ 2 * deriv ((t i).path.referenceLog j) u
      rw [(ht i).path_referenceLog]
      unfold FreePath.rate at h1
      linarith
  · -- StrictMono σ
    exact hσ₀.comp (fun _ _ h => Nat.add_lt_add_right h q₀)
  · -- ∀ q, 0 ≤ lead q
    exact fun q => Nat.cast_nonneg (q + q₀)
  · -- Tendsto lead atTop atTop
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge M
    refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
    have h1 : (N₀ : ℝ) ≤ ((q + q₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ q + q₀)
    exact hN₀.trans h1
  · -- ∀ q, (I.test q).path.anchor = (I.test q).workingAnchor
    exact fun q => ((ht q).path_anchor).trans ((ht q).workingAnchor_eq).symm
  · -- Target hit at workingAnchor + lead q
    intro q
    have hcenter : (t q).workingAnchor + lead q = aimedCenter X₀ (q + q₀) := by
      change (t q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
      rw [(ht q).workingAnchor_eq, V.same_anchor]
      rfl
    funext j
    change (t q).input (((t q).workingAnchor + lead q : ℝ) : ℂ) j = (T.point (σ q) j : ℂ)
    unfold PacketTest.input
    rw [hcenter, (ht q).ord_value, (ht q).path_freeLog, V.same_free]
    refine Fin.addCases ?_ ?_ j
    · intro j₀
      rw [Fin.append_left]
      unfold aimedOrdinary
      rw [expInterpolant_anchor]
    · intro l
      rw [Fin.append_right]
      let Q := σ₀ (q + q₀)
      have hhit : (X₀.path (q + q₀)).freeLog ((aimedCenter X₀ (q + q₀) : ℝ) : ℂ) l =
          ((Real.log (T.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) :=
        hX₀_hit (q + q₀) l
      have hlog_eq : ((Real.log (T.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) =
          (T.logarithm Q (F.freeNode l)).value := by
        apply Complex.ext
        · rw [Complex.ofReal_re, T.flag_scale Q (F.freeNode l), Real.log_exp]
        · rw [Complex.ofReal_im, T.logarithm_real Q (F.freeNode l)]
      have hflag := (X.core.flag_identity true T.firstBand (T.lift Q)
        (fun i => (T.point Q i : ℂ)) (T.logarithm Q) (T.background Q)).1 l
      rw [hhit, hlog_eq]
      exact hflag
  · -- Lift identity
    intro q
    rw [(ht q).ev_lift]
    show flagBandLift (t q).path X.core.firstBand = T.lift (σ q)
    rw [T.lift_real]
    unfold flagBandLift
    rw [if_pos X.core.firstBand_zero, X.realLift_frame]
  · -- SlowStrips
    intro _backstep
    let C_deriv : ℝ :=
      2 * max Kb 0 * Real.exp (seedRate (X.plan R).working ^ 2) * (1 + seedRate (X.plan R).working)
    let slope : ℕ → ℝ := fun q => C_deriv * aimedRate (X.plan R).working X₀ (q + q₀)
    have hden_top : Tendsto (fun q : ℕ => 1 + |aimedCenter X₀ (q + q₀)|) atTop atTop := by
      refine tendsto_atTop.2 fun M => ?_
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (X₀.anchors_diverge.eventually_ge_atTop M)
      refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
      have ha := hN₀ (q + q₀) (by omega)
      have hq0 : (0 : ℝ) ≤ ((q + q₀ : ℕ) : ℝ) := Nat.cast_nonneg _
      have ha' : M ≤ aimedCenter X₀ (q + q₀) := by dsimp [aimedCenter]; linarith
      have hle : aimedCenter X₀ (q + q₀) ≤ |aimedCenter X₀ (q + q₀)| := le_abs_self _
      linarith
    have hrate_zero : Tendsto (fun q => aimedRate (X.plan R).working X₀ (q + q₀)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden_top
    have hslope_zero : Tendsto slope atTop (𝓝 0) := by
      simpa only [mul_zero] using hrate_zero.const_mul C_deriv
    refine ⟨1, slope, one_pos, hslope_zero, fun q z _ him => ?_⟩
    refine ⟨by change z ∈ (t q).ordinary.domain; rw [(ht q).ord_domain]; exact him, ?_⟩
    change ‖deriv (t q).ordinary.value z‖ ≤ C_deriv * aimedRate (X.plan R).working X₀ (q + q₀)
    rw [(ht q).ord_value]
    exact norm_deriv_expInterpolant_le b
      (fun j => T.point (σ₀ (q + q₀)) (Fin.castAdd k j))
      (aimedRate_pos (X.plan R).working X₀ (q + q₀)) (aimedRate_le (X.plan R).working X₀ (q + q₀))
      (fun j => (hKb _ (T.ordinary_range (σ₀ (q + q₀))) j).1)
      (aimedCenter X₀ (q + q₀)) him
  · intro q z
    rw [(ht q).ord_value]
    unfold aimedOrdinary
    exact aimedExpInterpolant_constraint b _ M (hT (σ q)) _ _ z
  · -- value-offset profile: the ordinary tests are `b + φ (x − b)` with the centred Gaussian `φ`
    -- of rate `aimedRate`, which is at most one half because the anchors exceed `2 seedRate`
    have hδhalf : ∀ q, aimedRate (X.plan R).working X₀ (q + q₀) ≤ 1 / 2 := by
      intro q
      have h1 : 2 * seedRate (X.plan R).working ≤ (V.path (q + q₀)).anchor :=
        (le_max_right L (2 * seedRate (X.plan R).working)).trans (hlate q)
      rw [V.same_anchor] at h1
      have h4 : 2 * seedRate (X.plan R).working ≤ aimedCenter X₀ (q + q₀) := by
        unfold aimedCenter
        have h5 : (0 : ℝ) ≤ ((q + q₀ : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hρ := (seedRate_spec (X.plan R).working).1
      unfold aimedRate
      rw [div_le_iff₀ (by positivity)]
      linarith [le_abs_self (aimedCenter X₀ (q + q₀))]
    have hroom : ∀ (q : ℕ) (sign : Bool) (j : Fin m) (z : ℂ),
        z ∈ ((t q).geometry.room sign j).domain → |z.im| < 1 := by
      intro q sign j z hz
      have h := ((t q).room_ordinary_range hz).1
      rw [(ht q).ord_domain] at h
      exact h
    have hcen : ∀ q, (t q).workingAnchor + lead q = aimedCenter X₀ (q + q₀) := by
      intro q
      change (t q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
      rw [(ht q).workingAnchor_eq, V.same_anchor]
      rfl
    choose φ hφval hφstart hφhw hφdom hφreal using fun q =>
      exists_fullStrip_expInterpolant_test (0 : Space 1) (1 : Space 1)
        (aimedRate_pos (X.plan R).working X₀ (q + q₀)) (aimedCenter X₀ (q + q₀))
        (X.plan R).working.jetOrder ((t q).workingAnchor - (X.plan R).working.backstep)
    have hval : ∀ (q : ℕ) (z : ℂ) (j : Fin 1), (φ q).value z j =
        Complex.exp (-((aimedRate (X.plan R).working X₀ (q + q₀) : ℂ) *
          (z - (aimedCenter X₀ (q + q₀) : ℂ))) ^ 2) := by
      intro q z j
      rw [hφval q, scalar_gauss_value]
    have hreal_fun : ∀ (q : ℕ) (j : Fin 1),
        (fun w : ℝ => (((φ q).real_reference w j : ℝ) : ℂ)) =
          fun w : ℝ => ((Real.exp (-(aimedRate (X.plan R).working X₀ (q + q₀) *
            (w - aimedCenter X₀ (q + q₀))) ^ 2) : ℝ) : ℂ) := by
      intro q j
      funext w
      rw [hφreal q]
      simp
    refine ⟨φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q sign j z hz
      rw [hφdom q]
      exact hroom q sign j z hz
    · intro q
      exact (hφstart q).le
    · intro q
      show (φ q).value (((t q).workingAnchor + lead q : ℝ) : ℂ) 0 = 1
      rw [hval q, hcen q]
      simp
    · intro q sign j z hz
      rw [hval q]
      exact norm_gauss_le_two_of_small (aimedRate_pos (X.plan R).working X₀ (q + q₀)).le
        (hδhalf q) (hroom q sign j z hz)
    · intro q z i
      show (t q).ordinary.value z i = _
      rw [(ht q).ord_value, hval q]
      simp only [aimedOrdinary, expInterpolant]
      push_cast
      ring
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro M
        obtain ⟨μ, Mseed, hMseed, hseed⟩ :=
          seedJet_bounds_aimed (seedRate (X.plan R).working) 1
            (seedRate_spec (X.plan R).working).1 M
        refine ⟨{ constant := max Mseed (((M + 1).factorial : ℝ) * 3)
                  constant_positive := lt_of_lt_of_le hMseed (le_max_left _ _)
                  smallJets := fun _ => μ
                  real_jet_bound := ?_
                  positive_jet_small := ?_
                  comparison := ?_ }⟩
        · intro q j a ha u _ _
          rw [hreal_fun q j]
          have e := (hseed 0 1 (aimedCenter X₀ (q + q₀)) (aimedRate (X.plan R).working X₀ (q + q₀))
            (aimedRate_pos (X.plan R).working X₀ (q + q₀)) le_rfl (by norm_num) (by norm_num)
            a u ha).1
          simp only [zero_add, one_mul] at e
          exact e.trans (le_max_left _ _)
        · intro _ q j a ha0 ha u _ _ _
          rw [hreal_fun q j]
          have e := (hseed 0 1 (aimedCenter X₀ (q + q₀)) (aimedRate (X.plan R).working X₀ (q + q₀))
            (aimedRate_pos (X.plan R).working X₀ (q + q₀)) le_rfl (by norm_num) (by norm_num)
            a u ha).2 ha0
          simp only [zero_add, one_mul] at e
          exact e
        · intro q sign band j u v hz _
          have hv : |v| ≤ 1 := by
            have h := hroom q sign band _ hz
            have him : ((u : ℂ) + Complex.I * (v : ℂ)).im = v := by simp
            rw [him] at h
            exact h.le
          rw [hval q, hreal_fun q j]
          refine (gauss_taylor_comparison (aimedRate_pos (X.plan R).working X₀ (q + q₀))
            (hδhalf q) M u v hv).trans ?_
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · intro M
        obtain ⟨μ, Mseed, hMseed, hseed⟩ :=
          seedJet_bounds_aimed (seedRate (X.plan R).working) 1
            (seedRate_spec (X.plan R).working).1 M
        refine ⟨{ constant := max Mseed (((M + 1).factorial : ℝ) * 3)
                  constant_positive := lt_of_lt_of_le hMseed (le_max_left _ _)
                  smallJets := μ
                  real_jet_bound := ?_
                  positive_jet_small := ?_
                  comparison := ?_ }⟩
        · intro q a ha u _ _
          rw [hreal_fun q 0]
          have e := (hseed 0 1 (aimedCenter X₀ (q + q₀)) (aimedRate (X.plan R).working X₀ (q + q₀))
            (aimedRate_pos (X.plan R).working X₀ (q + q₀)) le_rfl (by norm_num) (by norm_num)
            a u ha).1
          simp only [zero_add, one_mul] at e
          exact e.trans (le_max_left _ _)
        · intro q a ha0 ha u _ _
          rw [hreal_fun q 0]
          have e := (hseed 0 1 (aimedCenter X₀ (q + q₀)) (aimedRate (X.plan R).working X₀ (q + q₀))
            (aimedRate_pos (X.plan R).working X₀ (q + q₀)) le_rfl (by norm_num) (by norm_num)
            a u ha).2 ha0
          simp only [zero_add, one_mul] at e
          exact e
        · intro q u v hz _
          have hv : |v| ≤ 1 := by
            have h : |((u : ℂ) + Complex.I * (v : ℂ)).im| < 1 := by
              have hd := hz
              rw [hφdom q] at hd
              exact hd
            have him : ((u : ℂ) + Complex.I * (v : ℂ)).im = v := by simp
            rw [him] at h
            exact h.le
          rw [hval q, hreal_fun q 0]
          refine (gauss_taylor_comparison (aimedRate_pos (X.plan R).working X₀ (q + q₀))
            (hδhalf q) M u v hv).trans ?_
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · refine ⟨{ forward_strip := ?_, room_width := ?_ }, ?_⟩
        · intro q z _ him
          rw [hφdom q]
          rwa [hφhw q] at him
        · intro q sign j z hz
          rw [hφhw q]
          exact hroom q sign j z hz
        · let C₁ : ℝ :=
            2 * max (1 : ℝ) 0 * Real.exp (seedRate (X.plan R).working ^ 2) *
              (1 + seedRate (X.plan R).working)
          refine ⟨C₁ * seedRate (X.plan R).working, ?_⟩
          intro q sign j z hz _
          have hρ := (seedRate_spec (X.plan R).working).1
          rw [hφval q]
          exact (norm_deriv_expInterpolant_le (0 : Space 1) (1 : Space 1)
            (aimedRate_pos (X.plan R).working X₀ (q + q₀))
            (aimedRate_le (X.plan R).working X₀ (q + q₀))
            (fun _ => by show |(1 : ℝ) - 0| ≤ 1; norm_num)
            (aimedCenter X₀ (q + q₀)) (hroom q sign j z hz)).trans
              (mul_le_mul_of_nonneg_left
                (aimedRate_le (X.plan R).working X₀ (q + q₀)) (by positivity))
      · intro M
        refine Hilbert16.TerminalAtlas.InitialChartData.gaussianDerivativeTaylor φ
          (fun q sign j => ((t q).geometry.room sign j).domain)
          (fun _ => 1) (fun q => aimedRate (X.plan R).working X₀ (q + q₀))
          (fun q => aimedCenter X₀ (q + q₀)) (seedRate (X.plan R).working) 1
          (fun q => (aimedRate_pos (X.plan R).working X₀ (q + q₀)).le)
          (fun q => aimedRate_le (X.plan R).working X₀ (q + q₀))
          (fun _ _ => by simp) hroom hφval (fun q => ?_) M
        simpa using hφreal q
    · intro _backstep _
      let C₁ : ℝ :=
        2 * max (1 : ℝ) 0 * Real.exp (seedRate (X.plan R).working ^ 2) *
          (1 + seedRate (X.plan R).working)
      let slope : ℕ → ℝ := fun q => C₁ * aimedRate (X.plan R).working X₀ (q + q₀)
      have hden_top : Tendsto (fun q : ℕ => 1 + |aimedCenter X₀ (q + q₀)|) atTop atTop := by
        refine tendsto_atTop.2 fun M => ?_
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (X₀.anchors_diverge.eventually_ge_atTop M)
        refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
        have ha := hN₀ (q + q₀) (by omega)
        have hq0 : (0 : ℝ) ≤ ((q + q₀ : ℕ) : ℝ) := Nat.cast_nonneg _
        have ha' : M ≤ aimedCenter X₀ (q + q₀) := by dsimp [aimedCenter]; linarith
        have hle : aimedCenter X₀ (q + q₀) ≤ |aimedCenter X₀ (q + q₀)| := le_abs_self _
        linarith
      have hrate_zero : Tendsto (fun q => aimedRate (X.plan R).working X₀ (q + q₀)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hden_top
      have hslope_zero : Tendsto slope atTop (𝓝 0) := by
        simpa only [mul_zero] using hrate_zero.const_mul C₁
      refine ⟨1, slope, one_pos, hslope_zero, fun q z _ him => ?_⟩
      refine ⟨by rw [hφdom q]; exact him, ?_⟩
      change ‖deriv (φ q).value z‖ ≤ C₁ * aimedRate (X.plan R).working X₀ (q + q₀)
      rw [hφval q]
      exact norm_deriv_expInterpolant_le (0 : Space 1) (1 : Space 1)
        (aimedRate_pos (X.plan R).working X₀ (q + q₀)) (aimedRate_le (X.plan R).working X₀ (q + q₀))
        (fun _ => by show |(1 : ℝ) - 0| ≤ 1; norm_num) (aimedCenter X₀ (q + q₀)) him

  · let coefficient : ℝ :=
      2 * max Kb 0 * Real.exp (seedRate (X.plan R).working ^ 2) *
        (1 + seedRate (X.plan R).working)
    have hρ := (seedRate_spec (X.plan R).working).1
    have strip : OrdinaryForwardUnitStrip (fun q => (t q).ordinary)
        (fun q => (t q).workingAnchor) := by
      refine ⟨0, coefficient * seedRate (X.plan R).working, le_rfl, by positivity, ?_⟩
      intro q z _ thin
      refine ⟨by rw [(ht q).ord_domain]; exact thin, ?_⟩
      rw [(ht q).ord_value]
      exact (norm_deriv_expInterpolant_le b
        (fun j => T.point (σ₀ (q + q₀)) (Fin.castAdd k j))
        (aimedRate_pos (X.plan R).working X₀ (q + q₀))
        (aimedRate_le (X.plan R).working X₀ (q + q₀))
        (fun j => (hKb _ (T.ordinary_range (σ₀ (q + q₀))) j).1)
        (aimedCenter X₀ (q + q₀)) thin).trans
          (mul_le_mul_of_nonneg_left (aimedRate_le (X.plan R).working X₀ (q + q₀))
            (by positivity))
    refine ⟨?_, strip⟩
    intro N'
    obtain ⟨J', hJ', hU'⟩ := Packages.flag_path_estimates_proof hA' hB0.le X₀ N'
    obtain ⟨V', hV'w, hV'p, hV'f, hV'd⟩ := Sup.variations J'
    obtain ⟨U'⟩ := hU' V'
    obtain ⟨μ', M', hM', hjets'⟩ := seedJet_bounds_aimed (seedRate (X.plan R).working) Kb
      (seedRate_spec (X.plan R).working).1 N'
    have hjet' : ∀ (i : ℕ) (j : Fin n) (r : ℕ), r ≤ N' → ∀ u : ℝ, 0 < r →
        ‖realJet r (fun v => ((t i).ordinary.real_reference v j : ℂ)) u‖ ≤ μ'.value u := by
      intro i j r hr u hr0
      rw [(ht i).ord_real_ref]
      have hbd := hKb _ (T.ordinary_range (σ₀ (i + q₀))) j
      exact ((hjets' (b j) (T.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j)
        (aimedCenter X₀ (i + q₀)) (aimedRate (X.plan R).working X₀ (i + q₀))
        (aimedRate_pos (X.plan R).working X₀ (i + q₀)) le_rfl hbd.2 hbd.1 r u hr).2 hr0)
    choose Cx hCxreg hCxdet using hCx
    have hVV : ∀ q, V.path q = Sup.path q := fun q => congrFun hVp q
    have hVV' : ∀ q, V'.path q = V.path q := fun q => (congrFun hV'p q).trans (hVV q).symm
    have hanch : ∀ q, (V'.path q).anchor = (V.path q).anchor := fun q =>
      (V'.same_anchor q).trans (V.same_anchor q).symm
    have hqS : ∀ i : ℕ, Sup.first ≤ i + q₀ := fun i =>
      hVf ▸ U.first_after.trans (UC.first_after.trans (hfirst i))
    have hwa : ∀ i : ℕ, (t i).workingAnchor = (V.path (i + q₀)).anchor :=
      fun i => (ht i).workingAnchor_eq
    have hdom : ∀ (i : ℕ) (z : ℂ), z ∈ (t i).ordinary.domain ↔ |z.im| < 1 := fun i z => by
      rw [(ht i).ord_domain]; exact Iff.rfl
    -- every member: estimates of order N' from an aimed start
    have hexc : ∀ i : ℕ, ∃ S : ℝ, (t i).workingAnchor ≤ S ∧
        ∃ H : PathEstimates (t i).path (fun _ _ => chartDetermination E (t i).path
          (t i).ordinary.value (Cx i).region (Cx i).region_open (Cx i).analytic) N' Sup.width S,
          True := by
      intro i
      obtain ⟨S, hS, ⟨H⟩⟩ := aimed_estimates hA' Sup (i + q₀) (hqS i) N' (t i).workingAnchor
      obtain ⟨hs, hsa, hpe⟩ := hpath i
      refine ⟨S, hS, ?_, trivial⟩
      exact pathEstimates_transfer (Sup.region_open (i + q₀)) (Cx i).region_open
        (Sup.analytic (i + q₀)) (Cx i).analytic rfl hpe.symm (ht i).ord_value.symm
        (hCxreg i).symm rfl
        (pathEstimates_wS (pathEstimates_transfer (Sup.region_open (i + q₀)) (Sup.region_open (i + q₀))
          (Sup.analytic (i + q₀)) (Sup.analytic (i + q₀)) rfl (hVV (i + q₀)).symm rfl rfl rfl H)
          hs hsa)
    -- uniform members: estimates of order N' from the uniform variation, with its bounds
    have hunif : ∀ i : ℕ, U'.first ≤ i + q₀ → ∃ H : PathEstimates (t i).path (fun _ _ =>
        chartDetermination E (t i).path (t i).ordinary.value (Cx i).region (Cx i).region_open
          (Cx i).analytic) N' Sup.width ((V'.path (i + q₀)).anchor - seedBackstep (X.plan R).working),
        H.constant ≤ U'.constant ∧ H.polylogPower ≤ U'.polylogPower ∧
        (∀ u, H.error.value u ≤ U'.error.value u) ∧
        ∀ power u, (H.exceptional_error power).value u ≤ (U'.exceptional_error power).value u := by
      intro i hi
      obtain ⟨hs, hsa, hpe⟩ := hpath i
      have hD0 : V'.determination (i + q₀) = fun _ _ => chartDetermination E (V'.path (i + q₀))
          (aimedOrdinary T σ₀ X₀ (i + q₀)) (Sup.region (i + q₀)) (Sup.region_open (i + q₀))
          (Sup.analytic (i + q₀)) :=
        funext fun sign => funext fun j => hV'd (i + q₀) sign j
      set H1 := pathEstimates_transfer (Sup.region_open (i + q₀)) (Sup.region_open (i + q₀))
        (Sup.analytic (i + q₀)) (Sup.analytic (i + q₀)) hD0 (hVV' (i + q₀)) rfl rfl hV'w
        (U'.estimate (i + q₀) hi) with hH1
      set H2 := pathEstimates_wS H1 hs hsa with hH2
      set H3 := pathEstimates_transfer (Sup.region_open (i + q₀)) (Cx i).region_open
        (Sup.analytic (i + q₀)) (Cx i).analytic rfl hpe.symm (ht i).ord_value.symm
        (hCxreg i).symm rfl H2 with hH3
      have s1 := pathEstimates_transfer_bounds (Sup.region_open (i + q₀))
        (Sup.region_open (i + q₀)) (Sup.analytic (i + q₀)) (Sup.analytic (i + q₀)) hD0
        (hVV' (i + q₀)) rfl rfl hV'w (U'.estimate (i + q₀) hi)
      have s3 := pathEstimates_transfer_bounds (Sup.region_open (i + q₀)) (Cx i).region_open
        (Sup.analytic (i + q₀)) (Cx i).analytic rfl hpe.symm (ht i).ord_value.symm
        (hCxreg i).symm rfl H2
      refine ⟨H3, ?_, ?_, ?_, ?_⟩
      · calc H3.constant = H2.constant := s3.1
          _ = H1.constant := rfl
          _ = (U'.estimate (i + q₀) hi).constant := s1.1
          _ ≤ U'.constant := U'.bound (i + q₀) hi
      · calc H3.polylogPower = H2.polylogPower := s3.2.1
          _ = H1.polylogPower := rfl
          _ = (U'.estimate (i + q₀) hi).polylogPower := s1.2.1
          _ ≤ U'.polylogPower := U'.polylog_bound (i + q₀) hi
      · intro u
        calc H3.error.value u = H2.error.value u := s3.2.2.1 u
          _ = H1.error.value u := rfl
          _ = (U'.estimate (i + q₀) hi).error.value u := s1.2.2.1 u
          _ ≤ U'.error.value u := U'.error_bound (i + q₀) hi u
      · intro power u
        calc (H3.exceptional_error power).value u = (H2.exceptional_error power).value u :=
              s3.2.2.2 power u
          _ = (H1.exceptional_error power).value u := rfl
          _ = ((U'.estimate (i + q₀) hi).exceptional_error power).value u := s1.2.2.2 power u
          _ ≤ (U'.exceptional_error power).value u :=
              U'.exceptional_error_bound (i + q₀) hi power u
    -- exceptional members: backgrounds of order J' from the aimed data
    have hexcB : ∀ i : ℕ, ∃ S : ℝ, (t i).workingAnchor ≤ S ∧ ∀ (j l : Fin m),
        ∃ c : ControlledBackground J', angularRange (t i).path j Sup.width S ⊆ c.domain ∧
          Set.EqOn c.value (fun z => E.background ((t i).ordinary.value z) l)
            (angularRange (t i).path j Sup.width S) ∧
          ∀ u, c.reference u = ((t i).path.referenceBackground u l : ℂ) := by
      intro i
      obtain ⟨hs, hsa, hpe⟩ := hpath i
      obtain ⟨S, hS, hc⟩ := aimed_backgrounds Sup (i + q₀) (hqS i) J' (t i).workingAnchor
      refine ⟨S, hS, fun j l => ?_⟩
      obtain ⟨c, hc1, hc2, hc3⟩ := hc j l
      refine ⟨c, ?_, ?_, ?_⟩
      · rw [hpe]
        show angularRange (V.path (i + q₀)) j Sup.width S ⊆ c.domain
        rw [hVV (i + q₀)]
        exact hc1
      · rw [(ht i).ord_value, hpe]
        show Set.EqOn c.value (fun z => E.background (aimedOrdinary T σ₀ X₀ (i + q₀) z) l)
          (angularRange (V.path (i + q₀)) j Sup.width S)
        rw [hVV (i + q₀)]
        exact hc2
      · intro u
        rw [hpe]
        show c.reference u = ((V.path (i + q₀)).referenceBackground u l : ℂ)
        rw [hVV (i + q₀)]
        exact hc3 u
    choose Sx hSx Hx _ using hexc
    choose Sb hSb cb hcb using hexcB
    -- finite sums over the exceptional members `i < U'.first`
    have hsumHx : 0 ≤ ∑ i ∈ Finset.range U'.first, (Hx i).constant :=
      Finset.sum_nonneg fun i _ => (Hx i).constant_positive.le
    have hsumCb : 0 ≤ ∑ i ∈ Finset.range U'.first, ∑ j, ∑ l, (cb i j l).constant :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun l _ => (cb i j l).constant_positive.le
    obtain ⟨C, hC⟩ : ∃ C : ℝ, C = U'.constant + V'.constant +
        ∑ i ∈ Finset.range U'.first, (Hx i).constant +
        ∑ i ∈ Finset.range U'.first, ∑ j, ∑ l, (cb i j l).constant + Dc := ⟨_, rfl⟩
    have hUc := U'.constant_positive
    have hVc := V'.constant_positive
    have hC_U : U'.constant ≤ C := by linarith
    have hC_V : V'.constant ≤ C := by linarith
    have hDC : Dc ≤ C := by linarith
    have hHx_le : ∀ i ∈ Finset.range U'.first, (Hx i).constant ≤ C := fun i hi => by
      have h : (Hx i).constant ≤ ∑ j ∈ Finset.range U'.first, (Hx j).constant :=
        Finset.single_le_sum (f := fun j => (Hx j).constant)
          (fun j _ => (Hx j).constant_positive.le) hi
      linarith
    have hcb_le : ∀ i ∈ Finset.range U'.first, ∀ j l, (cb i j l).constant ≤ C := by
      intro i hi j l
      have h1 : (cb i j l).constant ≤ ∑ l', (cb i j l').constant :=
        Finset.single_le_sum (f := fun l' => (cb i j l').constant)
          (fun l' _ => (cb i j l').constant_positive.le) (Finset.mem_univ l)
      have h2 : ∑ l', (cb i j l').constant ≤ ∑ j', ∑ l', (cb i j' l').constant :=
        Finset.single_le_sum (f := fun j' => ∑ l', (cb i j' l').constant)
          (fun j' _ => Finset.sum_nonneg fun l' _ => (cb i j' l').constant_positive.le)
          (Finset.mem_univ j)
      have h3 : ∑ j', ∑ l', (cb i j' l').constant ≤
          ∑ i' ∈ Finset.range U'.first, ∑ j', ∑ l', (cb i' j' l').constant :=
        Finset.single_le_sum (f := fun i' => ∑ j', ∑ l', (cb i' j' l').constant)
          (fun i' _ => Finset.sum_nonneg fun j' _ => Finset.sum_nonneg fun l' _ =>
            (cb i' j' l').constant_positive.le) hi
      linarith
    have hHx_le' : ∀ i : ℕ, i < U'.first → (Hx i).constant ≤ C := fun i hi =>
      hHx_le i (Finset.mem_range.2 hi)
    obtain ⟨Mt, hMt⟩ : ∃ Mt : ℝ, Mt = ∑ i ∈ Finset.range U'.first,
        max 0 (max (Sx i) (Sb i) - (t i).workingAnchor) := ⟨_, rfl⟩
    have hMn : 0 ≤ Mt := by
      rw [hMt]; exact Finset.sum_nonneg fun i _ => le_max_left _ _
    obtain ⟨Pt, hPt⟩ : ∃ Pt : ℕ, Pt = U'.polylogPower +
        ∑ i ∈ Finset.range U'.first, (Hx i).polylogPower := ⟨_, rfl⟩
    have hnnE : ∀ u, 0 ≤ U'.error.value u + ∑ i ∈ Finset.range U'.first, (Hx i).error.value u :=
      fun u => add_nonneg (U'.error.nonnegative u)
        (Finset.sum_nonneg fun i _ => (Hx i).error.nonnegative u)
    have htendE : Tendsto (fun u => U'.error.value u +
        ∑ i ∈ Finset.range U'.first, (Hx i).error.value u) atTop (𝓝 0) := by
      have h := U'.error.tends_zero.add
        (tendsto_finset_sum (Finset.range U'.first) fun i _ => (Hx i).error.tends_zero)
      simpa using h
    obtain ⟨errM, herrM⟩ : ∃ E' : VanishingModulus, ∀ u, E'.value u = U'.error.value u +
        ∑ i ∈ Finset.range U'.first, (Hx i).error.value u :=
      ⟨⟨fun u => U'.error.value u + ∑ i ∈ Finset.range U'.first, (Hx i).error.value u,
        hnnE, htendE⟩, fun u => rfl⟩
    have hnnX : ∀ p u, 0 ≤ (U'.exceptional_error p).value u +
        ∑ i ∈ Finset.range U'.first, ((Hx i).exceptional_error p).value u :=
      fun p u => add_nonneg ((U'.exceptional_error p).nonnegative u)
        (Finset.sum_nonneg fun i _ => ((Hx i).exceptional_error p).nonnegative u)
    have htendX : ∀ p, Tendsto (fun u => (U'.exceptional_error p).value u +
        ∑ i ∈ Finset.range U'.first, ((Hx i).exceptional_error p).value u) atTop (𝓝 0) := by
      intro p
      have h := (U'.exceptional_error p).tends_zero.add
        (tendsto_finset_sum (Finset.range U'.first) fun i _ => ((Hx i).exceptional_error p).tends_zero)
      simpa using h
    obtain ⟨excM, hexcM⟩ : ∃ X' : ℕ → VanishingModulus, ∀ p u, (X' p).value u =
        (U'.exceptional_error p).value u +
          ∑ i ∈ Finset.range U'.first, ((Hx i).exceptional_error p).value u :=
      ⟨fun p => ⟨fun u => (U'.exceptional_error p).value u +
          ∑ i ∈ Finset.range U'.first, ((Hx i).exceptional_error p).value u,
        hnnX p, htendX p⟩, fun p u => rfl⟩
    refine ⟨J', Mt + max 0 (Real.log Sup.width - L), Sup.width, C, Pt, errM, excM, μ', hJ',
      add_nonneg hMn (le_max_left _ _), Sup.width_large, ?_⟩
    intro i S₀ hS₀
    have hmax0 : 0 ≤ max 0 (Real.log Sup.width - L) := le_max_left _ _
    have hmaxR : Real.log Sup.width - L ≤ max 0 (Real.log Sup.width - L) := le_max_right _ _
    have hLw : L ≤ (t i).workingAnchor := by
      rw [hwa i]; exact (le_max_left _ _).trans (hlate i)
    have hlogS : Real.log Sup.width ≤ S₀ := by linarith
    have hanc : (t i).workingAnchor ≤ S₀ := by linarith
    unfold ChartPathControlFrom
    refine ⟨Cx i, hCxdet i, ?_, ?_, ?_, ?_⟩
    · -- the estimates from the start `S₀`
      by_cases hi : i < U'.first
      · have key : max 0 (max (Sx i) (Sb i) - (t i).workingAnchor) ≤ Mt := by
          rw [hMt]
          exact Finset.single_le_sum (f := fun j => max 0 (max (Sx j) (Sb j) -
            (t j).workingAnchor)) (fun j _ => le_max_left _ _) (Finset.mem_range.2 hi)
        have h2 := le_max_right 0 (max (Sx i) (Sb i) - (t i).workingAnchor)
        have h3 := le_max_left (Sx i) (Sb i)
        have hSxS : Sx i ≤ S₀ := by linarith
        refine ⟨pathEstimates_laterKeep (Hx i) hSxS, ?_, ?_, ?_, ?_⟩
        · show (Hx i).constant ≤ C
          exact hHx_le' i hi
        · show (Hx i).polylogPower ≤ Pt
          have h : (Hx i).polylogPower ≤ ∑ j ∈ Finset.range U'.first, (Hx j).polylogPower :=
            Finset.single_le_sum (f := fun j => (Hx j).polylogPower)
              (fun j _ => Nat.zero_le _) (Finset.mem_range.2 hi)
          rw [hPt]
          omega
        · intro u
          show (Hx i).error.value u ≤ errM.value u
          rw [herrM]
          have h : (Hx i).error.value u ≤ ∑ j ∈ Finset.range U'.first, (Hx j).error.value u :=
            Finset.single_le_sum (f := fun j => (Hx j).error.value u)
              (fun j _ => (Hx j).error.nonnegative u) (Finset.mem_range.2 hi)
          linarith [U'.error.nonnegative u]
        · intro power u
          show ((Hx i).exceptional_error power).value u ≤ (excM power).value u
          rw [hexcM]
          have h : ((Hx i).exceptional_error power).value u ≤
              ∑ j ∈ Finset.range U'.first, ((Hx j).exceptional_error power).value u :=
            Finset.single_le_sum (f := fun j => ((Hx j).exceptional_error power).value u)
              (fun j _ => ((Hx j).exceptional_error power).nonnegative u) (Finset.mem_range.2 hi)
          linarith [(U'.exceptional_error power).nonnegative u]
      · have hiU : U'.first ≤ i + q₀ := by omega
        have hstart : (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working ≤ S₀ := by
          have := hwa i
          linarith [(ht i).workingAnchor_eq, hB0]
        obtain ⟨Hu, hu1, hu2, hu3, hu4⟩ := hunif i hiU
        have hstartV' : (V'.path (i + q₀)).anchor - seedBackstep (X.plan R).working ≤ S₀ := by
          have := hanch (i + q₀)
          linarith [hstart]
        refine ⟨pathEstimates_laterKeep Hu hstartV', ?_, ?_, ?_, ?_⟩
        · show Hu.constant ≤ C
          linarith
        · show Hu.polylogPower ≤ Pt
          rw [hPt]
          omega
        · intro u
          show Hu.error.value u ≤ errM.value u
          rw [herrM]
          have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range U'.first) =>
            (Hx j).error.nonnegative u
          linarith [hu3 u]
        · intro power u
          show (Hu.exceptional_error power).value u ≤ (excM power).value u
          rw [hexcM]
          have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range U'.first) =>
            ((Hx j).exceptional_error power).nonnegative u
          linarith [hu4 power u]
    · -- the backgrounds of order J'
      intro j l
      by_cases hi : i < U'.first
      · have key : max 0 (max (Sx i) (Sb i) - (t i).workingAnchor) ≤ Mt := by
          rw [hMt]
          exact Finset.single_le_sum (f := fun j => max 0 (max (Sx j) (Sb j) -
            (t j).workingAnchor)) (fun j _ => le_max_left _ _) (Finset.mem_range.2 hi)
        have h2 := le_max_right 0 (max (Sx i) (Sb i) - (t i).workingAnchor)
        have hSbS : Sb i ≤ S₀ := by
          have := le_max_right (Sx i) (Sb i)
          linarith
        obtain ⟨hc1, hc2, hc3⟩ := hcb i j l
        refine ⟨cb i j l, ?_, ?_, hc3, hcb_le i (Finset.mem_range.2 hi) j l⟩
        · intro z hz
          exact hc1 ⟨lt_of_le_of_lt hSbS hz.1, hz.2⟩
        · intro z hz
          exact hc2 ⟨lt_of_le_of_lt hSbS hz.1, hz.2⟩
      · have hiU : U'.first ≤ i + q₀ := by omega
        have hq : V'.first ≤ i + q₀ := U'.first_after.trans hiU
        have hstart : (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working ≤ S₀ := by
          have := hwa i
          linarith [(ht i).workingAnchor_eq, hB0]
        have hmemU : ∀ z : ℂ, z ∈ angularRange (V'.path (i + q₀)) j V'.width
            ((V'.path (i + q₀)).anchor - seedBackstep (X.plan R).working) ↔
            z ∈ angularRange (V.path (i + q₀)) j Sup.width
              ((V.path (i + q₀)).anchor - seedBackstep (X.plan R).working) := by
          intro z
          rw [hVV', hV'w]
        refine ⟨V'.background (i + q₀) true j l, ?_, ?_, ?_, le_trans (V'.background_bound _ _ _ _) hC_V⟩
        · intro z hz
          apply V'.background_domain (i + q₀) hq true j l
          rw [hmemU]
          have hz2 : z ∈ angularRange (V.path (i + q₀)) j Sup.width S₀ := by
            obtain ⟨hs, hsa, hpe⟩ := hpath i
            rw [hpe] at hz
            exact hz
          exact ⟨lt_of_le_of_lt (by linarith) hz2.1, hz2.2⟩
        · intro z hz
          have hmz : z ∈ angularRange (V'.path (i + q₀)) j V'.width
              ((V'.path (i + q₀)).anchor - seedBackstep (X.plan R).working) := by
            rw [hmemU]
            obtain ⟨hs, hsa, hpe⟩ := hpath i
            rw [hpe] at hz
            exact ⟨lt_of_le_of_lt (by linarith) hz.1, hz.2⟩
          exact (V'.current_background (i + q₀) hq true j l hmz).trans
            (by rw [hV'd (i + q₀) true j, (ht i).ord_value]; rfl)
        · intro u
          obtain ⟨hs, hsa, hpe⟩ := hpath i
          rw [V'.real_background (i + q₀) true j l u, hpe, hVV'] <;> rfl
    · -- the ordinary test of order N' from the start `S₀`, on the strip of half width one
      let O : OrdinaryTest n b N' :=
        { domain := {z : ℂ | |z.im| < 1}
          domain_open := isOpen_lt (by fun_prop : Continuous fun z : ℂ => |z.im|) continuous_const
          value := (t i).ordinary.value
          holomorphic := (t i).ordinary.holomorphic.mono (fun z hz => (hdom i z).mpr hz)
          real_symmetric := fun z hz hzs =>
            (t i).ordinary.real_symmetric z ((hdom i z).mpr hz) ((hdom i (star z)).mpr hzs)
          start := S₀
          halfWidth := 1
          halfWidth_positive := one_pos
          forward_domain := fun z _ hz => hz
          real_reference := (t i).ordinary.real_reference
          real_agreement := fun u _ =>
            (t i).ordinary.real_agreement u ((hdom i (u : ℂ)).mpr (by simp))
          return_to_germ := (t i).ordinary.return_to_germ
          slow_jets := fun j a ha haN => squeeze_zero_norm
            (f := fun u => realJet a (fun v => ((t i).ordinary.real_reference v j : ℂ)) u)
            (fun u => hjet' i j a haN u ha) μ'.tends_zero }
      refine ⟨O, rfl, le_refl _, le_add_of_nonneg_right zero_le_one, ?_, ?_⟩
      · intro z hz
        rw [hCxreg i]
        exact Sup.region_strip (i + q₀) hz
      · intro j r hr hrN u _
        exact hjet' i j r hrN u hr
    · have hWpos : 0 < Sup.width := by linarith [Sup.width_large]
      have hstartI : ∃ s : ℝ, s ≤ S₀ ∧ Nonempty (PathEstimates (t i).path (fun _ _ =>
          chartDetermination E (t i).path (t i).ordinary.value (Cx i).region (Cx i).region_open
            (Cx i).analytic) N' Sup.width s) := by
        by_cases hi : i < U'.first
        · have key : max 0 (max (Sx i) (Sb i) - (t i).workingAnchor) ≤ Mt := by
            rw [hMt]
            exact Finset.single_le_sum (f := fun j => max 0 (max (Sx j) (Sb j) -
              (t j).workingAnchor)) (fun j _ => le_max_left _ _) (Finset.mem_range.2 hi)
          have h2 := le_max_right 0 (max (Sx i) (Sb i) - (t i).workingAnchor)
          have h3 := le_max_left (Sx i) (Sb i)
          exact ⟨Sx i, by linarith, ⟨Hx i⟩⟩
        · have hiU : U'.first ≤ i + q₀ := by omega
          have hstart : (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working ≤ S₀ := by
            have := hwa i
            linarith [(ht i).workingAnchor_eq, hB0]
          obtain ⟨Hu, -⟩ := hunif i hiU
          have hanch' := hanch (i + q₀)
          exact ⟨(V'.path (i + q₀)).anchor - seedBackstep (X.plan R).working,
            by linarith, ⟨Hu⟩⟩
      have hstrip : ∀ (j : Fin m) (z : ℂ), z ∈ angularRange (t i).path j Sup.width S₀ →
          |z.im| < 1 := by
        intro j z hz
        obtain ⟨s, hs, ⟨H⟩⟩ := hstartI
        have hPs : (t i).path.start < z.re := by
          rw [(ht i).path_start]
          linarith [hz.1, (ht i).workingAnchor_eq, hB0]
        have hexp : Real.exp z.re ≤ (t i).path.rate j z.re :=
          exp_le_rate_of_estimates H j hPs (lt_of_le_of_lt hs hz.1)
        have hrate_pos : 0 < (t i).path.rate j z.re := lt_of_lt_of_le (Real.exp_pos _) hexp
        have hWle : Sup.width ≤ Real.exp z.re :=
          calc Sup.width = Real.exp (Real.log Sup.width) := (Real.exp_log hWpos).symm
            _ ≤ Real.exp z.re := Real.exp_le_exp.2 (by linarith [hz.1])
        have hdiv : Sup.width / (t i).path.rate j z.re ≤ 1 :=
          (div_le_one hrate_pos).2 (hWle.trans hexp)
        exact lt_of_lt_of_le hz.2 hdiv
      intro j z hz
      have hder : ‖deriv (t i).ordinary.value z‖ ≤
          (2 * max Kb 0 * Real.exp (seedRate (X.plan R).working ^ 2) *
            (1 + seedRate (X.plan R).working)) * aimedRate (X.plan R).working X₀ (i + q₀) := by
        rw [(ht i).ord_value]
        exact norm_deriv_expInterpolant_le b
          (fun j => T.point (σ₀ (i + q₀)) (Fin.castAdd k j))
          (aimedRate_pos (X.plan R).working X₀ (i + q₀))
          (aimedRate_le (X.plan R).working X₀ (i + q₀))
          (fun j => (hKb _ (T.ordinary_range (σ₀ (i + q₀))) j).1)
          (aimedCenter X₀ (i + q₀)) (hstrip j z hz)
      have hD' : (2 * max Kb 0 * Real.exp (seedRate (X.plan R).working ^ 2) *
            (1 + seedRate (X.plan R).working)) * aimedRate (X.plan R).working X₀ (i + q₀) ≤ Dc := by
        rw [hDc]
        exact mul_le_mul_of_nonneg_left (aimedRate_le (X.plan R).working X₀ (i + q₀)) hCd0
      exact (hder.trans hD').trans hDC
  · intro i
    refine ⟨hlog i, fun c => ⟨Hm,
      hHm_cov c (i + shift),
      fun sign j z hz e he => ?_⟩⟩
    have hre : (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working / 2 < z.re := by
      have h1 := hz.1
      rw [(t i).geometry.common_start sign j, (ht i).geom_commonStart] at h1
      unfold seedBackstep; linarith [(X.plan R).working.backstep_positive]
    change e.2 ≤ e.1.eval (t i).path z.re
    rw [rateExpression_eval_eq_of_referenceLog (ht i).path_referenceLog (ht i).path_anchor]
    exact hMember (i + q₀) (by dsimp [q₀, shift]; omega) z.re (by
      change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < z.re
      linarith) e he



/- Proof sketch (it sits at the end of this file so that its private lemmas are visible).
source: 02-flags.tex:338–407,429–487; 03-separation.tex:91–112,1211–1218,1237,1277–1284,1335–1392.
idea: the proof of `suppliedFree_aimedTestsProfile` (through `suppliedFree_aimedTestsProfile_construct`
above), verbatim, with one more conjunct, `ChartFamilyStarts E I.test` (PathSupply/FamilyStarts.lean).
Fix the order `N`. Take `J` with `N + 2 ≤ J` and the uniform estimates `U_N` from
`Packages.flag_path_estimates hA' hB0.le X₀ N`, and the variation `V_N` of `Sup.variations J` (same
paths `Sup.path`, width `Sup.width`, first index `Sup.first`, chart determinations on `Sup.region`).
The members are `tst i` at the index `i + q₀`, on `FreePath.withStart (V.path (i + q₀)) s` (same domain,
free logarithms, reference logarithms and backgrounds; anchor = working anchor, `AimedMemberSpec`),
with the chart context of `exists_aimedMember` (its region is `Sup.region (i + q₀)`) whose chart
determination is the test's. For `i + q₀ ≥ U_N.first`: the estimates of `U_N` from
`(V_N.path (i + q₀)).anchor − B` with the common constant, polylog power, error and exceptional errors,
moved to the test path and to every later start (`PathEstimates.exists_later`), as `seed_estimates`
(SeedFamilyData.lean:62) does per member; backgrounds of order `J` from `V_N.background`, as
`seed_backgrounds`. The finitely many members below `U_N.first`: from their contexts at orders `N` and
`J`, at one later start, with finite maxima of the offsets and constants. Ordinary tests of order `N`:
the aimed interpolants `b + (x_q − b) e^{−(δ_q (u − c_q))²}` on the strip of half width one inside
the chart region, started at `S₀` (the start may lie at most one unit after `S₀`), whose real jets of
every positive order are bounded by one vanishing modulus (`seedJet_bounds_aimed`, all orders). For the
finitely many members below `U_N.first`, `OrdinaryTest.exists_late` from one fixed order-`N` test of
each (`Cx.ordinary N 0`, its start below `S₀` once `M` exceeds it) gives the start `S₀ + 1` and one
modulus for every `S₀` (the cut domains decrease in `S₀`). `M := max (offsets) 0`, width `Sup.width`.
constants: as in `suppliedFree_aimedTestsProfile`. -/
/-- `suppliedFree_aimedTestsProfile` whose aimed families also have the later-order chart controls
from common starts (`ChartFamilyStarts`).
Source: 02-flags.tex:338–407,429–487; 03-separation.tex:911–919,1211–1218,1277–1299,1335–1392. -/
theorem suppliedFree_aimedTestsProfile_starts (X : FrameDispersal E) {p : ℕ}
    (M : Fin p → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working)
    (hT : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ (σ : ℕ → ℕ) (lead : ℕ → ℝ) (I : ControlledPacketTests F b (X.plan R).working ℕ)
      (Ev : ∀ q, PacketEvaluation X.core (I.test q)),
      SuppliedFreeFamily X I Ev ∧ StrictMono σ ∧ (∀ q, 0 ≤ lead q) ∧
      Tendsto lead atTop atTop ∧
      (∀ q, (I.test q).path.anchor = (I.test q).workingAnchor) ∧
      (∀ q, (I.test q).input (((I.test q).workingAnchor + lead q : ℝ) : ℂ) =
        fun j => (T.point (σ q) j : ℂ)) ∧
      (∀ q, (Ev q).lift true X.core.firstBand = T.lift (σ q)) ∧
      (∀ backstep : ℝ, ∃ (width : ℝ) (slope : ℕ → ℝ), 0 < width ∧ Tendsto slope atTop (𝓝 0) ∧
        ∀ q (z : ℂ), (I.test q).workingAnchor - backstep ≤ z.re → |z.im| < width →
          z ∈ (I.test q).ordinary.domain ∧ ‖deriv (I.test q).ordinary.value z‖ ≤ slope q) ∧
      (∀ q z, OrdinaryConstraint b M ((I.test q).ordinary.value z)) ∧
      Hilbert16.PacketCalculus.TestsValueOffsetProfile I
        (fun q i => T.point (σ q) (Fin.castAdd k i))
        (fun q => (I.test q).workingAnchor + lead q) ∧
      ChartFamilyStarts E I.test := by
  obtain ⟨σ, lead, I, Ev, hI, hσ, hlead0, hleadlim, hanchor, hinput, hlift, hslow, hsub, hprof,
    hstarts, _⟩ := suppliedFree_aimedTestsProfile_starts_construct X M R T hT
  exact ⟨σ, lead, I, Ev, hI, hσ, hlead0, hleadlim, hanchor, hinput, hlift, hslow, hsub,
    hprof.toTestsValueOffsetProfile, hstarts⟩


/-- `suppliedFree_aimedTestsProfile_starts` with every member of the aimed family ready for the
members of the frame. Source: 02-flags.tex:288–336,429–487; 04-calculus.tex:46–70,704–790. -/
theorem suppliedFree_aimedTestsProfile_starts_ready (X : FrameDispersal E) {p : ℕ}
    (M : Fin p → Fin n → ℝ) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working)
    (hT : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ (σ : ℕ → ℕ) (lead : ℕ → ℝ) (I : ControlledPacketTests F b (X.plan R).working ℕ)
      (Ev : ∀ q, PacketEvaluation X.core (I.test q)),
      SuppliedFreeFamily X I Ev ∧ StrictMono σ ∧ (∀ q, 0 ≤ lead q) ∧
      Tendsto lead atTop atTop ∧
      (∀ q, (I.test q).path.anchor = (I.test q).workingAnchor) ∧
      (∀ q, (I.test q).input (((I.test q).workingAnchor + lead q : ℝ) : ℂ) =
        fun j => (T.point (σ q) j : ℂ)) ∧
      (∀ q, (Ev q).lift true X.core.firstBand = T.lift (σ q)) ∧
      (∀ backstep : ℝ, ∃ (width : ℝ) (slope : ℕ → ℝ), 0 < width ∧ Tendsto slope atTop (𝓝 0) ∧
        ∀ q (z : ℂ), (I.test q).workingAnchor - backstep ≤ z.re → |z.im| < width →
          z ∈ (I.test q).ordinary.domain ∧ ‖deriv (I.test q).ordinary.value z‖ ≤ slope q) ∧
      (∀ q z, OrdinaryConstraint b M ((I.test q).ordinary.value z)) ∧
      Hilbert16.PacketCalculus.TestsSlowValueOffsetProfile I
        (fun q i => T.point (σ q) (Fin.castAdd k i))
        (fun q => (I.test q).workingAnchor + lead q) ∧
      ChartFamilyStarts E I.test ∧ (∀ q, MemberReady X (I.test q)) := by
  exact suppliedFree_aimedTestsProfile_starts_construct X M R T hT

end Hilbert16.RawPackets.FrameDispersal
