import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorForwardStrip
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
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
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.OneRateLayers.PathSupply.FreeRuleStateData
import Hilbert16.OneRateLayers.PathSupply.PathStart
import Hilbert16.OneRateLayers.PathSupply.Pending.AngularRangeOpen
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartBackgroundDefect
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests
import Hilbert16.OneRateLayers.PathSupply.RealRates
import Hilbert16.OneRateLayers.PathSupply.SeedBackgrounds
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.PacketCalculus.ValueOffsetProfiles
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Context
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FamilyStarts
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FreeRuleStateData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Members
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.ProbeChartPathData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.ProbeControlledFamilyGeometry
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.ProbeTestGeometry
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Seeds
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFamilies
/-! # Chart path supply in a chart frame: `SuppliedFreeProbeTests`

The declarations of the chart path supply that read a chart dispersal, for a dispersal in a
chart frame (`FrameDispersal`). Source: `02-flags.tex:288–774`; `03-separation.tex:78–112`. -/

noncomputable section

namespace Hilbert16.RawPackets.FrameDispersal
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply Hilbert16.RawPackets
open Hilbert16.RawPackets.FramePathSupply
open private AimedContours.dominanceWeight AimedContours.exists_uniformContours_seed Regime Setup StandardKind analyticAt_probeInterpolant angularGeometry_exists_chartCut_real angularGeometry_exists_chartCut_real_at chartRooms_logRegion_of eval_withStart exists_aimedPaths exists_chartPath_of_Ioi_probe exists_probeContext exists_probeInterpolant_test_at exists_recomputedFlag_saturated exists_standardThreshold exp_le_rate explicit_smallestFree geometry ordinaryRoom_bounded probeBallOrdinaryRoom probeCeiling probeCeiling_pos probeCenter probeInitialRequest probeInterpolant probeInterpolant_anchor probeInterpolant_real probeJet_bounds probeMemberRate probeMemberRate_half_bound probeMemberRate_le probeMemberRate_le_sq probeMemberRate_le_tau probeMemberRate_mul_backstep_le probeMemberRate_pos probeOrdinary probeRate probeRate_compact probeSupply_followsFreeRules probeTargets_reindex probe_angularRange_withStart probe_estimates probe_member_pathEstimates probe_pathEstimates_transport probe_tail_ready rateExpression_eval_eq_of_referenceLog room saturated_subseq standardKind_clockFree standardKind_diverges standardKind_of_chartComparison subseqFlag tendsto_probeExp_real tests_valueOffsetProfile_of_probe from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests

open private ProbeChartPaths
  from Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.ProbeChartPathData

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


section ProbeSmoothExtension

end ProbeSmoothExtension

/-- Every neighborhood `K` of the complexified germ point contains the working ordinary room of a
planned request without retained joins, together with an open real neighborhood `room` of `b`
inside both the smaller working ordinary room and `X.core.ordinaryDomain`. -/
private theorem exists_probe_working_request (X : FrameDispersal E)
    (K : Set (ComplexSpace n)) (hKb : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    ∃ (R : PacketRequest m n k b) (room : Set (Space n)),
      IsOpen room ∧ b ∈ room ∧
      (X.plan R).working.retainedJoins = ∅ ∧
      (X.plan R).working.ordinary.larger ⊆ K ∧
      (∀ t ∈ room, (fun j => (t j : ℂ)) ∈ (X.plan R).working.ordinary.smaller) ∧
      ∀ t ∈ room, t ∈ X.core.ordinaryDomain := by
  obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhds_iff.mp hKb
  have hr : 0 < ε / 4 := by positivity
  let R := probeInitialRequest (m := m) (k := k) (probeBallOrdinaryRoom (b := b) hr)
  let room : Set (Space n) :=
    {t | (fun j => (t j : ℂ)) ∈ (X.plan R).working.ordinary.smaller}
  have hcont : Continuous (fun (t : Space n) (j : Fin n) => (t j : ℂ)) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  have hroom_open : IsOpen room :=
    (X.plan R).working.ordinary.smaller_open.preimage hcont
  have hb_room : b ∈ room := (X.plan R).working.ordinary.contains_germ
  have hjoins : (X.plan R).working.retainedJoins = ∅ := by
    rw [X.plan_joins]
    rfl
  have hR_sub_K : R.ordinary.larger ⊆ K := by
    intro z hz
    apply hεK
    change z ∈ Metric.ball (fun j => (b j : ℂ)) (2 * (ε / 4)) at hz
    rw [Metric.mem_ball] at hz ⊢
    linarith
  have hlarger_sub_K : (X.plan R).working.ordinary.larger ⊆ K :=
    (X.plan R).refines.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hR_sub_K
  refine ⟨R, room, hroom_open, hb_room, hjoins, hlarger_sub_K, fun _ ht => ht, fun t ht => ?_⟩
  exact X.ordinary_room R t
    ((X.plan R).working.ordinary.closure_inside (subset_closure ht))


section ProbeTargets

private theorem exists_probeTargets_at (X : FrameDispersal E)
    {W : PacketRequest m n k b} (t : Space n)
    (ht_ord : t ∈ X.core.ordinaryDomain)
    (ht_small : (fun j => (t j : ℂ)) ∈ W.ordinary.smaller) :
    ∃ T₀ : PacketTargets X.core W,
      ∀ q j, T₀.point q (Fin.castAdd k j) = t j := by
  have htC : t ∈ C.ordinaryDomain :=
    E.ball_inside (Metric.ball_subset_closedBall (X.ordinaryDomain_frame ▸ ht_ord))
  obtain ⟨q_free, hq_free⟩ := eventually_atTop.1 X.reference_free
  let F_seq : ℕ → Space k := fun q l => C.reference (q + q_free) (Fin.natAdd n l)
  have hF_X : ∀ q, F_seq q ∈ X.freeDomain := fun q => hq_free (q + q_free) (by omega)
  have hF_C : ∀ q, F_seq q ∈ C.freeDomain := fun q => X.freeDomain_inside (hF_X q)
  let point₀ : ℕ → Space (n + k) := fun q => Fin.append t (F_seq q)
  have hpoint₀_ord : ∀ q, (fun j => point₀ q (Fin.castAdd k j)) = t := by
    intro q; funext j; exact Fin.append_left t (F_seq q) j
  have hpoint₀_free : ∀ q, (fun l => point₀ q (Fin.natAdd n l)) = F_seq q := by
    intro q; funext l; exact Fin.append_right t (F_seq q) l
  have hpoint₀_adm : ∀ q, point₀ q ∈ X.core.realDomain := by
    intro q
    rw [X.core.real_domain_product]
    rw [hpoint₀_ord, hpoint₀_free]
    exact ⟨ht_ord, X.core_freeDomain ▸ hF_X q⟩
  have hshift_mono : StrictMono (fun q : ℕ => q + q_free) :=
    fun _ _ h => Nat.add_lt_add_right h q_free
  let A_ref : FlagSequence F := subseqFlag C.flag (fun q => q + q_free) hshift_mono
  have hA_ref : Saturated A_ref := saturated_subseq C.flag_saturated hshift_mono
  have hB_ref : ∀ q i, |A_ref.background q i| ≤ C.backgroundBound := by
    intro q i
    change |C.flag.background (q + q_free) i| ≤ C.backgroundBound
    rw [C.reference_background (q + q_free)]
    have hnorm := C.background_bounded _ (C.reference_ordinary (q + q_free))
    have hi := norm_le_pi_norm (C.background (fun j => C.reference (q + q_free) (Fin.castAdd k j))) i
    rw [Real.norm_eq_abs] at hi
    exact hi.trans hnorm
  have href_decomp : ∀ q, C.reference (q + q_free) =
      Fin.append (fun j => C.reference (q + q_free) (Fin.castAdd k j)) (F_seq q) := by
    intro q
    funext r
    refine Fin.addCases (fun j => ?_) (fun l => ?_) r
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  obtain ⟨A', hA'_sat, hA'_sc, hA'_bg⟩ := exists_recomputedFlag_saturated A_ref hA_ref
    C.backgroundBound hB_ref (fun q => C.scale (point₀ q)) (C.background t)
    (fun q i => C.positive t htC (F_seq q) (hF_C q) i)
    (fun q l => by
      change C.scale (Fin.append t (F_seq q)) (F.freeNode l) =
        C.flag.scale (q + q_free) (F.freeNode l)
      rw [C.free_identity t htC (F_seq q) (hF_C q) l, C.reference_scale (q + q_free),
        href_decomp q, C.free_identity _ (C.reference_ordinary (q + q_free)) (F_seq q) (hF_C q) l])
    (fun q i hi => C.dependency t htC (F_seq q) (hF_C q) i hi)
  refine ⟨{
    firstBand := X.core.firstBand
    firstBand_zero := X.core.firstBand_zero
    point := point₀
    point_admissible := hpoint₀_adm
    lift := fun q => X.core.realLift (point₀ q)
    lift_real := fun _ => rfl
    central := fun q => X.core.realCentral (point₀ q) (hpoint₀_adm q)
    logarithm := fun q i => X.core.realLogarithm (point₀ q) (hpoint₀_adm q) i
    background := fun q i => X.core.realBackground (point₀ q) (hpoint₀_adm q) i
    logarithm_real := fun q i => X.core.real_logarithm_values (point₀ q) (hpoint₀_adm q) i
    background_real := fun q i => X.core.real_background_values (point₀ q) (hpoint₀_adm q) i
    ordinary_range := fun q => by simp only [point₀, Fin.append_left]; exact ht_small
    flag := A'
    flag_saturated := hA'_sat
    flag_scale := fun q i => by
      rw [hA'_sc]
      exact (X.scale_identity (point₀ q) (hpoint₀_adm q) i).symm
    flag_background := fun q i => by
      rw [hA'_bg]
      change C.background t i = (X.core.realBackground (point₀ q) (hpoint₀_adm q) i).value.re
      rw [X.background_identity (point₀ q) (hpoint₀_adm q) i, Complex.ofReal_re, hpoint₀_ord] },
    fun q j => Fin.append_left t (F_seq q) j⟩

end ProbeTargets

section ProbeInterpolant

end ProbeInterpolant

section ProbeFamily


private theorem exists_probeChartPaths (X : FrameDispersal E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working)) :
    ∃ P, ProbeChartPaths X R T σ₀ X₀ P := by
  classical
  obtain ⟨_, _, K_c, _, hKL, hKv⟩ := probeRate_compact (X.plan R).working
  have hq : ∀ q, ∃ P : FreePath F, P.domain = (X₀.path q).domain ∧
      P.start < (X₀.path q).anchor - seedBackstep (X.plan R).working ∧
      P.anchor = (X₀.path q).anchor ∧
      P.freeLog = (X₀.path q).freeLog ∧
      P.uncappedAnchor = (X₀.path q).uncappedAnchor ∧
      P.smallestNode = (X₀.path q).smallestNode ∧
      ∀ u, P.start < u → ∀ l,
        (P.referenceBackground u l : ℂ) = E.background (probeOrdinary T σ₀ X₀ q u) l := by
    intro q
    set P₀ := X₀.path q
    have hB0 : 0 < seedBackstep (X.plan R).working := seedBackstep_pos (X.plan R).working
    set c := P₀.anchor - seedBackstep (X.plan R).working - 1
    set s := max P₀.start (P₀.anchor - seedBackstep (X.plan R).working - 1 / 2)
    have hback : P₀.start < P₀.anchor - seedBackstep (X.plan R).working := X₀.backstep q
    have hcs : c < s := lt_of_lt_of_le (by dsimp [c]; linarith) (le_max_right _ _)
    have hsB : s < P₀.anchor - seedBackstep (X.plan R).working := max_lt hback (by linarith)
    have hsa : s < P₀.anchor := by linarith
    set x : Space n := fun j => T.point (σ₀ q) (Fin.castAdd k j)
    set δ := probeMemberRate (X.plan R).working X₀ q
    set τ := probeCenter X₀ q
    have hδpos : 0 < δ := probeMemberRate_pos (X.plan R).working X₀ q
    have hδle : δ ≤ probeRate (X.plan R).working := probeMemberRate_le (X.plan R).working X₀ q
    have hδB : δ * (seedBackstep (X.plan R).working + 2 + (q : ℝ)) ≤
        probeRate (X.plan R).working :=
      probeMemberRate_mul_backstep_le (X.plan R).working X₀ q
    have hBeff0 : 0 ≤ seedBackstep (X.plan R).working + 2 + (q : ℝ) := by
      have := Nat.cast_nonneg (α := ℝ) q; linarith
    have hxs : (fun j => (x j : ℂ)) ∈ (X.plan R).working.ordinary.smaller :=
      T.ordinary_range (σ₀ q)
    have hfq : probeOrdinary T σ₀ X₀ q = probeInterpolant b x δ τ := rfl
    have hlarger : ∀ u : ℝ, c < u →
        probeOrdinary T σ₀ X₀ q u ∈ (X.plan R).working.ordinary.larger := by
      intro u hcu
      rw [hfq]
      refine hKL (hKv x hxs δ τ (seedBackstep (X.plan R).working + 2 + (q : ℝ))
        hδpos hδle hBeff0 hδB (u : ℂ) ?_ (by simp))
      rw [Complex.ofReal_re]
      have hcu' : (X₀.path q).anchor - seedBackstep (X.plan R).working - 1 < u := hcu
      have hτ : τ = (X₀.path q).anchor + (q : ℝ) := rfl
      linarith
    obtain ⟨P, h1, h2, h3, h4, h5, h6, h7⟩ :=
      exists_chartPath_of_Ioi_probe E P₀ (probeOrdinary T σ₀ X₀ q) hcs (le_max_left _ _) hsa
        (fun u hcu => ⟨X.ordinary_chart R (hlarger u hcu), by
          rw [hfq]; exact analyticAt_probeInterpolant b x δ τ u⟩)
        (fun u hsu l => by
          have hcu : c < u := lt_trans hcs hsu
          have hreal := probeInterpolant_real b x δ τ u
          set t : Space n := fun j => b j + (x j - b j) * Real.exp (-δ * (u - τ))
          have hct : probeOrdinary T σ₀ X₀ q u = fun j => (t j : ℂ) := by rw [hfq, hreal]
          have hball := X.ordinaryDomain_frame ▸ X.ordinary_room R t (by rw [← hct]; exact hlarger u hcu)
          have := E.real_agreement t hball l
          rw [hct]
          change (E.background (complexify t) l).im = 0
          rw [this, Complex.ofReal_im])
    exact ⟨P, h1, h2 ▸ hsB, h3, h4, h5, h6, fun u hu => h7 u (h2 ▸ hu)⟩
  choose P hP using hq
  exact ⟨P, hP⟩

private theorem probe_controlledBackgrounds (X : FrameDispersal E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (P : ℕ → FreePath F) (hP : ProbeChartPaths X R T σ₀ X₀ P) (J : ℕ) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (q : ℕ) (l : Fin m) (D : Set ℂ), IsOpen D →
      D ⊆ {z | (P q).anchor - seedBackstep (X.plan R).working < z.re ∧ |z.im| < 1 / 2} →
      ∃ c : ControlledBackground J, c.domain = D ∧
        c.value = (fun z => E.background (probeOrdinary T σ₀ X₀ q z) l) ∧
        c.reference = (fun u => ((P q).referenceBackground u l : ℂ)) ∧ c.constant ≤ Cst := by
  obtain ⟨_, _, K_c, hK, hKL, hKv⟩ := probeRate_compact (X.plan R).working
  obtain ⟨Cst, hC, hCst⟩ := controlledBackground_of_compact E hK
    (hKL.trans (X.ordinary_chart R)) J
  refine ⟨Cst, hC, fun q l D hD hDs => ?_⟩
  obtain ⟨_, hstart, hanchor, -, -, -, hbg⟩ := hP q
  have hB0 : 0 < seedBackstep (X.plan R).working := seedBackstep_pos (X.plan R).working
  have hBeff0 : 0 ≤ seedBackstep (X.plan R).working + 2 + (q : ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) q; linarith
  have hδ : 0 < probeMemberRate (X.plan R).working X₀ q :=
    probeMemberRate_pos (X.plan R).working X₀ q
  have hδle : probeMemberRate (X.plan R).working X₀ q ≤ probeRate (X.plan R).working :=
    probeMemberRate_le (X.plan R).working X₀ q
  have hδB : probeMemberRate (X.plan R).working X₀ q *
      (seedBackstep (X.plan R).working + 2 + (q : ℝ)) ≤ probeRate (X.plan R).working :=
    probeMemberRate_mul_backstep_le (X.plan R).working X₀ q
  refine hCst (probeOrdinary T σ₀ X₀ q) ((P q).anchor - seedBackstep (X.plan R).working)
    (fun u => ((P q).referenceBackground u l : ℂ)) l D
    (fun z => analyticAt_probeInterpolant b _ _ _ z) (fun z hzre him => ?_) hD hDs ?_ ?_
  · refine hKv _ (T.ordinary_range _) _ _ (seedBackstep (X.plan R).working + 2 + (q : ℝ))
      hδ hδle hBeff0 hδB z ?_ him
    rw [hanchor] at hzre
    dsimp [probeCenter]
    linarith
  · have h1 : ContDiff ℝ (J + 1) (fun u => (P q).referenceBackground u l) :=
      ((contDiff_apply ℝ ℝ l).comp (P q).referenceBackground_smooth).of_le (by exact_mod_cast le_top)
    exact Complex.ofRealCLM.contDiff.comp h1
  · intro w hw
    show ((P q).referenceBackground w l : ℂ) = E.background (probeOrdinary T σ₀ X₀ q w) l
    exact hbg w (by linarith) l

private theorem probe_ranges_domain (X : FrameDispersal E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (hX₀_dom : ∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re})
    (P : ℕ → FreePath F) (hP : ProbeChartPaths X R T σ₀ X₀ P)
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

private theorem exists_probeFirst (X : FrameDispersal E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (hX₀_dom : ∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re})
    (P : ℕ → FreePath F) (hP : ProbeChartPaths X R T σ₀ X₀ P) :
    ∃ q₀ : ℕ, ∀ q, q₀ ≤ q → ∀ j : Fin m,
      angularRange (P q) j 4 ((P q).anchor - seedBackstep (X.plan R).working) ⊆
        {z | |z.im| < 1 / 2} := by
  obtain ⟨Cst, hC, hCst⟩ := probe_controlledBackgrounds X R T σ₀ X₀ P hP 1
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

private def probeFirst (X : FrameDispersal E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (hX₀_dom : ∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re})
    (P : ℕ → FreePath F) (hP : ProbeChartPaths X R T σ₀ X₀ P) : ℕ :=
  Classical.choose (exists_probeFirst X R T σ₀ hA' X₀ hX₀_dom P hP)

private theorem probe_ranges_strip (X : FrameDispersal E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (hX₀_dom : ∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re})
    (P : ℕ → FreePath F) (hP : ProbeChartPaths X R T σ₀ X₀ P)
    (q : ℕ) (hq : probeFirst X R T σ₀ hA' X₀ hX₀_dom P hP ≤ q) (j : Fin m) :
    angularRange (P q) j 4 ((P q).anchor - seedBackstep (X.plan R).working) ⊆
      {z | |z.im| < 1 / 2} :=
  Classical.choose_spec (exists_probeFirst X R T σ₀ hA' X₀ hX₀_dom P hP) q hq j

private theorem probe_ranges (X : FrameDispersal E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (hX₀_dom : ∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re})
    (P : ℕ → FreePath F) (hP : ProbeChartPaths X R T σ₀ X₀ P)
    (q : ℕ) (hq : probeFirst X R T σ₀ hA' X₀ hX₀_dom P hP ≤ q) (j : Fin m) :
    angularRange (P q) j 4 ((P q).anchor - seedBackstep (X.plan R).working) ⊆
      (P q).domain ∩ {z | |z.im| < 1 / 2} :=
  fun _ hz =>
    ⟨probe_ranges_domain X R T σ₀ X₀ hX₀_dom P hP q j 4 hz,
     probe_ranges_strip X R T σ₀ hA' X₀ hX₀_dom P hP q hq j hz⟩

private theorem chartVariationSupply_of_probePaths (X : FrameDispersal E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (hX₀_dom : ∀ q, (X₀.path q).domain = {z : ℂ | (X₀.path q).start < z.re})
    (P : ℕ → FreePath F) (hP : ProbeChartPaths X R T σ₀ X₀ P) :
    ∃ S : ChartVariationSupply E X₀ (probeOrdinary T σ₀ X₀), S.path = P := by
  classical
  have hfa : ∀ q, AnalyticOnNhd ℂ (probeOrdinary T σ₀ X₀ q) univ := fun q z _ =>
    analyticAt_probeInterpolant b _ _ _ z
  obtain ⟨_, _, K_c, -, hKL, hKv⟩ := probeRate_compact (X.plan R).working
  set qFirst := probeFirst X R T σ₀ hA' X₀ hX₀_dom P hP
  refine ⟨{ path := P
            region := fun _ => univ
            region_open := fun _ => isOpen_univ
            analytic := hfa
            region_strip := fun _ => subset_univ _
            width := 4
            width_large := le_rfl
            first := qFirst
            variations := fun J => ?_ }, rfl⟩
  obtain ⟨Cst, hC, hCst⟩ := probe_controlledBackgrounds X R T σ₀ X₀ P hP J
  have hc : ∀ (q : ℕ) (_ : Bool) (j l : Fin m), ∃ c : ControlledBackground J,
      c.domain = (if qFirst ≤ q then
        angularRange (P q) j 4 ((P q).anchor - seedBackstep (X.plan R).working) else ∅) ∧
      c.value = (fun z => E.background (probeOrdinary T σ₀ X₀ q z) l) ∧
      c.reference = (fun u => ((P q).referenceBackground u l : ℂ)) ∧ c.constant ≤ Cst := by
    intro q _ j l
    by_cases hq : qFirst ≤ q
    · rw [if_pos hq]
      exact hCst q l _ (isOpen_angularRange _ j _ _ (by norm_num))
        (fun z hz => ⟨hz.1, (probe_ranges X R T σ₀ hA' X₀ hX₀_dom P hP q hq j hz).2⟩)
    · rw [if_neg hq]
      exact hCst q l ∅ isOpen_empty (empty_subset _)
  choose c hcd hcv hcr hcC using hc
  have hval : ∀ q, qFirst ≤ q → ∀ j z, z ∈ angularRange (P q) j 4 ((P q).anchor -
      seedBackstep (X.plan R).working) → probeOrdinary T σ₀ X₀ q z ∈ E.domain := by
    intro q hq j z hz
    have hB0 : 0 < seedBackstep (X.plan R).working := seedBackstep_pos (X.plan R).working
    have hBeff0 : 0 ≤ seedBackstep (X.plan R).working + 2 + (q : ℝ) := by
      have := Nat.cast_nonneg (α := ℝ) q; linarith
    have hδ : 0 < probeMemberRate (X.plan R).working X₀ q :=
      probeMemberRate_pos (X.plan R).working X₀ q
    have hδle : probeMemberRate (X.plan R).working X₀ q ≤ probeRate (X.plan R).working :=
      probeMemberRate_le (X.plan R).working X₀ q
    have hδB : probeMemberRate (X.plan R).working X₀ q *
        (seedBackstep (X.plan R).working + 2 + (q : ℝ)) ≤ probeRate (X.plan R).working :=
      probeMemberRate_mul_backstep_le (X.plan R).working X₀ q
    have hre : (X₀.path q).anchor - seedBackstep (X.plan R).working < z.re := by
      have := hz.1
      rw [(hP q).2.2.1] at this
      exact this
    have him : |z.im| ≤ 1 := by
      have h2 : |z.im| < 1 / 2 := (probe_ranges X R T σ₀ hA' X₀ hX₀_dom P hP q hq j hz).2
      linarith
    exact X.ordinary_chart R (hKL (hKv _ (T.ordinary_range _) _ _
      (seedBackstep (X.plan R).working + 2 + (q : ℝ))
      hδ hδle hBeff0 hδB z (by change (X₀.path q).anchor + (q : ℝ) - _ ≤ _; linarith) him))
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
             chartDetermination E (P q) (probeOrdinary T σ₀ X₀ q) univ isOpen_univ (hfa q)
           background := c
           path_domain := fun q _ j _ hz => probe_ranges_domain X R T σ₀ X₀ hX₀_dom P hP q j 4 hz
           domain := fun q hq _ j z hz =>
             ⟨probe_ranges_domain X R T σ₀ X₀ hX₀_dom P hP q j 4 hz, mem_univ _, hval q hq j z hz⟩
           background_domain := fun q hq sign j l => by rw [hcd q sign j l, if_pos hq]
           current_background := fun q _ sign j l => by
             rw [hcv q sign j l]
             exact fun _ _ => rfl
           real_background := fun q sign j l u => by rw [hcr q sign j l]
           background_bound := hcC
           background_defect := fun q hq _ j l => ⟨0, fun z hz =>
             chartBackground_defect E (probeOrdinary T σ₀ X₀ q) l z (hval q hq j z hz)
               (hfa q z (mem_univ _))⟩ }, rfl, rfl, rfl, fun _ _ _ => rfl⟩

/-- Properties recorded for each selected late member of a probe family. -/
private structure ProbeMemberSpec (X : FrameDispersal E) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    {J : ℕ} {V : ControlledPathVariations X₀ J}
    {U : UniformPathEstimates V ((X.plan R).working.jetOrder + (X.plan R).working.taylorOrder)}
    (UC : UniformContourConstruction U (X.plan R).working.minimumSideWeight 2
      (probeCeiling (X.plan R).working))
    (q : ℕ) (t : PacketTest F n b (X.plan R).working) (Ev : PacketEvaluation X.core t) : Prop where
  path_start : t.path.start = (V.path q).anchor - (X.plan R).working.backstep
  path_anchor : t.path.anchor = (V.path q).anchor
  path_freeLog : t.path.freeLog = (V.path q).freeLog
  path_referenceLog : t.path.referenceLog = (V.path q).referenceLog
  path_referenceBackground : t.path.referenceBackground = (V.path q).referenceBackground
  ord_value : t.ordinary.value = probeOrdinary T σ₀ X₀ q
  ord_start : t.ordinary.start = (V.path q).anchor - (X.plan R).working.backstep - 1
  ord_halfWidth : t.ordinary.halfWidth = 1
  ord_domain : t.ordinary.domain =
    {z : ℂ | (V.path q).anchor - (X.plan R).working.backstep - 1 < z.re ∧ |z.im| < 1}
  ord_real_ref : t.ordinary.real_reference = fun u j => b j +
    (T.point (σ₀ q) (Fin.castAdd k j) - b j) *
      Real.exp (-probeMemberRate (X.plan R).working X₀ q * (u - probeCenter X₀ q))
  workingAnchor_eq : t.workingAnchor = (V.path q).anchor
  geom_commonStart : t.geometry.commonStart = (V.path q).anchor - (X.plan R).working.backstep
  geom_constant : t.geometry.constant ≤ UC.constant
  geom_error : ∀ u, t.geometry.error.value u ≤ UC.error.value u
  geom_polylog : t.geometry.polylogPower ≤ UC.polylogPower
  geom_buffer : t.geometry.bufferPower ≤ max UC.bufferPower 6
  geom_sideWeight : t.geometry.sideWeight =
    max (X.plan R).working.minimumSideWeight (AimedContours.dominanceWeight F)
  geom_epsilon : ∀ j, t.geometry.epsilon j = probeCeiling (X.plan R).working j
  room_broad : ∀ sign j, (t.geometry.room sign j).domain ⊆
    angularRange (V.path q) j V.width ((V.path q).anchor - seedBackstep (X.plan R).working)
  det_background : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → ∀ l,
    (t.geometry.determination sign j).background z l = E.background (probeOrdinary T σ₀ X₀ q z) l
  ev_lift : Ev.lift = (fun _ j => flagBandLift t.path j)
  chart_bg_eval : ChartFrameBackgroundEvaluation E X.regular Ev
  supplied_test : SuppliedTest E t Ev.lift
  follows_free : FollowsFreeRules t.path
  rooms : ChartTestRooms E t

private theorem probeMemberSpec_of_geometry (X : FrameDispersal E) (R : PacketRequest m n k b)
    (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    {J : ℕ} {V : ControlledPathVariations X₀ J}
    {U : UniformPathEstimates V ((X.plan R).working.jetOrder + (X.plan R).working.taylorOrder)}
    (UC : UniformContourConstruction U (X.plan R).working.minimumSideWeight 2
      (probeCeiling (X.plan R).working))
    (q : ℕ) (t : PacketTest F n b (X.plan R).working) (Ev : PacketEvaluation X.core t)
    (g : ProbeGeometrySpec X R T σ₀ X₀ UC q t)
    (hEvl : Ev.lift = (fun _ j => flagBandLift t.path j))
    (hEvc : ChartFrameBackgroundEvaluation E X.regular Ev) :
    ProbeMemberSpec X R T σ₀ X₀ UC q t Ev := by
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

private theorem exists_probeMember (X : FrameDispersal E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (hX₀_glob : X₀.GlobalRules)
    (P : ℕ → FreePath F) (hP : ProbeChartPaths X R T σ₀ X₀ P)
    (Sup : ChartVariationSupply E X₀ (probeOrdinary T σ₀ X₀)) (hSup : Sup.path = P)
    {J : ℕ} (V : ControlledPathVariations X₀ J) (_hVw : V.width = Sup.width)
    (hVp : V.path = Sup.path) (hVf : V.first = Sup.first)
    (hVd : ∀ q sign j, V.determination q sign j =
      chartDetermination E (V.path q) (probeOrdinary T σ₀ X₀ q) (Sup.region q)
        (Sup.region_open q) (Sup.analytic q))
    (U : UniformPathEstimates V ((X.plan R).working.jetOrder + (X.plan R).working.taylorOrder))
    (UC : UniformContourConstruction U (X.plan R).working.minimumSideWeight 2
      (probeCeiling (X.plan R).working))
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
      ProbeMemberSpec X R T σ₀ X₀ UC q t Ev := by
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
      (probeOrdinary T σ₀ X₀ q) (Sup.region q) (Sup.region_open q) (Sup.analytic q) := by
    intro sign j
    rw [hG₁d]
    exact (CC.determination sign j).trans (hVd q sign j)
  have hGdet : ∀ sign j, G.determination sign j = chartDetermination E P'
      (probeOrdinary T σ₀ X₀ q) (Sup.region q) (Sup.region_open q) (Sup.analytic q) := by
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
  set δ := probeMemberRate (X.plan R).working X₀ q
  obtain ⟨_, _, K_c, -, hKL, hKv⟩ := probeRate_compact (X.plan R).working
  have hBeff0 : 0 ≤ seedBackstep (X.plan R).working + 2 + (q : ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) q; linarith
  have hδpos : 0 < δ := probeMemberRate_pos (X.plan R).working X₀ q
  have hδle : δ ≤ probeRate (X.plan R).working := probeMemberRate_le (X.plan R).working X₀ q
  have hδB : δ * (seedBackstep (X.plan R).working + 2 + (q : ℝ)) ≤ probeRate (X.plan R).working :=
    probeMemberRate_mul_backstep_le (X.plan R).working X₀ q
  have hxs : (fun j => (x j : ℂ)) ∈ (X.plan R).working.ordinary.smaller := T.ordinary_range _
  obtain ⟨O, hOv, hOs, hOw, hOd, hOr⟩ := exists_probeInterpolant_test_at b x hδpos
    (probeCenter X₀ q) (X.plan R).working.jetOrder (s - 1)
  have hOf : O.value = probeOrdinary T σ₀ X₀ q := hOv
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
        have hre := hroom_re sign j z hz
        have him := hthinz sign j z hz
        refine ⟨by rw [hOd]; exact ⟨by linarith, him⟩, ?_⟩
        rw [hOv]
        refine hKL (hKv x hxs δ (probeCenter X₀ q)
          (seedBackstep (X.plan R).working + 2 + (q : ℝ))
          hδpos hδle hBeff0 hδB z ?_ him.le)
        have hanch : (V.path q).anchor = (X₀.path q).anchor := V.same_anchor q
        dsimp [probeCenter, s] at hre ⊢
        rw [hanch] at hre
        linarith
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
  have hctx : ∃ Cx : ChartPathContext E (V.path q) (probeOrdinary T σ₀ X₀ q),
      Cx.region = Sup.region q := by
    have h1 := exists_probeContext hA' Sup q
      (hVf ▸ (U.first_after.trans (UC.first_after.trans h))) (by rw [← hVp]; exact hdomX)
      (by rw [← hVp]; exact V.same_free q)
    rw [← hVp] at h1
    exact h1
  obtain ⟨Cx₀, hCx₀⟩ := hctx
  obtain ⟨Cx, hCx⟩ := (Cx₀.withStart hs hsa).congr hOf.symm
  have heps : ∀ j, t.geometry.epsilon j = probeCeiling (X.plan R).working j := by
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
      exact probeSupply_followsFreeRules hX₀_glob Sup q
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

end ProbeFamily

/- Proof sketch. Fix a request `R₀` without retained joins whose ordinary room lies in the
interior of `K` (`bounded_refinement_within` about the germ point); `R := R₀`, and the room is the
real part of the smaller ordinary room of `(X.plan R).working` (open, contains `b`). For `t` in it:
receding targets with ordinary part `t` and flag part the scales of explicit free paths
through the targets at `τ_q = a_q + Λ_q`, with path anchors at the working anchors `a_q`;
ordinary tests `b + (t − b) e^{−δ_q (z − τ_q)}` (entire, real-symmetric), `δ_q → 0`,
`Λ_q → ∞`, `δ_q Λ_q → 0`, `δ_q ≤ δ₀` with `δ₀` the seed rate of the room
(`seedRate`, PathSupply/Seeds.lean), so that the values on the strip stay in one compact subset of
the ordinary room. Chart paths, chart variations of every order and the family as for the seed
family (`chartVariationSupply_of_paths`, `exists_chart_seedFamily_of_supply`): uniform estimates
and contours of the working order, the chart cut, evaluations from the chart coverage; clock-free
readiness on forward rays by the uniform path estimates (`standardKind_tail_large`); common
angular controls; rate constant `2` from the path estimates.
Source: 03-separation.tex:1148–1166,1288–1299,1335–1374; 02-flags.tex:288–336;
04-calculus.tex:704–790. -/
/-- Exponential probe families of selected chart tests with explicit free-node paths, at planned
requests inside every compact neighbourhood of the germ point.
Source: 03-separation.tex:1148–1166,1288–1299,1335–1374; 02-flags.tex:288–336;
04-calculus.tex:704–790. -/
theorem suppliedFree_probeTests (X : FrameDispersal E)
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (hKb : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    ∃ (room : Set (Space n)) (deltaBound : ℝ), IsOpen room ∧ b ∈ room ∧ 0 < deltaBound ∧
      ∀ t ∈ room, ∃ (R : PacketRequest m n k b)
        (I : ControlledPacketTests F b (X.plan R).working ℕ)
        (Ev : ∀ q, PacketEvaluation X.core (I.test q))
        (targets : PacketTargets X.core (X.plan R).working) (delta lead : ℕ → ℝ),
        SuppliedFreeFamily X I Ev ∧
        (X.plan R).working.retainedJoins = ∅ ∧ (X.plan R).working.ordinary.larger ⊆ K ∧
        (fun j => (t j : ℂ)) ∈ (X.plan R).working.ordinary.smaller ∧
        (∀ q, 0 < delta q) ∧ Tendsto delta atTop (𝓝 0) ∧ (∀ q, delta q ≤ deltaBound) ∧
        (∀ q, 0 ≤ lead q) ∧ Tendsto lead atTop atTop ∧
        Tendsto (fun q => delta q * lead q) atTop (𝓝 0) ∧
        (∀ q, (I.test q).path.anchor = (I.test q).workingAnchor) ∧
        (∀ q j, targets.point q (Fin.castAdd k j) = t j) ∧
        (∀ q, (I.test q).input (((I.test q).workingAnchor + lead q : ℝ) : ℂ) =
          fun j => (targets.point q j : ℂ)) ∧
        (∀ q, (Ev q).lift true X.core.firstBand = targets.lift q) ∧
        ∀ q z j, (I.test q).ordinary.value z j =
          (b j : ℂ) + ((t j - b j : ℝ) : ℂ) *
            Complex.exp (-(delta q : ℂ) *
              (z - (((I.test q).workingAnchor + lead q : ℝ) : ℂ))) := by
  classical
  have _ := hK
  obtain ⟨R, room, hroom_open, hb_room, hjoins, hlarger_sub_K, ht_small, ht_ord⟩ :=
    exists_probe_working_request X K hKb
  obtain ⟨hρ0, hρ1, -⟩ := probeRate_compact (X.plan R).working
  refine ⟨room, probeRate (X.plan R).working, hroom_open, hb_room, hρ0, fun t ht => ?_⟩
  obtain ⟨T₀, hT₀_ord⟩ := exists_probeTargets_at X t (ht_ord t ht) (ht_small t ht)
  have hB0 : 0 < seedBackstep (X.plan R).working := seedBackstep_pos (X.plan R).working
  have hB2 : seedBackstep (X.plan R).working / 2 = (X.plan R).working.backstep + 3 := by
    unfold seedBackstep; ring
  have hbs := (X.plan R).working.backstep_nonnegative
  obtain ⟨σ₀, A', hA', X₀, hσ₀, _, hX₀_glob, hX₀_dom, hX₀_hit⟩ :=
    exists_aimedPaths T₀.flag T₀.flag_saturated X.nodes_pos (seedBackstep (X.plan R).working) hB0
  obtain ⟨P, hP⟩ := exists_probeChartPaths X R T₀ σ₀ X₀
  obtain ⟨Sup, hSup⟩ := chartVariationSupply_of_probePaths X R T₀ σ₀ hA' X₀ hX₀_dom P hP
  set N := (X.plan R).working.jetOrder + (X.plan R).working.taylorOrder
  obtain ⟨J, hJ, hU⟩ := Packages.flag_path_estimates_proof hA' hB0.le X₀ N
  have hJ1 : 1 ≤ J := by omega
  obtain ⟨V, hVw, hVp, hVf, hVd⟩ := Sup.variations J
  obtain ⟨U⟩ := hU V
  obtain ⟨UC, hUC⟩ := AimedContours.exists_uniformContours_seed U hB0
    (X.plan R).working.minimumSideWeight 2 (X.plan R).working.minimumSideWeight_positive
    ⟨le_rfl, by norm_num⟩ (probeCeiling (X.plan R).working) (probeCeiling_pos (X.plan R).working)
    hA' (by omega)
  obtain ⟨qBase, TfBase, hBaseFirst, hBaseKind, hBaseForward, hBaseGeometry⟩ :=
    exists_probeControlledFamily_geometry X R T₀ σ₀ hA' X₀ hX₀_glob P hP Sup hSup
      hJ1 V hVw hVp hVf hVd U UC hUC
  have hBaseRooms : ∀ i, ChartTestRooms E (TfBase.test i) := fun i =>
    (hBaseGeometry i).1.rooms
  obtain ⟨Hc, hHc_cmp, hHc⟩ := X.family_coverage R TfBase hBaseRooms
  obtain ⟨qCore, hCore⟩ := probe_tail_ready V hA' hJ1 Hc
    (fun e he => standardKind_of_chartComparison (hHc_cmp e he))
  let shift := qCore
  set q₀ := shift + qBase with hq₀
  let Tf := TfBase.reindex (fun i : ℕ => i + shift)
  let tst := Tf.test
  set Th := Tf.threshold with hTh
  have hThk : ∀ e ∈ Th.comparisons, StandardKind e.1 := hBaseKind
  have hfirst : ∀ i, UC.first ≤ i + q₀ := fun i => by dsimp [q₀]; omega
  have hgeo : ∀ i,
      let q := i + q₀
      let tst := Tf.test i
      ProbeGeometrySpec X R T₀ σ₀ X₀ UC q tst ∧
      (∀ sign j z, z ∈ (tst.geometry.room sign j).domain → ChartLogRegion tst.path j z) ∧
      (∃ (hs' : (V.path q).start ≤ (V.path q).anchor - (X.plan R).working.backstep)
        (hsa' : (V.path q).anchor - (X.plan R).working.backstep < (V.path q).anchor),
        tst.path = FreePath.withStart (V.path q)
          ((V.path q).anchor - (X.plan R).working.backstep) hs' hsa') ∧
      ∃ Cx : ChartPathContext E tst.path tst.ordinary.value, Cx.region = Sup.region q ∧
        ∀ sign j, tst.geometry.determination sign j =
          chartDetermination E tst.path tst.ordinary.value Cx.region Cx.region_open
            Cx.analytic := by
    intro i
    simpa only [Tf, ControlledPacketTests.reindex, q₀, Nat.add_assoc]
      using hBaseGeometry (i + shift)
  have hmem : ∀ i, ∃ Ev : PacketEvaluation X.core (tst i),
      ProbeMemberSpec X R T₀ σ₀ X₀ UC (i + q₀) (tst i) Ev := by
    intro i
    obtain ⟨g, hlog, -, Cx, -, hdet⟩ := hgeo i
    have hready : ∀ sign j z, z ∈ ((tst i).geometry.room sign j).domain →
        Hc.Ready (tst i).path z.re := by
      intro sign j z hz e he
      have hre := hz.1
      rw [(tst i).geometry.common_start sign j, g.geom_commonStart] at hre
      rw [rateExpression_eval_eq_of_referenceLog g.path_referenceLog g.path_anchor]
      exact hCore (i + q₀) (by dsimp [q₀, shift]; omega) z.re (by
        change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < z.re
        linarith) e he
    obtain ⟨Ev, hEvl, hEvc⟩ := X.chart_evaluation (X.ordinary_chart R) (tst i)
      Cx.region_open Cx.analytic Cx.smallest_free hdet hlog Hc (hHc (i + shift)) hready
    exact ⟨Ev, probeMemberSpec_of_geometry X R T₀ σ₀ X₀ UC (i + q₀) (tst i) Ev g hEvl hEvc⟩
  choose Ev htst using hmem
  obtain ⟨Kb, _, hKb_room⟩ := ordinaryRoom_bounded (X.plan R).working.ordinary
  let σ : ℕ → ℕ := fun q => σ₀ (q + q₀)
  have hσ : StrictMono σ := hσ₀.comp (fun _ _ h => Nat.add_lt_add_right h q₀)
  let targets : PacketTargets X.core (X.plan R).working := probeTargets_reindex T₀ σ hσ
  let delta : ℕ → ℝ := fun q => probeMemberRate (X.plan R).working X₀ (q + q₀)
  let lead : ℕ → ℝ := fun q => ((q + q₀ : ℕ) : ℝ)
  have hlead_top : Tendsto lead atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge M
    refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
    have h1 : (N₀ : ℝ) ≤ ((q + q₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ q + q₀)
    exact hN₀.trans h1
  have hden1_top : Tendsto (fun q : ℕ => ((q + q₀ : ℕ) : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 hlead_top
  have hinv_zero : Tendsto (fun q : ℕ => probeRate (X.plan R).working / (((q + q₀ : ℕ) : ℝ) + 1))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden1_top
  refine ⟨R, Tf, Ev, targets, delta, lead, ?_, hjoins, hlarger_sub_K, ht_small t ht,
    fun q => probeMemberRate_pos (X.plan R).working X₀ (q + q₀), ?_,
    fun q => probeMemberRate_le (X.plan R).working X₀ (q + q₀),
    fun q => Nat.cast_nonneg (q + q₀), hlead_top, ?_,
    fun q => ((htst q).path_anchor).trans ((htst q).workingAnchor_eq).symm,
    fun q j => hT₀_ord (σ q) j, ?_, ?_, ?_⟩
  · -- SuppliedFreeFamily X Tf Ev
    refine ⟨fun q => (htst q).chart_bg_eval, fun q => (htst q).supplied_test,
      fun q => (htst q).follows_free, ?_, ?_, ⟨?_⟩, ?_, ?_, fun q => (htst q).rooms⟩
    · refine ControlledPacketTests.UniformForwardThresholds.clockFree fun H hH bk hbk => ?_
      have hHk : ∀ e ∈ H.comparisons, StandardKind e.1 := by
        intro e he
        obtain ⟨t', ht', heq⟩ := hH e he
        rw [heq]
        exact hThk t' ht'
      obtain ⟨q₃, hq₃⟩ := probe_tail_ready V hA' hJ1 H hHk
      refine ⟨q₃, fun i hi u hu e he => ?_⟩
      change (tst i).workingAnchor - bk ≤ u at hu
      change e.2 ≤ e.1.eval (tst i).path u
      rw [rateExpression_eval_eq_of_referenceLog (htst i).path_referenceLog (htst i).path_anchor]
      rw [(htst i).workingAnchor_eq] at hu
      exact hq₃ (i + q₀) (by omega) u (by
        change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < u
        linarith) e he
    · exact fun e he => Or.inl (standardKind_clockFree (hThk e he))
    · exact
        { start := 0
          start_bound := fun i => by
            have hstrong : (tst i).geometry.commonStart ≤ max (tst i).path.start 0 := by
              rw [(htst i).geom_commonStart, (htst i).path_start]
              exact le_max_left _ _
            exact le_trans hstrong (max_le_max (le_max_left _ _) le_rfl)
          path_bound := fun i => by
            change (tst i).path.start ≤ max ((tst i).workingAnchor - (X.plan R).working.backstep) 0
            rw [(htst i).path_start, (htst i).workingAnchor_eq]
            exact le_trans (by linarith) (le_max_left _ _)
          polylogPower := UC.polylogPower
          polylog_bound := fun i => (htst i).geom_polylog
          bufferPower := max UC.bufferPower 6
          buffer_bound := fun i => (htst i).geom_buffer
          sideWeight := max (X.plan R).working.minimumSideWeight (AimedContours.dominanceWeight F)
          side_weight_bound := fun i => le_of_eq (htst i).geom_sideWeight
          epsilon := probeCeiling (X.plan R).working
          epsilon_positive := probeCeiling_pos (X.plan R).working
          epsilon_fixed := fun i j => (htst i).geom_epsilon j }
    · refine tendsto_atTop.2 fun M => ?_
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (X₀.anchors_diverge.eventually_ge_atTop M)
      refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
      change M ≤ (tst q).workingAnchor
      rw [(htst q).workingAnchor_eq, V.same_anchor]
      exact hN₀ (q + q₀) (by omega)
    · intro i j u hu
      change (tst i).geometry.commonStart < u at hu
      rw [(htst i).geom_commonStart] at hu
      have H := U.estimate (i + q₀) (UC.first_after.trans (hfirst i))
      have h1 := (H.first_bounds j u (by linarith)).1
      change (tst i).path.referenceLog j u ≤ 2 * deriv ((tst i).path.referenceLog j) u
      rw [(htst i).path_referenceLog]
      unfold FreePath.rate at h1
      linarith
  · -- Tendsto delta atTop (𝓝 0)
    refine squeeze_zero (fun q => (probeMemberRate_pos (X.plan R).working X₀ (q + q₀)).le)
      (fun q => ?_) hinv_zero
    set x : ℝ := ((q + q₀ : ℕ) : ℝ) + 1
    have hx1 : 1 ≤ x := by dsimp [x]; have := Nat.cast_nonneg (α := ℝ) (q + q₀); linarith
    have hx_le_sq : x ≤ x ^ 2 := by nlinarith
    exact (probeMemberRate_le_sq (X.plan R).working X₀ (q + q₀)).trans
      (div_le_div_of_nonneg_left hρ0.le (by positivity) hx_le_sq)
  · -- Tendsto (fun q => delta q * lead q) atTop (𝓝 0)
    refine squeeze_zero
      (fun q => mul_nonneg (probeMemberRate_pos (X.plan R).working X₀ (q + q₀)).le
        (Nat.cast_nonneg (q + q₀)))
      (fun q => ?_) hinv_zero
    set x : ℝ := ((q + q₀ : ℕ) : ℝ) + 1
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hlead_le : lead q ≤ x := by dsimp [lead, x]; linarith
    calc delta q * lead q
        ≤ (probeRate (X.plan R).working / x ^ 2) * x :=
          mul_le_mul (probeMemberRate_le_sq (X.plan R).working X₀ (q + q₀)) hlead_le
            (Nat.cast_nonneg _) (by positivity)
      _ = probeRate (X.plan R).working / x := by
          rw [sq]
          field_simp [hx_pos.ne']
  · -- Target hit at workingAnchor + lead q
    intro q
    have hcenter : (tst q).workingAnchor + lead q = probeCenter X₀ (q + q₀) := by
      change (tst q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
      rw [(htst q).workingAnchor_eq, V.same_anchor]
      rfl
    funext j
    change (tst q).input (((tst q).workingAnchor + lead q : ℝ) : ℂ) j = (T₀.point (σ q) j : ℂ)
    unfold PacketTest.input
    rw [hcenter, (htst q).ord_value, (htst q).path_freeLog, V.same_free]
    refine Fin.addCases ?_ ?_ j
    · intro j₀
      rw [Fin.append_left]
      unfold probeOrdinary
      rw [probeInterpolant_anchor]
    · intro l
      rw [Fin.append_right]
      let Q := σ₀ (q + q₀)
      have hhit : (X₀.path (q + q₀)).freeLog ((probeCenter X₀ (q + q₀) : ℝ) : ℂ) l =
          ((Real.log (T₀.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) :=
        hX₀_hit (q + q₀) l
      have hlog_eq : ((Real.log (T₀.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) =
          (T₀.logarithm Q (F.freeNode l)).value := by
        apply Complex.ext
        · rw [Complex.ofReal_re, T₀.flag_scale Q (F.freeNode l), Real.log_exp]
        · rw [Complex.ofReal_im, T₀.logarithm_real Q (F.freeNode l)]
      have hflag := (X.core.flag_identity true T₀.firstBand (T₀.lift Q)
        (fun i => (T₀.point Q i : ℂ)) (T₀.logarithm Q) (T₀.background Q)).1 l
      rw [hhit, hlog_eq]
      exact hflag
  · -- Lift identity
    intro q
    rw [(htst q).ev_lift]
    show flagBandLift (tst q).path X.core.firstBand = T₀.lift (σ q)
    rw [T₀.lift_real]
    unfold flagBandLift
    rw [if_pos X.core.firstBand_zero, X.realLift_frame]
  · -- Explicit linear exponential formula on ordinary.value
    intro q z j
    have hcenter : (tst q).workingAnchor + lead q = probeCenter X₀ (q + q₀) := by
      change (tst q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
      rw [(htst q).workingAnchor_eq, V.same_anchor]
      rfl
    change (tst q).ordinary.value z j = _
    rw [(htst q).ord_value, hcenter]
    change probeInterpolant b (fun j' => T₀.point (σ q) (Fin.castAdd k j'))
      (delta q) (probeCenter X₀ (q + q₀)) z j = _
    unfold probeInterpolant
    dsimp only
    rw [hT₀_ord (σ q) j]


/- Proof sketch. The proof of `suppliedFree_probeTests` above, with the target free coordinates
read from the regime sequence `W` instead of the chart reference. (1) Add
`exists_probeTargets_along`, the copy of `exists_probeTargets_at` (this file, ProbeTargets
section) with `F_seq q := fun l => W.point q (Fin.natAdd n l)` and no tail shift: `W.admissible q`
and `X.core.real_domain_product` put `F_seq q` in `X.freeDomain` for every `q`; the reference flag
is `W.flag` (`W.flag_saturated`), and the chart identities used for `C.reference`
(`C.reference_scale`, `C.reference_background`, `C.reference_ordinary`) are replaced by
`W.flag_scale`, `W.flag_background` with `X.core.realScale_identity` and
`X.core.realBackground_identity` at `W.point q` (free-node scales by `C.free_identity` at the
ordinary part of `W.point q`, which lies in `X.core.ordinaryDomain`); the background bound of the
reference flag comes from `C.background_bounded` at that ordinary part. It returns `T₀` with
`∀ q j, T₀.point q (Fin.castAdd k j) = t j` and
`∀ q, (fun l => T₀.point q (Fin.natAdd n l)) = fun l => W.point q (Fin.natAdd n l)`.
(2) Run the proof of `suppliedFree_probeTests` with this `T₀`; the final targets are
`probeTargets_reindex T₀ σ hσ` with `σ q = σ₀ (q + q₀)` strictly increasing, so the free link
holds with `index := σ`. (3) The equations `M`: the room and `t` are as before (the hypothesis
on `t` is not used for them); the ordinary tests are the exponential returns
`b + (t − b) e^{−δ_q (z − τ_q)}` (the formula conjunct), so every equation
`∑ i, M e i (w i − b i) = 0` holds at their values: it is the equation at `t` times the scalar
`e^{−δ_q (z − τ_q)}`.
Source: 03-separation.tex:1146–1166,1288–1299,1335–1374; 02-flags.tex:288–336;
05-elimination.tex:724–727. -/
/-- Exponential probe families of selected chart tests through targets whose free coordinates
are those of a given regime sequence along a strictly increasing index, at planned requests
inside every compact neighbourhood of the germ point.
Source: 03-separation.tex:1146–1166,1288–1299,1335–1374; 02-flags.tex:288–336;
04-calculus.tex:704–790. -/
private theorem exists_probeTargets_along (X : FrameDispersal E)
    (Reg : PacketRegimeWitness X.core) {R : PacketRequest m n k b} (t : Space n)
    (ht_ord : t ∈ X.core.ordinaryDomain)
    (ht_small : (fun j => (t j : ℂ)) ∈ R.ordinary.smaller) :
    ∃ T₀ : PacketTargets X.core R,
      (∀ q j, T₀.point q (Fin.castAdd k j) = t j) ∧
      (∀ q l, T₀.point q (Fin.natAdd n l) = Reg.point q (Fin.natAdd n l)) := by
  have htC : t ∈ C.ordinaryDomain :=
    E.ball_inside (Metric.ball_subset_closedBall (X.ordinaryDomain_frame ▸ ht_ord))
  let F_seq : ℕ → Space k := fun q l => Reg.point q (Fin.natAdd n l)
  have hF_X : ∀ q, F_seq q ∈ X.core.freeDomain := by
    intro q
    exact ((X.core.real_domain_product (Reg.point q)).mp (Reg.admissible q)).2
  have hF_C : ∀ q, F_seq q ∈ C.freeDomain :=
    fun q => X.freeDomain_inside (X.core_freeDomain ▸ hF_X q)
  let point₀ : ℕ → Space (n + k) := fun q => Fin.append t (F_seq q)
  have hpoint₀_ord : ∀ q, (fun j => point₀ q (Fin.castAdd k j)) = t := by
    intro q; funext j; exact Fin.append_left t (F_seq q) j
  have hpoint₀_free : ∀ q, (fun l => point₀ q (Fin.natAdd n l)) = F_seq q := by
    intro q; funext l; exact Fin.append_right t (F_seq q) l
  have hpoint₀_adm : ∀ q, point₀ q ∈ X.core.realDomain := by
    intro q
    rw [X.core.real_domain_product, hpoint₀_ord, hpoint₀_free]
    exact ⟨ht_ord, hF_X q⟩
  let A_ref : FlagSequence F := Reg.flag
  have hA_ref : Saturated A_ref := Reg.flag_saturated
  have hB_ref : ∀ q i, |A_ref.background q i| ≤ C.backgroundBound := by
    intro q i
    change |Reg.flag.background q i| ≤ C.backgroundBound
    rw [Reg.flag_background, X.background_identity (Reg.point q) (Reg.admissible q) i,
      Complex.ofReal_re]
    have hOrd : (fun j => Reg.point q (Fin.castAdd k j)) ∈ C.ordinaryDomain :=
      E.ball_inside (Metric.ball_subset_closedBall
        (X.ordinaryDomain_frame ▸ ((X.core.real_domain_product (Reg.point q)).mp (Reg.admissible q) |>.1)))
    have hnorm := C.background_bounded _ hOrd
    have hi := norm_le_pi_norm (C.background (fun j => Reg.point q (Fin.castAdd k j))) i
    rw [Real.norm_eq_abs] at hi
    exact hi.trans hnorm
  have href_decomp : ∀ q, Reg.point q =
      Fin.append (fun j => Reg.point q (Fin.castAdd k j)) (F_seq q) := by
    intro q
    funext r
    refine Fin.addCases (fun j => ?_) (fun l => ?_) r
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  obtain ⟨A', hA'_sat, hA'_sc, hA'_bg⟩ := exists_recomputedFlag_saturated A_ref hA_ref
    C.backgroundBound hB_ref (fun q => C.scale (point₀ q)) (C.background t)
    (fun q i => C.positive t htC (F_seq q) (hF_C q) i)
    (fun q l => by
      change C.scale (Fin.append t (F_seq q)) (F.freeNode l) =
        Reg.flag.scale q (F.freeNode l)
      rw [C.free_identity t htC (F_seq q) (hF_C q) l]
      have hfree : Reg.flag.scale q (F.freeNode l) = F_seq q l := by
        rw [Reg.flag_scale, X.scale_identity (Reg.point q) (Reg.admissible q)]
        rw [href_decomp q]
        have hOrd : (fun j => Reg.point q (Fin.castAdd k j)) ∈ C.ordinaryDomain :=
          E.ball_inside (Metric.ball_subset_closedBall
            (X.ordinaryDomain_frame ▸ ((X.core.real_domain_product (Reg.point q)).mp (Reg.admissible q) |>.1)))
        exact C.free_identity _ hOrd _ (hF_C q) l
      exact hfree.symm)
    (fun q i hi => C.dependency t htC (F_seq q) (hF_C q) i hi)
  refine ⟨{
    firstBand := X.core.firstBand
    firstBand_zero := X.core.firstBand_zero
    point := point₀
    point_admissible := hpoint₀_adm
    lift := fun q => X.core.realLift (point₀ q)
    lift_real := fun _ => rfl
    central := fun q => X.core.realCentral (point₀ q) (hpoint₀_adm q)
    logarithm := fun q i => X.core.realLogarithm (point₀ q) (hpoint₀_adm q) i
    background := fun q i => X.core.realBackground (point₀ q) (hpoint₀_adm q) i
    logarithm_real := fun q i => X.core.real_logarithm_values (point₀ q) (hpoint₀_adm q) i
    background_real := fun q i => X.core.real_background_values (point₀ q) (hpoint₀_adm q) i
    ordinary_range := fun q => by simp only [point₀, Fin.append_left]; exact ht_small
    flag := A'
    flag_saturated := hA'_sat
    flag_scale := fun q i => by
      rw [hA'_sc]
      exact (X.scale_identity (point₀ q) (hpoint₀_adm q) i).symm
    flag_background := fun q i => by
      rw [hA'_bg]
      change C.background t i = (X.core.realBackground (point₀ q) (hpoint₀_adm q) i).value.re
      rw [X.background_identity (point₀ q) (hpoint₀_adm q) i, Complex.ofReal_re, hpoint₀_ord] },
    ?_, ?_⟩
  · intro q j
    exact Fin.append_left t (F_seq q) j
  · intro q l
    exact Fin.append_right t (F_seq q) l

theorem suppliedFree_probeTestsAlong (X : FrameDispersal E)
    (W : PacketRegimeWitness X.core) {p : ℕ} (M : Fin p → Fin n → ℝ)
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (hKb : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    ∃ (room : Set (Space n)) (deltaBound : ℝ), IsOpen room ∧ b ∈ room ∧ 0 < deltaBound ∧
      ∀ t ∈ room, OrdinaryConstraint b M (fun j => (t j : ℂ)) → ∃ (R : PacketRequest m n k b)
        (I : ControlledPacketTests F b (X.plan R).working ℕ)
        (Ev : ∀ q, PacketEvaluation X.core (I.test q))
        (targets : PacketTargets X.core (X.plan R).working) (delta lead : ℕ → ℝ),
        SuppliedFreeFamily X I Ev ∧
        (X.plan R).working.retainedJoins = ∅ ∧ (X.plan R).working.ordinary.larger ⊆ K ∧
        (fun j => (t j : ℂ)) ∈ (X.plan R).working.ordinary.smaller ∧
        (∀ q, 0 < delta q) ∧ Tendsto delta atTop (𝓝 0) ∧ (∀ q, delta q ≤ deltaBound) ∧
        (∀ q, 0 ≤ lead q) ∧ Tendsto lead atTop atTop ∧
        Tendsto (fun q => delta q * lead q) atTop (𝓝 0) ∧
        (∀ q, (I.test q).path.anchor = (I.test q).workingAnchor) ∧
        (∀ q j, targets.point q (Fin.castAdd k j) = t j) ∧
        (∀ q, (I.test q).input (((I.test q).workingAnchor + lead q : ℝ) : ℂ) =
          fun j => (targets.point q j : ℂ)) ∧
        (∀ q, (Ev q).lift true X.core.firstBand = targets.lift q) ∧
        (∀ q z j, (I.test q).ordinary.value z j =
          (b j : ℂ) + ((t j - b j : ℝ) : ℂ) *
            Complex.exp (-(delta q : ℂ) *
              (z - (((I.test q).workingAnchor + lead q : ℝ) : ℂ)))) ∧
        (∀ q z, OrdinaryConstraint b M ((I.test q).ordinary.value z)) ∧
        ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ q,
          (fun j => targets.point q (Fin.natAdd n j)) = fun j => W.point (index q) (Fin.natAdd n j) := by
  classical
  have _ := hK
  obtain ⟨R, room, hroom_open, hb_room, hjoins, hlarger_sub_K, ht_small, ht_ord⟩ :=
    exists_probe_working_request X K hKb
  obtain ⟨hρ0, hρ1, -⟩ := probeRate_compact (X.plan R).working
  refine ⟨room, probeRate (X.plan R).working, hroom_open, hb_room, hρ0, fun t ht hM => ?_⟩
  obtain ⟨T₀, hT₀_ord, hT₀_free⟩ := exists_probeTargets_along X W t (ht_ord t ht) (ht_small t ht)
  have hB0 : 0 < seedBackstep (X.plan R).working := seedBackstep_pos (X.plan R).working
  have hB2 : seedBackstep (X.plan R).working / 2 = (X.plan R).working.backstep + 3 := by
    unfold seedBackstep; ring
  have hbs := (X.plan R).working.backstep_nonnegative
  obtain ⟨σ₀, A', hA', X₀, hσ₀, _, hX₀_glob, hX₀_dom, hX₀_hit⟩ :=
    exists_aimedPaths T₀.flag T₀.flag_saturated X.nodes_pos (seedBackstep (X.plan R).working) hB0
  obtain ⟨P, hP⟩ := exists_probeChartPaths X R T₀ σ₀ X₀
  obtain ⟨Sup, hSup⟩ := chartVariationSupply_of_probePaths X R T₀ σ₀ hA' X₀ hX₀_dom P hP
  set N := (X.plan R).working.jetOrder + (X.plan R).working.taylorOrder
  obtain ⟨J, hJ, hU⟩ := Packages.flag_path_estimates_proof hA' hB0.le X₀ N
  have hJ1 : 1 ≤ J := by omega
  obtain ⟨V, hVw, hVp, hVf, hVd⟩ := Sup.variations J
  obtain ⟨U⟩ := hU V
  obtain ⟨UC, hUC⟩ := AimedContours.exists_uniformContours_seed U hB0
    (X.plan R).working.minimumSideWeight 2 (X.plan R).working.minimumSideWeight_positive
    ⟨le_rfl, by norm_num⟩ (probeCeiling (X.plan R).working) (probeCeiling_pos (X.plan R).working)
    hA' (by omega)
  obtain ⟨qBase, TfBase, hBaseFirst, hBaseKind, hBaseForward, hBaseGeometry⟩ :=
    exists_probeControlledFamily_geometry X R T₀ σ₀ hA' X₀ hX₀_glob P hP Sup hSup
      hJ1 V hVw hVp hVf hVd U UC hUC
  have hBaseRooms : ∀ i, ChartTestRooms E (TfBase.test i) := fun i =>
    (hBaseGeometry i).1.rooms
  obtain ⟨Hc, hHc_cmp, hHc⟩ := X.family_coverage R TfBase hBaseRooms
  obtain ⟨qCore, hCore⟩ := probe_tail_ready V hA' hJ1 Hc
    (fun e he => standardKind_of_chartComparison (hHc_cmp e he))
  let shift := qCore
  set q₀ := shift + qBase with hq₀
  let Tf := TfBase.reindex (fun i : ℕ => i + shift)
  let tst := Tf.test
  set Th := Tf.threshold with hTh
  have hThk : ∀ e ∈ Th.comparisons, StandardKind e.1 := hBaseKind
  have hfirst : ∀ i, UC.first ≤ i + q₀ := fun i => by dsimp [q₀]; omega
  have hgeo : ∀ i,
      let q := i + q₀
      let tst := Tf.test i
      ProbeGeometrySpec X R T₀ σ₀ X₀ UC q tst ∧
      (∀ sign j z, z ∈ (tst.geometry.room sign j).domain → ChartLogRegion tst.path j z) ∧
      (∃ (hs' : (V.path q).start ≤ (V.path q).anchor - (X.plan R).working.backstep)
        (hsa' : (V.path q).anchor - (X.plan R).working.backstep < (V.path q).anchor),
        tst.path = FreePath.withStart (V.path q)
          ((V.path q).anchor - (X.plan R).working.backstep) hs' hsa') ∧
      ∃ Cx : ChartPathContext E tst.path tst.ordinary.value, Cx.region = Sup.region q ∧
        ∀ sign j, tst.geometry.determination sign j =
          chartDetermination E tst.path tst.ordinary.value Cx.region Cx.region_open
            Cx.analytic := by
    intro i
    simpa only [Tf, ControlledPacketTests.reindex, q₀, Nat.add_assoc]
      using hBaseGeometry (i + shift)
  have hmem : ∀ i, ∃ Ev : PacketEvaluation X.core (tst i),
      ProbeMemberSpec X R T₀ σ₀ X₀ UC (i + q₀) (tst i) Ev := by
    intro i
    obtain ⟨g, hlog, -, Cx, -, hdet⟩ := hgeo i
    have hready : ∀ sign j z, z ∈ ((tst i).geometry.room sign j).domain →
        Hc.Ready (tst i).path z.re := by
      intro sign j z hz e he
      have hre := hz.1
      rw [(tst i).geometry.common_start sign j, g.geom_commonStart] at hre
      rw [rateExpression_eval_eq_of_referenceLog g.path_referenceLog g.path_anchor]
      exact hCore (i + q₀) (by dsimp [q₀, shift]; omega) z.re (by
        change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < z.re
        linarith) e he
    obtain ⟨Ev, hEvl, hEvc⟩ := X.chart_evaluation (X.ordinary_chart R) (tst i)
      Cx.region_open Cx.analytic Cx.smallest_free hdet hlog Hc (hHc (i + shift)) hready
    exact ⟨Ev, probeMemberSpec_of_geometry X R T₀ σ₀ X₀ UC (i + q₀) (tst i) Ev g hEvl hEvc⟩
  choose Ev htst using hmem
  obtain ⟨Kb, _, hKb_room⟩ := ordinaryRoom_bounded (X.plan R).working.ordinary
  let σ : ℕ → ℕ := fun q => σ₀ (q + q₀)
  have hσ : StrictMono σ := hσ₀.comp (fun _ _ h => Nat.add_lt_add_right h q₀)
  let targets : PacketTargets X.core (X.plan R).working := probeTargets_reindex T₀ σ hσ
  let delta : ℕ → ℝ := fun q => probeMemberRate (X.plan R).working X₀ (q + q₀)
  let lead : ℕ → ℝ := fun q => ((q + q₀ : ℕ) : ℝ)
  have hlead_top : Tendsto lead atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge M
    refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
    have h1 : (N₀ : ℝ) ≤ ((q + q₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ q + q₀)
    exact hN₀.trans h1
  have hden1_top : Tendsto (fun q : ℕ => ((q + q₀ : ℕ) : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 hlead_top
  have hinv_zero : Tendsto (fun q : ℕ => probeRate (X.plan R).working / (((q + q₀ : ℕ) : ℝ) + 1))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden1_top
  have hformula : ∀ q z j, (tst q).ordinary.value z j =
      (b j : ℂ) + ((t j - b j : ℝ) : ℂ) *
        Complex.exp (-(delta q : ℂ) *
          (z - (((tst q).workingAnchor + lead q : ℝ) : ℂ))) := by
    intro q z j
    have hcenter : (tst q).workingAnchor + lead q = probeCenter X₀ (q + q₀) := by
      change (tst q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
      rw [(htst q).workingAnchor_eq, V.same_anchor]
      rfl
    change (tst q).ordinary.value z j = _
    rw [(htst q).ord_value, hcenter]
    change probeInterpolant b (fun j' => T₀.point (σ q) (Fin.castAdd k j'))
      (delta q) (probeCenter X₀ (q + q₀)) z j = _
    unfold probeInterpolant
    dsimp only
    rw [hT₀_ord (σ q) j]
  refine ⟨R, Tf, Ev, targets, delta, lead, ?_, hjoins, hlarger_sub_K, ht_small t ht,
    fun q => probeMemberRate_pos (X.plan R).working X₀ (q + q₀), ?_,
    fun q => probeMemberRate_le (X.plan R).working X₀ (q + q₀),
    fun q => Nat.cast_nonneg (q + q₀), hlead_top, ?_,
    fun q => ((htst q).path_anchor).trans ((htst q).workingAnchor_eq).symm,
    fun q j => hT₀_ord (σ q) j, ?_, ?_, hformula, ?_, ?_⟩
  · -- SuppliedFreeFamily X Tf Ev
    refine ⟨fun q => (htst q).chart_bg_eval, fun q => (htst q).supplied_test,
      fun q => (htst q).follows_free, ?_, ?_, ⟨?_⟩, ?_, ?_, fun q => (htst q).rooms⟩
    · refine ControlledPacketTests.UniformForwardThresholds.clockFree fun H hH bk hbk => ?_
      have hHk : ∀ e ∈ H.comparisons, StandardKind e.1 := by
        intro e he
        obtain ⟨t', ht', heq⟩ := hH e he
        rw [heq]
        exact hThk t' ht'
      obtain ⟨q₃, hq₃⟩ := probe_tail_ready V hA' hJ1 H hHk
      refine ⟨q₃, fun i hi u hu e he => ?_⟩
      change (tst i).workingAnchor - bk ≤ u at hu
      change e.2 ≤ e.1.eval (tst i).path u
      rw [rateExpression_eval_eq_of_referenceLog (htst i).path_referenceLog (htst i).path_anchor]
      rw [(htst i).workingAnchor_eq] at hu
      exact hq₃ (i + q₀) (by omega) u (by
        change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < u
        linarith) e he
    · exact fun e he => Or.inl (standardKind_clockFree (hThk e he))
    · exact
        { start := 0
          start_bound := fun i => by
            have hstrong : (tst i).geometry.commonStart ≤ max (tst i).path.start 0 := by
              rw [(htst i).geom_commonStart, (htst i).path_start]
              exact le_max_left _ _
            exact le_trans hstrong (max_le_max (le_max_left _ _) le_rfl)
          path_bound := fun i => by
            change (tst i).path.start ≤ max ((tst i).workingAnchor - (X.plan R).working.backstep) 0
            rw [(htst i).path_start, (htst i).workingAnchor_eq]
            exact le_trans (by linarith) (le_max_left _ _)
          polylogPower := UC.polylogPower
          polylog_bound := fun i => (htst i).geom_polylog
          bufferPower := max UC.bufferPower 6
          buffer_bound := fun i => (htst i).geom_buffer
          sideWeight := max (X.plan R).working.minimumSideWeight (AimedContours.dominanceWeight F)
          side_weight_bound := fun i => le_of_eq (htst i).geom_sideWeight
          epsilon := probeCeiling (X.plan R).working
          epsilon_positive := probeCeiling_pos (X.plan R).working
          epsilon_fixed := fun i j => (htst i).geom_epsilon j }
    · refine tendsto_atTop.2 fun M => ?_
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (X₀.anchors_diverge.eventually_ge_atTop M)
      refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
      change M ≤ (tst q).workingAnchor
      rw [(htst q).workingAnchor_eq, V.same_anchor]
      exact hN₀ (q + q₀) (by omega)
    · intro i j u hu
      change (tst i).geometry.commonStart < u at hu
      rw [(htst i).geom_commonStart] at hu
      have H := U.estimate (i + q₀) (UC.first_after.trans (hfirst i))
      have h1 := (H.first_bounds j u (by linarith)).1
      change (tst i).path.referenceLog j u ≤ 2 * deriv ((tst i).path.referenceLog j) u
      rw [(htst i).path_referenceLog]
      unfold FreePath.rate at h1
      linarith
  · -- Tendsto delta atTop (𝓝 0)
    refine squeeze_zero (fun q => (probeMemberRate_pos (X.plan R).working X₀ (q + q₀)).le)
      (fun q => ?_) hinv_zero
    set x : ℝ := ((q + q₀ : ℕ) : ℝ) + 1
    have hx1 : 1 ≤ x := by dsimp [x]; have := Nat.cast_nonneg (α := ℝ) (q + q₀); linarith
    have hx_le_sq : x ≤ x ^ 2 := by nlinarith
    exact (probeMemberRate_le_sq (X.plan R).working X₀ (q + q₀)).trans
      (div_le_div_of_nonneg_left hρ0.le (by positivity) hx_le_sq)
  · -- Tendsto (fun q => delta q * lead q) atTop (𝓝 0)
    refine squeeze_zero
      (fun q => mul_nonneg (probeMemberRate_pos (X.plan R).working X₀ (q + q₀)).le
        (Nat.cast_nonneg (q + q₀)))
      (fun q => ?_) hinv_zero
    set x : ℝ := ((q + q₀ : ℕ) : ℝ) + 1
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hlead_le : lead q ≤ x := by dsimp [lead, x]; linarith
    calc delta q * lead q
        ≤ (probeRate (X.plan R).working / x ^ 2) * x :=
          mul_le_mul (probeMemberRate_le_sq (X.plan R).working X₀ (q + q₀)) hlead_le
            (Nat.cast_nonneg _) (by positivity)
      _ = probeRate (X.plan R).working / x := by
          rw [sq]
          field_simp [hx_pos.ne']
  · -- Target hit at workingAnchor + lead q
    intro q
    have hcenter : (tst q).workingAnchor + lead q = probeCenter X₀ (q + q₀) := by
      change (tst q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
      rw [(htst q).workingAnchor_eq, V.same_anchor]
      rfl
    funext j
    change (tst q).input (((tst q).workingAnchor + lead q : ℝ) : ℂ) j = (T₀.point (σ q) j : ℂ)
    unfold PacketTest.input
    rw [hcenter, (htst q).ord_value, (htst q).path_freeLog, V.same_free]
    refine Fin.addCases ?_ ?_ j
    · intro j₀
      rw [Fin.append_left]
      unfold probeOrdinary
      rw [probeInterpolant_anchor]
    · intro l
      rw [Fin.append_right]
      let Q := σ₀ (q + q₀)
      have hhit : (X₀.path (q + q₀)).freeLog ((probeCenter X₀ (q + q₀) : ℝ) : ℂ) l =
          ((Real.log (T₀.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) :=
        hX₀_hit (q + q₀) l
      have hlog_eq : ((Real.log (T₀.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) =
          (T₀.logarithm Q (F.freeNode l)).value := by
        apply Complex.ext
        · rw [Complex.ofReal_re, T₀.flag_scale Q (F.freeNode l), Real.log_exp]
        · rw [Complex.ofReal_im, T₀.logarithm_real Q (F.freeNode l)]
      have hflag := (X.core.flag_identity true T₀.firstBand (T₀.lift Q)
        (fun i => (T₀.point Q i : ℂ)) (T₀.logarithm Q) (T₀.background Q)).1 l
      rw [hhit, hlog_eq]
      exact hflag
  · -- Lift identity
    intro q
    rw [(htst q).ev_lift]
    show flagBandLift (tst q).path X.core.firstBand = T₀.lift (σ q)
    rw [T₀.lift_real]
    unfold flagBandLift
    rw [if_pos X.core.firstBand_zero, X.realLift_frame]
  · -- OrdinaryConstraint is preserved by the scalar exponential return.
    intro q z e
    have hMt := hM e
    change ∑ i, (M e i : ℂ) * ((t i : ℂ) - (b i : ℂ)) = 0 at hMt
    change ∑ i, (M e i : ℂ) * ((tst q).ordinary.value z i - (b i : ℂ)) = 0
    calc
      ∑ i, (M e i : ℂ) * ((tst q).ordinary.value z i - (b i : ℂ)) =
          Complex.exp (-(delta q : ℂ) *
            (z - (((tst q).workingAnchor + lead q : ℝ) : ℂ))) *
            ∑ i, (M e i : ℂ) * ((t i : ℂ) - (b i : ℂ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hformula q z i, Complex.ofReal_sub]
        ring
      _ = 0 := by rw [hMt]; simp
  · refine ⟨σ, hσ, ?_⟩
    intro q
    funext j
    change T₀.point (σ q) (Fin.natAdd n j) = W.point (σ q) (Fin.natAdd n j)
    exact hT₀_free (σ q) j


/-- The window of a probe is a neighbourhood of its own germ: a request that extends a prescribed
request without retained joins, with an open neighbourhood of `b` inside the prescribed smaller
ordinary room and inside `K`. -/
private theorem exists_probe_working_request_at (X : FrameDispersal E)
    (R₀ : PacketRequest m n k b) (hR₀ : R₀.retainedJoins = ∅)
    (K : Set (ComplexSpace n)) (hKb : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    ∃ (R : PacketRequest m n k b) (room : Set (Space n)),
      R₀.GrowthExtension R ∧ IsOpen room ∧ b ∈ room ∧
      (X.plan R).working.retainedJoins = ∅ ∧
      (X.plan R).working.ordinary.larger ⊆ K ∧
      (∀ t ∈ room, (fun j => (t j : ℂ)) ∈ (X.plan R).working.ordinary.smaller) ∧
      ∀ t ∈ room, t ∈ X.core.ordinaryDomain := by
  have hnhds : K ∩ R₀.ordinary.smaller ∈ 𝓝 (fun j => (b j : ℂ)) :=
    Filter.inter_mem hKb (R₀.ordinary.smaller_open.mem_nhds R₀.ordinary.contains_germ)
  obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhds_iff.mp hnhds
  have hr : 0 < ε / 4 := by positivity
  let R : PacketRequest m n k b := { R₀ with ordinary := probeBallOrdinaryRoom hr }
  let room : Set (Space n) :=
    {t | (fun j => (t j : ℂ)) ∈ (X.plan R).working.ordinary.smaller}
  have hcont : Continuous (fun (t : Space n) (j : Fin n) => (t j : ℂ)) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  have hroom_open : IsOpen room :=
    (X.plan R).working.ordinary.smaller_open.preimage hcont
  have hb_room : b ∈ room := (X.plan R).working.ordinary.contains_germ
  have hjoins : (X.plan R).working.retainedJoins = ∅ := by
    rw [X.plan_joins]
    exact hR₀
  have hsm : R.ordinary.smaller ⊆ R₀.ordinary.smaller := fun z hz => by
    change z ∈ Metric.ball (fun j => (b j : ℂ)) (ε / 4) at hz
    have hz' : z ∈ Metric.ball (fun j => (b j : ℂ)) ε :=
      Metric.ball_subset_ball (by linarith) hz
    exact (hεK hz').2
  have hlg : R.ordinary.larger ⊆ R₀.ordinary.larger := fun z hz => by
    change z ∈ Metric.ball (fun j => (b j : ℂ)) (2 * (ε / 4)) at hz
    have hz' : z ∈ Metric.ball (fun j => (b j : ℂ)) ε :=
      Metric.ball_subset_ball (by linarith) hz
    exact R₀.ordinary.closure_inside (subset_closure (hεK hz').2)
  have hR_sub_K : R.ordinary.larger ⊆ K := fun z hz => by
    change z ∈ Metric.ball (fun j => (b j : ℂ)) (2 * (ε / 4)) at hz
    have hz' : z ∈ Metric.ball (fun j => (b j : ℂ)) ε :=
      Metric.ball_subset_ball (by linarith) hz
    exact (hεK hz').1
  have hgrow : R₀.GrowthExtension R := by
    refine ⟨?_, rfl, subset_rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold PacketRequest.Refines
    exact ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
      fun _ h => h, subset_rfl, le_rfl, le_rfl, le_rfl, hsm, hlg, fun _ h => h⟩
  have hlarger_sub_K : (X.plan R).working.ordinary.larger ⊆ K :=
    (X.plan R).refines.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hR_sub_K
  refine ⟨R, room, hgrow, hroom_open, hb_room, hjoins, hlarger_sub_K, fun _ ht => ht,
    fun t ht => ?_⟩
  exact X.ordinary_room R t ((X.plan R).working.ordinary.closure_inside (subset_closure ht))

/-- `suppliedFree_probeTestsAlong` at a prescribed request: the probe families are selected for a
request `R` that keeps the controls of a prescribed request `R₀` without retained joins, with its
ordinary room shrunk into `K`.
Source: 03-separation.tex:91–98,1146–1166,1288–1299,1335–1374; 02-flags.tex:288–291,305–320. -/
theorem suppliedFree_probeTestsAt (X : FrameDispersal E)
    (W : PacketRegimeWitness X.core) {p : ℕ} (M : Fin p → Fin n → ℝ)
    (R₀ : PacketRequest m n k b) (hR₀ : R₀.retainedJoins = ∅)
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (hKb : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    ∃ (room : Set (Space n)) (deltaBound : ℝ), IsOpen room ∧ b ∈ room ∧ 0 < deltaBound ∧
      ∀ t ∈ room, OrdinaryConstraint b M (fun j => (t j : ℂ)) → ∃ (R : PacketRequest m n k b)
        (I : ControlledPacketTests F b (X.plan R).working ℕ)
        (Ev : ∀ q, PacketEvaluation X.core (I.test q))
        (targets : PacketTargets X.core (X.plan R).working) (delta lead : ℕ → ℝ),
        R₀.GrowthExtension R ∧
        SuppliedFreeFamily X I Ev ∧
        (X.plan R).working.retainedJoins = ∅ ∧ (X.plan R).working.ordinary.larger ⊆ K ∧
        (fun j => (t j : ℂ)) ∈ (X.plan R).working.ordinary.smaller ∧
        (∀ q, 0 < delta q) ∧ Tendsto delta atTop (𝓝 0) ∧ (∀ q, delta q ≤ deltaBound) ∧
        (∀ q, 0 ≤ lead q) ∧ Tendsto lead atTop atTop ∧
        Tendsto (fun q => delta q * lead q) atTop (𝓝 0) ∧
        (∀ q, (I.test q).path.anchor = (I.test q).workingAnchor) ∧
        (∀ q j, targets.point q (Fin.castAdd k j) = t j) ∧
        (∀ q, (I.test q).input (((I.test q).workingAnchor + lead q : ℝ) : ℂ) =
          fun j => (targets.point q j : ℂ)) ∧
        (∀ q, (Ev q).lift true X.core.firstBand = targets.lift q) ∧
        (∀ q z j, (I.test q).ordinary.value z j =
          (b j : ℂ) + ((t j - b j : ℝ) : ℂ) *
            Complex.exp (-(delta q : ℂ) *
              (z - (((I.test q).workingAnchor + lead q : ℝ) : ℂ)))) ∧
        (∀ q z, OrdinaryConstraint b M ((I.test q).ordinary.value z)) ∧
        Hilbert16.PacketCalculus.TestsValueOffsetProfile I (fun _ => t)
          (fun q => (I.test q).workingAnchor + lead q) ∧
        ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ q,
          (fun j => targets.point q (Fin.natAdd n j)) = fun j => W.point (index q) (Fin.natAdd n j) := by
  classical
  have _ := hK
  obtain ⟨R, room, hgrowth, hroom_open, hb_room, hjoins, hlarger_sub_K, ht_small, ht_ord⟩ :=
    exists_probe_working_request_at X R₀ hR₀ K hKb
  obtain ⟨hρ0, hρ1, -⟩ := probeRate_compact (X.plan R).working
  refine ⟨room, probeRate (X.plan R).working, hroom_open, hb_room, hρ0, fun t ht hM => ?_⟩
  obtain ⟨T₀, hT₀_ord, hT₀_free⟩ := exists_probeTargets_along X W t (ht_ord t ht) (ht_small t ht)
  have hB0 : 0 < seedBackstep (X.plan R).working := seedBackstep_pos (X.plan R).working
  have hB2 : seedBackstep (X.plan R).working / 2 = (X.plan R).working.backstep + 3 := by
    unfold seedBackstep; ring
  have hbs := (X.plan R).working.backstep_nonnegative
  obtain ⟨σ₀, A', hA', X₀, hσ₀, _, hX₀_glob, hX₀_dom, hX₀_hit⟩ :=
    exists_aimedPaths T₀.flag T₀.flag_saturated X.nodes_pos (seedBackstep (X.plan R).working) hB0
  obtain ⟨P, hP⟩ := exists_probeChartPaths X R T₀ σ₀ X₀
  obtain ⟨Sup, hSup⟩ := chartVariationSupply_of_probePaths X R T₀ σ₀ hA' X₀ hX₀_dom P hP
  set N := (X.plan R).working.jetOrder + (X.plan R).working.taylorOrder
  obtain ⟨J, hJ, hU⟩ := Packages.flag_path_estimates_proof hA' hB0.le X₀ N
  have hJ1 : 1 ≤ J := by omega
  obtain ⟨V, hVw, hVp, hVf, hVd⟩ := Sup.variations J
  obtain ⟨U⟩ := hU V
  obtain ⟨UC, hUC⟩ := AimedContours.exists_uniformContours_seed U hB0
    (X.plan R).working.minimumSideWeight 2 (X.plan R).working.minimumSideWeight_positive
    ⟨le_rfl, by norm_num⟩ (probeCeiling (X.plan R).working) (probeCeiling_pos (X.plan R).working)
    hA' (by omega)
  obtain ⟨qBase, TfBase, hBaseFirst, hBaseKind, hBaseForward, hBaseGeometry⟩ :=
    exists_probeControlledFamily_geometry X R T₀ σ₀ hA' X₀ hX₀_glob P hP Sup hSup
      hJ1 V hVw hVp hVf hVd U UC hUC
  have hBaseRooms : ∀ i, ChartTestRooms E (TfBase.test i) := fun i =>
    (hBaseGeometry i).1.rooms
  obtain ⟨Hc, hHc_cmp, hHc⟩ := X.family_coverage R TfBase hBaseRooms
  obtain ⟨qCore, hCore⟩ := probe_tail_ready V hA' hJ1 Hc
    (fun e he => standardKind_of_chartComparison (hHc_cmp e he))
  let shift := qCore
  set q₀ := shift + qBase with hq₀
  let Tf : ControlledPacketTests F b (X.plan R).working ℕ :=
    { TfBase.reindex (fun i : ℕ => i + shift) with
      startFloor := seedBackstep (X.plan R).working / 2
      start_floor := by
        intro i sign j hj
        change (TfBase.test (i + shift)).path.anchor - seedBackstep (X.plan R).working / 2 ≤
          ((TfBase.test (i + shift)).geometry.room sign j).start
        have hg := (hBaseGeometry (i + shift)).1
        rw [(TfBase.test (i + shift)).geometry.common_start sign j,
          hg.geom_commonStart, hg.path_anchor]
        unfold seedBackstep; linarith [(X.plan R).working.backstep_positive] }
  let tst := Tf.test
  set Th := Tf.threshold with hTh
  have hThk : ∀ e ∈ Th.comparisons, StandardKind e.1 := hBaseKind
  have hfirst : ∀ i, UC.first ≤ i + q₀ := fun i => by dsimp [q₀]; omega
  have hgeo : ∀ i,
      let q := i + q₀
      let tst := Tf.test i
      ProbeGeometrySpec X R T₀ σ₀ X₀ UC q tst ∧
      (∀ sign j z, z ∈ (tst.geometry.room sign j).domain → ChartLogRegion tst.path j z) ∧
      (∃ (hs' : (V.path q).start ≤ (V.path q).anchor - (X.plan R).working.backstep)
        (hsa' : (V.path q).anchor - (X.plan R).working.backstep < (V.path q).anchor),
        tst.path = FreePath.withStart (V.path q)
          ((V.path q).anchor - (X.plan R).working.backstep) hs' hsa') ∧
      ∃ Cx : ChartPathContext E tst.path tst.ordinary.value, Cx.region = Sup.region q ∧
        ∀ sign j, tst.geometry.determination sign j =
          chartDetermination E tst.path tst.ordinary.value Cx.region Cx.region_open
            Cx.analytic := by
    intro i
    simpa only [Tf, ControlledPacketTests.reindex, q₀, Nat.add_assoc]
      using hBaseGeometry (i + shift)
  have hmem : ∀ i, ∃ Ev : PacketEvaluation X.core (tst i),
      ProbeMemberSpec X R T₀ σ₀ X₀ UC (i + q₀) (tst i) Ev := by
    intro i
    obtain ⟨g, hlog, -, Cx, -, hdet⟩ := hgeo i
    have hready : ∀ sign j z, z ∈ ((tst i).geometry.room sign j).domain →
        Hc.Ready (tst i).path z.re := by
      intro sign j z hz e he
      have hre := hz.1
      rw [(tst i).geometry.common_start sign j, g.geom_commonStart] at hre
      rw [rateExpression_eval_eq_of_referenceLog g.path_referenceLog g.path_anchor]
      exact hCore (i + q₀) (by dsimp [q₀, shift]; omega) z.re (by
        change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < z.re
        linarith) e he
    obtain ⟨Ev, hEvl, hEvc⟩ := X.chart_evaluation (X.ordinary_chart R) (tst i)
      Cx.region_open Cx.analytic Cx.smallest_free hdet hlog Hc (hHc (i + shift)) hready
    exact ⟨Ev, probeMemberSpec_of_geometry X R T₀ σ₀ X₀ UC (i + q₀) (tst i) Ev g hEvl hEvc⟩
  choose Ev htst using hmem
  obtain ⟨Kb, _, hKb_room⟩ := ordinaryRoom_bounded (X.plan R).working.ordinary
  let σ : ℕ → ℕ := fun q => σ₀ (q + q₀)
  have hσ : StrictMono σ := hσ₀.comp (fun _ _ h => Nat.add_lt_add_right h q₀)
  let targets : PacketTargets X.core (X.plan R).working := probeTargets_reindex T₀ σ hσ
  let delta : ℕ → ℝ := fun q => probeMemberRate (X.plan R).working X₀ (q + q₀)
  let lead : ℕ → ℝ := fun q => ((q + q₀ : ℕ) : ℝ)
  have hlead_top : Tendsto lead atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge M
    refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
    have h1 : (N₀ : ℝ) ≤ ((q + q₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ q + q₀)
    exact hN₀.trans h1
  have hden1_top : Tendsto (fun q : ℕ => ((q + q₀ : ℕ) : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 hlead_top
  have hinv_zero : Tendsto (fun q : ℕ => probeRate (X.plan R).working / (((q + q₀ : ℕ) : ℝ) + 1))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden1_top
  have hformula : ∀ q z j, (tst q).ordinary.value z j =
      (b j : ℂ) + ((t j - b j : ℝ) : ℂ) *
        Complex.exp (-(delta q : ℂ) *
          (z - (((tst q).workingAnchor + lead q : ℝ) : ℂ))) := by
    intro q z j
    have hcenter : (tst q).workingAnchor + lead q = probeCenter X₀ (q + q₀) := by
      change (tst q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
      rw [(htst q).workingAnchor_eq, V.same_anchor]
      rfl
    change (tst q).ordinary.value z j = _
    rw [(htst q).ord_value, hcenter]
    change probeInterpolant b (fun j' => T₀.point (σ q) (Fin.castAdd k j'))
      (delta q) (probeCenter X₀ (q + q₀)) z j = _
    unfold probeInterpolant
    dsimp only
    rw [hT₀_ord (σ q) j]
  have hcen : ∀ q, (tst q).workingAnchor + lead q = probeCenter X₀ (q + q₀) := by
    intro q
    change (tst q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
    rw [(htst q).workingAnchor_eq, V.same_anchor]
    rfl
  have hδτ : ∀ q, delta q ≤ probeRate (X.plan R).working /
      (1 + |(tst q).workingAnchor + lead q|) := by
    intro q
    rw [hcen q]
    exact probeMemberRate_le_tau (X.plan R).working X₀ (q + q₀)
  have hδS : ∀ q, delta q * (lead q + seedBackstep (X.plan R).working / 2 + 1) ≤ 1 / 2 :=
    fun q => probeMemberRate_half_bound (X.plan R).working X₀ (q + q₀)
  have hS : (X.plan R).working.backstep ≤ seedBackstep (X.plan R).working / 2 + 1 := by
    linarith [hB2]
  have hanc : ∀ q, (tst q).path.anchor = (tst q).workingAnchor := fun q =>
    ((htst q).path_anchor).trans ((htst q).workingAnchor_eq).symm
  have hhw : ∀ q, (tst q).ordinary.halfWidth = 1 := fun q => (htst q).ord_halfWidth
  have hre : ∀ q sign j (z : ℂ), z ∈ ((tst q).geometry.room sign j).domain →
      (tst q).path.anchor - seedBackstep (X.plan R).working / 2 < z.re := by
    intro q sign j z hz
    have h1 : ((tst q).geometry.room sign j).start < z.re := hz.1
    rw [(tst q).geometry.common_start sign j, (htst q).geom_commonStart] at h1
    rw [(htst q).path_anchor]
    linarith
  have hVO := tests_valueOffsetProfile_of_probe Tf t delta lead (probeRate (X.plan R).working)
    (probeRate_compact (X.plan R).working).1 (probeRate_compact (X.plan R).working).2.1
    (fun q => probeMemberRate_pos (X.plan R).working X₀ (q + q₀)) hδτ hδS hS hanc hhw hre
    hformula
  refine ⟨R, Tf, Ev, targets, delta, lead, hgrowth, ?_, hjoins, hlarger_sub_K, ht_small t ht,
    fun q => probeMemberRate_pos (X.plan R).working X₀ (q + q₀), ?_,
    fun q => probeMemberRate_le (X.plan R).working X₀ (q + q₀),
    fun q => Nat.cast_nonneg (q + q₀), hlead_top, ?_,
    fun q => ((htst q).path_anchor).trans ((htst q).workingAnchor_eq).symm,
    fun q j => hT₀_ord (σ q) j, ?_, ?_, hformula, ?_, hVO, ?_⟩
  · -- SuppliedFreeFamily X Tf Ev
    refine ⟨fun q => (htst q).chart_bg_eval, fun q => (htst q).supplied_test,
      fun q => (htst q).follows_free, ?_, ?_, ⟨?_⟩, ?_, ?_, fun q => (htst q).rooms⟩
    · refine ControlledPacketTests.UniformForwardThresholds.clockFree fun H hH bk hbk => ?_
      have hHk : ∀ e ∈ H.comparisons, StandardKind e.1 := by
        intro e he
        obtain ⟨t', ht', heq⟩ := hH e he
        rw [heq]
        exact hThk t' ht'
      obtain ⟨q₃, hq₃⟩ := probe_tail_ready V hA' hJ1 H hHk
      refine ⟨q₃, fun i hi u hu e he => ?_⟩
      change (tst i).workingAnchor - bk ≤ u at hu
      change e.2 ≤ e.1.eval (tst i).path u
      rw [rateExpression_eval_eq_of_referenceLog (htst i).path_referenceLog (htst i).path_anchor]
      rw [(htst i).workingAnchor_eq] at hu
      exact hq₃ (i + q₀) (by omega) u (by
        change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < u
        linarith) e he
    · exact fun e he => Or.inl (standardKind_clockFree (hThk e he))
    · exact
        { start := 0
          start_bound := fun i => by
            have hstrong : (tst i).geometry.commonStart ≤ max (tst i).path.start 0 := by
              rw [(htst i).geom_commonStart, (htst i).path_start]
              exact le_max_left _ _
            exact le_trans hstrong (max_le_max (le_max_left _ _) le_rfl)
          path_bound := fun i => by
            change (tst i).path.start ≤ max ((tst i).workingAnchor - (X.plan R).working.backstep) 0
            rw [(htst i).path_start, (htst i).workingAnchor_eq]
            exact le_trans (by linarith) (le_max_left _ _)
          polylogPower := UC.polylogPower
          polylog_bound := fun i => (htst i).geom_polylog
          bufferPower := max UC.bufferPower 6
          buffer_bound := fun i => (htst i).geom_buffer
          sideWeight := max (X.plan R).working.minimumSideWeight (AimedContours.dominanceWeight F)
          side_weight_bound := fun i => le_of_eq (htst i).geom_sideWeight
          epsilon := probeCeiling (X.plan R).working
          epsilon_positive := probeCeiling_pos (X.plan R).working
          epsilon_fixed := fun i j => (htst i).geom_epsilon j }
    · refine tendsto_atTop.2 fun M => ?_
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (X₀.anchors_diverge.eventually_ge_atTop M)
      refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
      change M ≤ (tst q).workingAnchor
      rw [(htst q).workingAnchor_eq, V.same_anchor]
      exact hN₀ (q + q₀) (by omega)
    · intro i j u hu
      change (tst i).geometry.commonStart < u at hu
      rw [(htst i).geom_commonStart] at hu
      have H := U.estimate (i + q₀) (UC.first_after.trans (hfirst i))
      have h1 := (H.first_bounds j u (by linarith)).1
      change (tst i).path.referenceLog j u ≤ 2 * deriv ((tst i).path.referenceLog j) u
      rw [(htst i).path_referenceLog]
      unfold FreePath.rate at h1
      linarith
  · -- Tendsto delta atTop (𝓝 0)
    refine squeeze_zero (fun q => (probeMemberRate_pos (X.plan R).working X₀ (q + q₀)).le)
      (fun q => ?_) hinv_zero
    set x : ℝ := ((q + q₀ : ℕ) : ℝ) + 1
    have hx1 : 1 ≤ x := by dsimp [x]; have := Nat.cast_nonneg (α := ℝ) (q + q₀); linarith
    have hx_le_sq : x ≤ x ^ 2 := by nlinarith
    exact (probeMemberRate_le_sq (X.plan R).working X₀ (q + q₀)).trans
      (div_le_div_of_nonneg_left hρ0.le (by positivity) hx_le_sq)
  · -- Tendsto (fun q => delta q * lead q) atTop (𝓝 0)
    refine squeeze_zero
      (fun q => mul_nonneg (probeMemberRate_pos (X.plan R).working X₀ (q + q₀)).le
        (Nat.cast_nonneg (q + q₀)))
      (fun q => ?_) hinv_zero
    set x : ℝ := ((q + q₀ : ℕ) : ℝ) + 1
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hlead_le : lead q ≤ x := by dsimp [lead, x]; linarith
    calc delta q * lead q
        ≤ (probeRate (X.plan R).working / x ^ 2) * x :=
          mul_le_mul (probeMemberRate_le_sq (X.plan R).working X₀ (q + q₀)) hlead_le
            (Nat.cast_nonneg _) (by positivity)
      _ = probeRate (X.plan R).working / x := by
          rw [sq]
          field_simp [hx_pos.ne']
  · -- Target hit at workingAnchor + lead q
    intro q
    have hcenter : (tst q).workingAnchor + lead q = probeCenter X₀ (q + q₀) := by
      change (tst q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
      rw [(htst q).workingAnchor_eq, V.same_anchor]
      rfl
    funext j
    change (tst q).input (((tst q).workingAnchor + lead q : ℝ) : ℂ) j = (T₀.point (σ q) j : ℂ)
    unfold PacketTest.input
    rw [hcenter, (htst q).ord_value, (htst q).path_freeLog, V.same_free]
    refine Fin.addCases ?_ ?_ j
    · intro j₀
      rw [Fin.append_left]
      unfold probeOrdinary
      rw [probeInterpolant_anchor]
    · intro l
      rw [Fin.append_right]
      let Q := σ₀ (q + q₀)
      have hhit : (X₀.path (q + q₀)).freeLog ((probeCenter X₀ (q + q₀) : ℝ) : ℂ) l =
          ((Real.log (T₀.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) :=
        hX₀_hit (q + q₀) l
      have hlog_eq : ((Real.log (T₀.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) =
          (T₀.logarithm Q (F.freeNode l)).value := by
        apply Complex.ext
        · rw [Complex.ofReal_re, T₀.flag_scale Q (F.freeNode l), Real.log_exp]
        · rw [Complex.ofReal_im, T₀.logarithm_real Q (F.freeNode l)]
      have hflag := (X.core.flag_identity true T₀.firstBand (T₀.lift Q)
        (fun i => (T₀.point Q i : ℂ)) (T₀.logarithm Q) (T₀.background Q)).1 l
      rw [hhit, hlog_eq]
      exact hflag
  · -- Lift identity
    intro q
    rw [(htst q).ev_lift]
    show flagBandLift (tst q).path X.core.firstBand = T₀.lift (σ q)
    rw [T₀.lift_real]
    unfold flagBandLift
    rw [if_pos X.core.firstBand_zero, X.realLift_frame]
  · -- OrdinaryConstraint is preserved by the scalar exponential return.
    intro q z e
    have hMt := hM e
    change ∑ i, (M e i : ℂ) * ((t i : ℂ) - (b i : ℂ)) = 0 at hMt
    change ∑ i, (M e i : ℂ) * ((tst q).ordinary.value z i - (b i : ℂ)) = 0
    calc
      ∑ i, (M e i : ℂ) * ((tst q).ordinary.value z i - (b i : ℂ)) =
          Complex.exp (-(delta q : ℂ) *
            (z - (((tst q).workingAnchor + lead q : ℝ) : ℂ))) *
            ∑ i, (M e i : ℂ) * ((t i : ℂ) - (b i : ℂ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hformula q z i, Complex.ofReal_sub]
        ring
      _ = 0 := by rw [hMt]; simp
  · refine ⟨σ, hσ, ?_⟩
    intro q
    funext j
    change T₀.point (σ q) (Fin.natAdd n j) = W.point (σ q) (Fin.natAdd n j)
    exact hT₀_free (σ q) j



private theorem exists_probeMember_path (X : FrameDispersal E)
    (R : PacketRequest m n k b) (T : PacketTargets X.core (X.plan R).working) (σ₀ : ℕ → ℕ)
    {A' : FlagSequence F} (hA' : Saturated A')
    (X₀ : ExplicitFlagPaths A' (seedBackstep (X.plan R).working))
    (hX₀_glob : X₀.GlobalRules)
    (P : ℕ → FreePath F) (hP : ProbeChartPaths X R T σ₀ X₀ P)
    (Sup : ChartVariationSupply E X₀ (probeOrdinary T σ₀ X₀)) (hSup : Sup.path = P)
    {J : ℕ} (V : ControlledPathVariations X₀ J) (_hVw : V.width = Sup.width)
    (hVp : V.path = Sup.path) (hVf : V.first = Sup.first)
    (hVd : ∀ q sign j, V.determination q sign j =
      chartDetermination E (V.path q) (probeOrdinary T σ₀ X₀ q) (Sup.region q)
        (Sup.region_open q) (Sup.analytic q))
    (U : UniformPathEstimates V ((X.plan R).working.jetOrder + (X.plan R).working.taylorOrder))
    (UC : UniformContourConstruction U (X.plan R).working.minimumSideWeight 2
      (probeCeiling (X.plan R).working))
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
      ProbeMemberSpec X R T σ₀ X₀ UC q t Ev ∧
      (∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z) ∧
      (∃ (hs' : (V.path q).start ≤ (V.path q).anchor - (X.plan R).working.backstep)
        (hsa' : (V.path q).anchor - (X.plan R).working.backstep < (V.path q).anchor),
        t.path = FreePath.withStart (V.path q)
          ((V.path q).anchor - (X.plan R).working.backstep) hs' hsa') ∧
      ∃ Cx : ChartPathContext E t.path t.ordinary.value, Cx.region = Sup.region q ∧
        ∀ sign j, t.geometry.determination sign j =
          chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open
            Cx.analytic := by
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
      (probeOrdinary T σ₀ X₀ q) (Sup.region q) (Sup.region_open q) (Sup.analytic q) := by
    intro sign j
    rw [hG₁d]
    exact (CC.determination sign j).trans (hVd q sign j)
  have hGdet : ∀ sign j, G.determination sign j = chartDetermination E P'
      (probeOrdinary T σ₀ X₀ q) (Sup.region q) (Sup.region_open q) (Sup.analytic q) := by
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
  set δ := probeMemberRate (X.plan R).working X₀ q
  obtain ⟨_, _, K_c, -, hKL, hKv⟩ := probeRate_compact (X.plan R).working
  have hBeff0 : 0 ≤ seedBackstep (X.plan R).working + 2 + (q : ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) q; linarith
  have hδpos : 0 < δ := probeMemberRate_pos (X.plan R).working X₀ q
  have hδle : δ ≤ probeRate (X.plan R).working := probeMemberRate_le (X.plan R).working X₀ q
  have hδB : δ * (seedBackstep (X.plan R).working + 2 + (q : ℝ)) ≤ probeRate (X.plan R).working :=
    probeMemberRate_mul_backstep_le (X.plan R).working X₀ q
  have hxs : (fun j => (x j : ℂ)) ∈ (X.plan R).working.ordinary.smaller := T.ordinary_range _
  obtain ⟨O, hOv, hOs, hOw, hOd, hOr⟩ := exists_probeInterpolant_test_at b x hδpos
    (probeCenter X₀ q) (X.plan R).working.jetOrder (s - 1)
  have hOf : O.value = probeOrdinary T σ₀ X₀ q := hOv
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
        have hre := hroom_re sign j z hz
        have him := hthinz sign j z hz
        refine ⟨by rw [hOd]; exact ⟨by linarith, him⟩, ?_⟩
        rw [hOv]
        refine hKL (hKv x hxs δ (probeCenter X₀ q)
          (seedBackstep (X.plan R).working + 2 + (q : ℝ))
          hδpos hδle hBeff0 hδB z ?_ him.le)
        have hanch : (V.path q).anchor = (X₀.path q).anchor := V.same_anchor q
        dsimp [probeCenter, s] at hre ⊢
        rw [hanch] at hre
        linarith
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
  have hctx : ∃ Cx : ChartPathContext E (V.path q) (probeOrdinary T σ₀ X₀ q),
      Cx.region = Sup.region q := by
    have h1 := exists_probeContext hA' Sup q
      (hVf ▸ (U.first_after.trans (UC.first_after.trans h))) (by rw [← hVp]; exact hdomX)
      (by rw [← hVp]; exact V.same_free q)
    rw [← hVp] at h1
    exact h1
  obtain ⟨Cx₀, hCx₀⟩ := hctx
  obtain ⟨Cx, hCx⟩ := (Cx₀.withStart hs hsa).congr hOf.symm
  have heps : ∀ j, t.geometry.epsilon j = probeCeiling (X.plan R).working j := by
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
      exact probeSupply_followsFreeRules hX₀_glob Sup q
    change FollowsFreeRules (FreePath.withStart (V.path q) s hs hsa)
    rw [followsFreeRules_withStart]
    exact hvar
  have hdetAll : ∀ sign j, t.geometry.determination sign j =
      chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic :=
    fun sign j => by
      rw [hchart]
      exact hdet' sign j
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
    rooms := hrooms }, hlog, ⟨hs, hsa, rfl⟩, ⟨Cx, hCxreg, hdetAll⟩⟩

/- Proof sketch (it sits at the end of this file so that its private lemmas are visible).
source: 02-flags.tex:338–407; 03-separation.tex:91–112,1211–1218,1237,1277–1284,1335–1374.
idea: the proof of `suppliedFree_probeTestsAt` above, verbatim, with one more conjunct,
`ChartFamilyStarts E I.test` (PathSupply/FamilyStarts.lean). Fix the order `N`. Take `J` with
`N + 2 ≤ J` and the uniform estimates `U_N` from `Packages.flag_path_estimates hA' hB0.le X₀ N`, and the
variation `V_N` of `Sup.variations J` (same paths `Sup.path`, width `Sup.width`, first index `Sup.first`,
chart determinations on `Sup.region`). The members are `tst i` at the index `i + q₀`, on
`FreePath.withStart (V.path (i + q₀)) s` (same domain, free logarithms, reference logarithms and
backgrounds; anchor = working anchor, `ProbeMemberSpec`), with the chart context `Cx` of
`exists_probeMember` (`Cx.region = Sup.region (i + q₀)`, `hCxreg`) whose chart determination is the
test's. For `i + q₀ ≥ U_N.first`: the estimates of `U_N` hold on the angular ranges from
`(V_N.path (i + q₀)).anchor − B` with the common constant, polylog power, error and exceptional
errors; move them to the test path (the chart determination reads the free logarithms and the domain,
both equal) and to every later start (`PathEstimates.exists_later`), as `seed_estimates`
(SeedFamilyData.lean:62) does per member. Backgrounds of order `J`: `V_N.background` on the same
ranges, as `seed_backgrounds`, with constants at most the variation's. The finitely many members with
`i + q₀ < U_N.first`: from their contexts at orders `N` and `J` (`Cx.estimates`, `Cx.backgrounds`) at
one later start; enlarge `M` and the constants to the finite maxima. Ordinary tests of order `N`: the
probe returns `b + (t − b) e^{−δ_q (z − c_q)}` with `δ_q ≤ deltaBound` on the strip of half width
one inside the chart region (`Sup.region_strip`), started at `S₀` (the start may lie at most one unit
after `S₀`); their real jets of every positive order are bounded by one vanishing modulus
(`probeJet_bounds`). For the finitely many members below `U_N.first`, `OrdinaryTest.exists_late` from
one fixed order-`N` test of each (`Cx.ordinary N 0`, its start below `S₀` once `M` exceeds it) gives
the start `S₀ + 1` and one modulus for every `S₀` (the cut domains decrease in `S₀`).
`M := max (offsets) 0`, width `Sup.width`.
constants: as in `suppliedFree_probeTestsAt`. -/
set_option maxHeartbeats 800000 in
/-- `suppliedFree_probeTestsAt` whose probe families also have the later-order chart controls from
common starts (`ChartFamilyStarts`), and whose members are ready for the members of the frame.
Source: 02-flags.tex:338–407; 03-separation.tex:91–112,1146–1166,1211–1218,1288–1299,1335–1374. -/
theorem suppliedFree_probeTestsAt_starts_ready (X : FrameDispersal E)
    (W : PacketRegimeWitness X.core) {p : ℕ} (M : Fin p → Fin n → ℝ)
    (R₀ : PacketRequest m n k b) (hR₀ : R₀.retainedJoins = ∅)
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (hKb : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    ∃ (room : Set (Space n)) (deltaBound : ℝ), IsOpen room ∧ b ∈ room ∧ 0 < deltaBound ∧
      ∀ t ∈ room, OrdinaryConstraint b M (fun j => (t j : ℂ)) → ∃ (R : PacketRequest m n k b)
        (I : ControlledPacketTests F b (X.plan R).working ℕ)
        (Ev : ∀ q, PacketEvaluation X.core (I.test q))
        (targets : PacketTargets X.core (X.plan R).working) (delta lead : ℕ → ℝ),
        R₀.GrowthExtension R ∧
        SuppliedFreeFamily X I Ev ∧
        (X.plan R).working.retainedJoins = ∅ ∧ (X.plan R).working.ordinary.larger ⊆ K ∧
        (fun j => (t j : ℂ)) ∈ (X.plan R).working.ordinary.smaller ∧
        (∀ q, 0 < delta q) ∧ Tendsto delta atTop (𝓝 0) ∧ (∀ q, delta q ≤ deltaBound) ∧
        (∀ q, 0 ≤ lead q) ∧ Tendsto lead atTop atTop ∧
        Tendsto (fun q => delta q * lead q) atTop (𝓝 0) ∧
        (∀ q, (I.test q).path.anchor = (I.test q).workingAnchor) ∧
        (∀ q j, targets.point q (Fin.castAdd k j) = t j) ∧
        (∀ q, (I.test q).input (((I.test q).workingAnchor + lead q : ℝ) : ℂ) =
          fun j => (targets.point q j : ℂ)) ∧
        (∀ q, (Ev q).lift true X.core.firstBand = targets.lift q) ∧
        (∀ q z j, (I.test q).ordinary.value z j =
          (b j : ℂ) + ((t j - b j : ℝ) : ℂ) *
            Complex.exp (-(delta q : ℂ) *
              (z - (((I.test q).workingAnchor + lead q : ℝ) : ℂ)))) ∧
        (∀ q z, OrdinaryConstraint b M ((I.test q).ordinary.value z)) ∧
        Hilbert16.PacketCalculus.TestsValueOffsetProfile I (fun _ => t)
          (fun q => (I.test q).workingAnchor + lead q) ∧
        ChartFamilyStarts E I.test ∧ (∀ q, MemberReady X (I.test q)) ∧
        ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ q,
          (fun j => targets.point q (Fin.natAdd n j)) = fun j => W.point (index q) (Fin.natAdd n j) := by
  classical
  have _ := hK
  obtain ⟨R, room, hgrowth, hroom_open, hb_room, hjoins, hlarger_sub_K, ht_small, ht_ord⟩ :=
    exists_probe_working_request_at X R₀ hR₀ K hKb
  obtain ⟨hρ0, hρ1, -⟩ := probeRate_compact (X.plan R).working
  refine ⟨room, probeRate (X.plan R).working, hroom_open, hb_room, hρ0, fun t ht hM => ?_⟩
  obtain ⟨T₀, hT₀_ord, hT₀_free⟩ := exists_probeTargets_along X W t (ht_ord t ht) (ht_small t ht)
  have hB0 : 0 < seedBackstep (X.plan R).working := seedBackstep_pos (X.plan R).working
  have hB2 : seedBackstep (X.plan R).working / 2 = (X.plan R).working.backstep + 3 := by
    unfold seedBackstep; ring
  have hbs := (X.plan R).working.backstep_nonnegative
  obtain ⟨σ₀, A', hA', X₀, hσ₀, _, hX₀_glob, hX₀_dom, hX₀_hit⟩ :=
    exists_aimedPaths T₀.flag T₀.flag_saturated X.nodes_pos (seedBackstep (X.plan R).working) hB0
  obtain ⟨P, hP⟩ := exists_probeChartPaths X R T₀ σ₀ X₀
  obtain ⟨Sup, hSup⟩ := chartVariationSupply_of_probePaths X R T₀ σ₀ hA' X₀ hX₀_dom P hP
  set N := (X.plan R).working.jetOrder + (X.plan R).working.taylorOrder
  obtain ⟨J, hJ, hU⟩ := Packages.flag_path_estimates_proof hA' hB0.le X₀ N
  have hJ1 : 1 ≤ J := by omega
  obtain ⟨V, hVw, hVp, hVf, hVd⟩ := Sup.variations J
  obtain ⟨U⟩ := hU V
  obtain ⟨UC, hUC⟩ := AimedContours.exists_uniformContours_seed U hB0
    (X.plan R).working.minimumSideWeight 2 (X.plan R).working.minimumSideWeight_positive
    ⟨le_rfl, by norm_num⟩ (probeCeiling (X.plan R).working) (probeCeiling_pos (X.plan R).working)
    hA' (by omega)
  obtain ⟨qBase, TfBase, hBaseFirst, hBaseKind, hBaseForward, hBaseGeometry⟩ :=
    exists_probeControlledFamily_geometry X R T₀ σ₀ hA' X₀ hX₀_glob P hP Sup hSup
      hJ1 V hVw hVp hVf hVd U UC hUC
  have hBaseRooms : ∀ i, ChartTestRooms E (TfBase.test i) := fun i =>
    (hBaseGeometry i).1.rooms
  obtain ⟨Hc, hHc_cmp, hHc⟩ := X.family_coverage R TfBase hBaseRooms
  obtain ⟨Hm, hHm_cmp, hHm_cov⟩ := X.member_cover R ℕ TfBase hBaseRooms
  obtain ⟨qCore, hCore⟩ := probe_tail_ready V hA' hJ1 Hc
    (fun e he => standardKind_of_chartComparison (hHc_cmp e he))
  obtain ⟨qMember, hMember⟩ := probe_tail_ready V hA' hJ1 Hm
    (fun e he => standardKind_of_chartComparison (hHm_cmp e he))
  let shift := max qCore qMember
  set q₀ := shift + qBase with hq₀
  let Tf : ControlledPacketTests F b (X.plan R).working ℕ :=
    { TfBase.reindex (fun i : ℕ => i + shift) with
      startFloor := seedBackstep (X.plan R).working / 2
      start_floor := by
        intro i sign j hj
        change (TfBase.test (i + shift)).path.anchor - seedBackstep (X.plan R).working / 2 ≤
          ((TfBase.test (i + shift)).geometry.room sign j).start
        have hg := (hBaseGeometry (i + shift)).1
        rw [(TfBase.test (i + shift)).geometry.common_start sign j,
          hg.geom_commonStart, hg.path_anchor]
        unfold seedBackstep; linarith [(X.plan R).working.backstep_positive] }
  let tst := Tf.test
  set Th := Tf.threshold with hTh
  have hThk : ∀ e ∈ Th.comparisons, StandardKind e.1 := hBaseKind
  have hfirst : ∀ i, UC.first ≤ i + q₀ := fun i => by dsimp [q₀]; omega
  have hgeo : ∀ i,
      let q := i + q₀
      let tst := Tf.test i
      ProbeGeometrySpec X R T₀ σ₀ X₀ UC q tst ∧
      (∀ sign j z, z ∈ (tst.geometry.room sign j).domain → ChartLogRegion tst.path j z) ∧
      (∃ (hs' : (V.path q).start ≤ (V.path q).anchor - (X.plan R).working.backstep)
        (hsa' : (V.path q).anchor - (X.plan R).working.backstep < (V.path q).anchor),
        tst.path = FreePath.withStart (V.path q)
          ((V.path q).anchor - (X.plan R).working.backstep) hs' hsa') ∧
      ∃ Cx : ChartPathContext E tst.path tst.ordinary.value, Cx.region = Sup.region q ∧
        ∀ sign j, tst.geometry.determination sign j =
          chartDetermination E tst.path tst.ordinary.value Cx.region Cx.region_open
            Cx.analytic := by
    intro i
    simpa only [Tf, ControlledPacketTests.reindex, q₀, Nat.add_assoc]
      using hBaseGeometry (i + shift)
  have hmem : ∀ i, ∃ Ev : PacketEvaluation X.core (tst i),
      ProbeMemberSpec X R T₀ σ₀ X₀ UC (i + q₀) (tst i) Ev := by
    intro i
    obtain ⟨g, hlog, -, Cx, -, hdet⟩ := hgeo i
    have hready : ∀ sign j z, z ∈ ((tst i).geometry.room sign j).domain →
        Hc.Ready (tst i).path z.re := by
      intro sign j z hz e he
      have hre := hz.1
      rw [(tst i).geometry.common_start sign j, g.geom_commonStart] at hre
      rw [rateExpression_eval_eq_of_referenceLog g.path_referenceLog g.path_anchor]
      exact hCore (i + q₀) (by dsimp [q₀, shift]; omega) z.re (by
        change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < z.re
        linarith) e he
    obtain ⟨Ev, hEvl, hEvc⟩ := X.chart_evaluation (X.ordinary_chart R) (tst i)
      Cx.region_open Cx.analytic Cx.smallest_free hdet hlog Hc (hHc (i + shift)) hready
    exact ⟨Ev, probeMemberSpec_of_geometry X R T₀ σ₀ X₀ UC (i + q₀) (tst i) Ev g hEvl hEvc⟩
  choose Ev htst using hmem
  have hlog := fun i => (hgeo i).2.1
  have hpathx := fun i => (hgeo i).2.2.1
  have hCxx := fun i => (hgeo i).2.2.2
  obtain ⟨Kb, _, hKb_room⟩ := ordinaryRoom_bounded (X.plan R).working.ordinary
  obtain ⟨μ, Mj, hMj, hjets⟩ := probeJet_bounds hρ0 hρ1 Kb
  let σ : ℕ → ℕ := fun q => σ₀ (q + q₀)
  have hσ : StrictMono σ := hσ₀.comp (fun _ _ h => Nat.add_lt_add_right h q₀)
  let targets : PacketTargets X.core (X.plan R).working := probeTargets_reindex T₀ σ hσ
  let delta : ℕ → ℝ := fun q => probeMemberRate (X.plan R).working X₀ (q + q₀)
  let lead : ℕ → ℝ := fun q => ((q + q₀ : ℕ) : ℝ)
  have hlead_top : Tendsto lead atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge M
    refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
    have h1 : (N₀ : ℝ) ≤ ((q + q₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ q + q₀)
    exact hN₀.trans h1
  have hden1_top : Tendsto (fun q : ℕ => ((q + q₀ : ℕ) : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 hlead_top
  have hinv_zero : Tendsto (fun q : ℕ => probeRate (X.plan R).working / (((q + q₀ : ℕ) : ℝ) + 1))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden1_top
  have hformula : ∀ q z j, (tst q).ordinary.value z j =
      (b j : ℂ) + ((t j - b j : ℝ) : ℂ) *
        Complex.exp (-(delta q : ℂ) *
          (z - (((tst q).workingAnchor + lead q : ℝ) : ℂ))) := by
    intro q z j
    have hcenter : (tst q).workingAnchor + lead q = probeCenter X₀ (q + q₀) := by
      change (tst q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
      rw [(htst q).workingAnchor_eq, V.same_anchor]
      rfl
    change (tst q).ordinary.value z j = _
    rw [(htst q).ord_value, hcenter]
    change probeInterpolant b (fun j' => T₀.point (σ q) (Fin.castAdd k j'))
      (delta q) (probeCenter X₀ (q + q₀)) z j = _
    unfold probeInterpolant
    dsimp only
    rw [hT₀_ord (σ q) j]
  have hcen : ∀ q, (tst q).workingAnchor + lead q = probeCenter X₀ (q + q₀) := by
    intro q
    change (tst q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
    rw [(htst q).workingAnchor_eq, V.same_anchor]
    rfl
  have hδτ : ∀ q, delta q ≤ probeRate (X.plan R).working /
      (1 + |(tst q).workingAnchor + lead q|) := by
    intro q
    rw [hcen q]
    exact probeMemberRate_le_tau (X.plan R).working X₀ (q + q₀)
  have hδS : ∀ q, delta q * (lead q + seedBackstep (X.plan R).working / 2 + 1) ≤ 1 / 2 :=
    fun q => probeMemberRate_half_bound (X.plan R).working X₀ (q + q₀)
  have hS : (X.plan R).working.backstep ≤ seedBackstep (X.plan R).working / 2 + 1 := by
    linarith [hB2]
  have hanc : ∀ q, (tst q).path.anchor = (tst q).workingAnchor := fun q =>
    ((htst q).path_anchor).trans ((htst q).workingAnchor_eq).symm
  have hhw : ∀ q, (tst q).ordinary.halfWidth = 1 := fun q => (htst q).ord_halfWidth
  have hre : ∀ q sign j (z : ℂ), z ∈ ((tst q).geometry.room sign j).domain →
      (tst q).path.anchor - seedBackstep (X.plan R).working / 2 < z.re := by
    intro q sign j z hz
    have h1 : ((tst q).geometry.room sign j).start < z.re := hz.1
    rw [(tst q).geometry.common_start sign j, (htst q).geom_commonStart] at h1
    rw [(htst q).path_anchor]
    linarith
  have hVO := tests_valueOffsetProfile_of_probe Tf t delta lead (probeRate (X.plan R).working)
    (probeRate_compact (X.plan R).working).1 (probeRate_compact (X.plan R).working).2.1
    (fun q => probeMemberRate_pos (X.plan R).working X₀ (q + q₀)) hδτ hδS hS hanc hhw hre
    hformula
  have hSf : ∀ i : ℕ, Sup.first ≤ i + q₀ := fun i => by
    rw [← hVf]
    exact U.first_after.trans (UC.first_after.trans (hfirst i))
  have hjetN : ∀ (i : ℕ) (j : Fin n) (r : ℕ) (u : ℝ), (u : ℂ) ∈ (tst i).ordinary.domain →
      0 < r → ‖realJet r (fun v => ((tst i).ordinary.real_reference v j : ℂ)) u‖ ≤ μ.value u := by
    intro i j r u hu hr
    have hu' := hu
    rw [(htst i).ord_domain] at hu'
    have hu_re : (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working / 2 - 1 < u := by
      have := hu'.1; simp only [Complex.ofReal_re] at this; unfold seedBackstep; linarith [(X.plan R).working.backstep_positive]
    have hanch : (V.path (i + q₀)).anchor = (X₀.path (i + q₀)).anchor :=
      V.same_anchor (i + q₀)
    rw [hanch] at hu_re
    set δ := probeMemberRate (X.plan R).working X₀ (i + q₀) with hδ_def
    set τ := probeCenter X₀ (i + q₀) with hτ_def
    have hδpos : 0 < δ := probeMemberRate_pos (X.plan R).working X₀ (i + q₀)
    have hδ_tau : δ ≤ probeRate (X.plan R).working / (1 + |τ|) :=
      probeMemberRate_le_tau (X.plan R).working X₀ (i + q₀)
    have hδB : δ * (seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) ≤
        probeRate (X.plan R).working :=
      probeMemberRate_mul_backstep_le (X.plan R).working X₀ (i + q₀)
    have hexp_arg : -δ * (u - τ) ≤ 1 := by
      have hgap : -(seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) < u - τ := by
        dsimp [τ, probeCenter]
        linarith
      have hmul : -δ * (u - τ) ≤
          δ * (seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) := by
        nlinarith [hδpos.le]
      exact hmul.trans (hδB.trans hρ1)
    rw [(htst i).ord_real_ref]
    have hbd := hKb_room _ (T₀.ordinary_range (σ₀ (i + q₀))) j
    exact (hjets (b j) (T₀.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j) τ δ
      hδpos hδ_tau hbd.2 hbd.1 r u hexp_arg).2 hr
  obtain ⟨Dt, hDt⟩ : ∃ Dt : ℝ,
      Dt = probeRate (X.plan R).working * max Kb 0 * Real.exp 1 := ⟨_, rfl⟩
  have hDt0 : 0 ≤ Dt := by
    rw [hDt]
    exact mul_nonneg (mul_nonneg hρ0.le (le_max_right _ _)) (Real.exp_pos 1).le
  have forwardDerivative (i : ℕ) (z : ℂ) (haz : (tst i).workingAnchor ≤ z.re) :
      ‖deriv (tst i).ordinary.value z‖ ≤ Dt := by
    set δ := probeMemberRate (X.plan R).working X₀ (i + q₀)
    set τ := probeCenter X₀ (i + q₀)
    set c : Space n := fun j => T₀.point (σ₀ (i + q₀)) (Fin.castAdd k j) - b j
    have hδ0 : 0 ≤ δ := (probeMemberRate_pos (X.plan R).working X₀ (i + q₀)).le
    have hδle : δ ≤ probeRate (X.plan R).working :=
      probeMemberRate_le (X.plan R).working X₀ (i + q₀)
    have hc : ∀ j, |c j| ≤ max Kb 0 := fun j =>
      ((hKb_room _ (T₀.ordinary_range (σ₀ (i + q₀))) j).1).trans (le_max_left _ _)
    have hexp : -δ * (z.re - τ) ≤ 1 := by
      have hanch : (V.path (i + q₀)).anchor = (X₀.path (i + q₀)).anchor := V.same_anchor (i + q₀)
      have hgap : -(seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) ≤ z.re - τ := by
        dsimp [τ, probeCenter]
        linarith [(htst i).workingAnchor_eq, seedBackstep_pos (X.plan R).working]
      have hmul : -δ * (z.re - τ) ≤
          δ * (seedBackstep (X.plan R).working + 2 + ((i + q₀ : ℕ) : ℝ)) := by nlinarith
      exact hmul.trans
        ((probeMemberRate_mul_backstep_le (X.plan R).working X₀ (i + q₀)).trans hρ1)
    have hderiv : deriv (tst i).ordinary.value z =
        fun j => (c j : ℂ) * (Complex.exp (-(δ : ℂ) * (z - (τ : ℂ))) * (-(δ : ℂ))) := by
      have hfun : (tst i).ordinary.value = fun w : ℂ =>
          fun j => (b j : ℂ) + (c j : ℂ) * Complex.exp (-(δ : ℂ) * (w - (τ : ℂ))) := by
        funext w; rw [(htst i).ord_value]; rfl
      rw [hfun]
      refine HasDerivAt.deriv (hasDerivAt_pi.2 fun j => ?_)
      have h1 : HasDerivAt (fun w : ℂ => -(δ : ℂ) * (w - (τ : ℂ))) (-(δ : ℂ)) z := by
        have h := ((hasDerivAt_id' z).sub_const (τ : ℂ)).const_mul (-(δ : ℂ))
        rw [mul_one] at h; exact h
      exact (h1.cexp.const_mul (c j : ℂ)).const_add (b j : ℂ)
    have hnorm_e : ‖Complex.exp (-(δ : ℂ) * (z - (τ : ℂ)))‖ ≤ Real.exp 1 := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ?_
      have hre' : (-(δ : ℂ) * (z - (τ : ℂ))).re = -δ * (z.re - τ) := by simp
      rw [hre']; exact hexp
    have hbd : ‖deriv (tst i).ordinary.value z‖ ≤ Dt := by
      rw [hderiv, hDt]
      refine (pi_norm_le_iff_of_nonneg (hDt ▸ hDt0)).2 fun l => ?_
      have h1 : ‖Complex.exp (-(δ : ℂ) * (z - (τ : ℂ)))‖ * δ ≤
          Real.exp 1 * probeRate (X.plan R).working :=
        mul_le_mul hnorm_e hδle hδ0 (Real.exp_pos 1).le
      have h2 : |c l| * (‖Complex.exp (-(δ : ℂ) * (z - (τ : ℂ)))‖ * δ) ≤
          max Kb 0 * (Real.exp 1 * probeRate (X.plan R).working) :=
        mul_le_mul (hc l) h1 (mul_nonneg (norm_nonneg _) hδ0) (le_max_right _ _)
      have hnorm : ‖(c l : ℂ) * (Complex.exp (-(δ : ℂ) * (z - (τ : ℂ))) * (-(δ : ℂ)))‖ =
          |c l| * (‖Complex.exp (-(δ : ℂ) * (z - (τ : ℂ)))‖ * δ) := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hδ0]
      rw [hnorm]
      linarith
    exact hbd
  have forwardStrip : OrdinaryForwardUnitStrip (fun i => (tst i).ordinary)
      (fun i => (tst i).workingAnchor) := by
    refine ⟨0, Dt, le_rfl, hDt0, ?_⟩
    intro i z front thin
    have after : (tst i).workingAnchor ≤ z.re := by simpa using front
    refine ⟨?_, forwardDerivative i z after⟩
    rw [(htst i).ord_domain]
    refine ⟨?_, thin⟩
    linarith [(htst i).workingAnchor_eq, (X.plan R).working.backstep_positive]
  have hstarts : ChartFamilyStarts E tst := by
    refine ⟨?_, forwardStrip⟩
    intro Nn
    obtain ⟨J, hJN, hUN⟩ := Packages.flag_path_estimates_proof hA' hB0.le X₀ Nn
    obtain ⟨VN, hVNw, hVNp, hVNf, hVNd⟩ := Sup.variations J
    obtain ⟨UN⟩ := hUN VN
    have hVNpath : ∀ q, VN.path q = V.path q := fun q => by rw [hVNp, hVp]
    have hVNanch : ∀ q, (V.path q).anchor = (VN.path q).anchor := fun q => by
      rw [hVNpath q]
    have hEarly : ∀ i : ℕ, ∃ S : ℝ, (V.path (i + q₀)).anchor ≤ S ∧
        ∃ H : PathEstimates (V.path (i + q₀))
          (fun _ _ => chartDetermination E (V.path (i + q₀)) (probeOrdinary T₀ σ₀ X₀ (i + q₀))
            (Sup.region (i + q₀)) (Sup.region_open (i + q₀)) (Sup.analytic (i + q₀)))
          Nn Sup.width S, True := by
      intro i
      obtain ⟨S, hS, ⟨Hp⟩⟩ :=
        probe_estimates hA' Sup (i + q₀) (hSf i) Nn (V.path (i + q₀)).anchor
      obtain ⟨H', -⟩ := probe_pathEstimates_transport (hQ := (congrFun hVp (i + q₀)).symm)
        (w' := Sup.width) (S' := S) (Sup.region_open (i + q₀)) (Sup.analytic (i + q₀))
        (H := Hp) (fun _ _ => rfl) rfl rfl
      exact ⟨S, hS, H', trivial⟩
    choose S hS HE _ using hEarly
    set M : ℝ := ∑ j ∈ Finset.range UN.first, (S j - (V.path (j + q₀)).anchor) with hM_def
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => sub_nonneg.2 (hS j)
    have hMle : ∀ i, i < UN.first → S i - (V.path (i + q₀)).anchor ≤ M := fun i hi =>
      Finset.single_le_sum (f := fun j => S j - (V.path (j + q₀)).anchor)
        (fun j _ => sub_nonneg.2 (hS j)) (Finset.mem_range.2 hi)
    have hE0 : ∀ u : ℝ, 0 ≤ ∑ j ∈ Finset.range UN.first, (HE j).error.value u :=
      fun u => Finset.sum_nonneg fun j _ => (HE j).error.nonnegative u
    have hEx0 : ∀ (p : ℕ) (u : ℝ),
        0 ≤ ∑ j ∈ Finset.range UN.first, ((HE j).exceptional_error p).value u :=
      fun p u => Finset.sum_nonneg fun j _ => ((HE j).exceptional_error p).nonnegative u
    have hsumC : 0 ≤ ∑ j ∈ Finset.range UN.first, max (HE j).constant 0 :=
      Finset.sum_nonneg fun j _ => le_max_right _ _
    let err : VanishingModulus :=
      { value := fun u => UN.error.value u + ∑ j ∈ Finset.range UN.first, (HE j).error.value u
        nonnegative := fun u => add_nonneg (UN.error.nonnegative u) (hE0 u)
        tends_zero := by
          have h := UN.error.tends_zero.add
            (tendsto_finset_sum (Finset.range UN.first) fun j _ => (HE j).error.tends_zero)
          simpa using h }
    let exc : ℕ → VanishingModulus := fun p =>
      { value := fun u => (UN.exceptional_error p).value u +
          ∑ j ∈ Finset.range UN.first, ((HE j).exceptional_error p).value u
        nonnegative := fun u => add_nonneg ((UN.exceptional_error p).nonnegative u) (hEx0 p u)
        tends_zero := by
          have h := (UN.exceptional_error p).tends_zero.add
            (tendsto_finset_sum (Finset.range UN.first) fun j _ =>
              ((HE j).exceptional_error p).tends_zero)
          simpa using h }
    have hUni : ∀ q (h : UN.first ≤ q), ∃ H' : PathEstimates (V.path q)
        (fun _ _ => chartDetermination E (V.path q) (probeOrdinary T₀ σ₀ X₀ q) (Sup.region q)
          (Sup.region_open q) (Sup.analytic q)) Nn Sup.width
        ((V.path q).anchor - seedBackstep (X.plan R).working),
        H'.constant ≤ UN.constant ∧ H'.polylogPower ≤ UN.polylogPower ∧
        (∀ u, H'.error.value u ≤ UN.error.value u) ∧
        ∀ (p : ℕ) (u : ℝ), (H'.exceptional_error p).value u ≤
          (UN.exceptional_error p).value u := by
      intro q h
      obtain ⟨H', h1, h2, h3, h4⟩ := probe_pathEstimates_transport (hQ := hVNpath q)
        (w' := Sup.width) (S' := (V.path q).anchor - seedBackstep (X.plan R).working)
        (Sup.region_open q) (Sup.analytic q) (H := UN.estimate q h)
        (fun sign j => hVNd q sign j) hVNw.symm (by rw [hVNanch q])
      refine ⟨H', ?_, ?_, ?_, ?_⟩
      · rw [h1]; exact UN.bound q h
      · rw [h2]; exact UN.polylog_bound q h
      · intro u; rw [h3 u]; exact UN.error_bound q h u
      · intro p u; rw [h4 p u]; exact UN.exceptional_error_bound q h p u
    have hbgX : ∀ q, Sup.first ≤ q → ∀ j l : Fin m, ∃ c : ControlledBackground J,
        angularRange (V.path q) j Sup.width ((V.path q).anchor - seedBackstep (X.plan R).working)
          ⊆ c.domain ∧
        Set.EqOn c.value (fun z => E.background (probeOrdinary T₀ σ₀ X₀ q z) l)
          (angularRange (V.path q) j Sup.width
            ((V.path q).anchor - seedBackstep (X.plan R).working)) ∧
        (∀ u, c.reference u = ((V.path q).referenceBackground u l : ℂ)) ∧
        c.constant ≤ VN.constant := by
      intro q hq j l
      have hq' : VN.first ≤ q := by rw [hVNf]; exact hq
      refine ⟨VN.background q true j l, ?_, ?_, ?_, VN.background_bound q true j l⟩
      · have h := VN.background_domain q hq' true j l
        rw [hVNpath q, hVNw] at h
        exact h
      · have h := VN.current_background q hq' true j l
        rw [hVNd q true j, hVNpath q, hVNw] at h
        exact h
      · intro u
        have h := VN.real_background q true j l u
        rw [hVNpath q] at h
        exact h
    refine ⟨J, M, Sup.width,
      VN.constant + UN.constant + ∑ j ∈ Finset.range UN.first, max (HE j).constant 0 + Dt,
      UN.polylogPower + ∑ j ∈ Finset.range UN.first, (HE j).polylogPower, err, exc, μ, hJN,
      hM0, Sup.width_large, ?_⟩
    intro i S₀ hS₀
    rw [(htst i).workingAnchor_eq] at hS₀
    obtain ⟨Cx, hCxr, hdetC⟩ := hCxx i
    obtain ⟨hs', hsa', hPt⟩ := hpathx i
    have hBsub : (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working ≤ S₀ := by
      linarith [hM0, hB0]
    have hEst : ∃ H'' : PathEstimates (tst i).path
        (fun _ _ => chartDetermination E (tst i).path (tst i).ordinary.value Cx.region
          Cx.region_open Cx.analytic) Nn Sup.width S₀,
        H''.constant ≤ VN.constant + UN.constant +
            ∑ j ∈ Finset.range UN.first, max (HE j).constant 0 + Dt ∧
        H''.polylogPower ≤ UN.polylogPower + ∑ j ∈ Finset.range UN.first, (HE j).polylogPower ∧
        (∀ u, H''.error.value u ≤ err.value u) ∧
        ∀ (p : ℕ) (u : ℝ), (H''.exceptional_error p).value u ≤ (exc p).value u := by
      by_cases hi : i < UN.first
      · have hle : S i ≤ S₀ := by
          have := hMle i hi
          linarith
        obtain ⟨H'', h1, h2, h3, h4⟩ := probe_member_pathEstimates hPt (htst i).ord_value
          (Sup.region_open (i + q₀)) (Sup.analytic (i + q₀)) hCxr Cx.region_open Cx.analytic
          hle (HE i)
        have hc : (HE i).constant ≤ ∑ j ∈ Finset.range UN.first, max (HE j).constant 0 :=
          (le_max_left _ _).trans (Finset.single_le_sum (f := fun j => max (HE j).constant 0)
            (fun j _ => le_max_right _ _) (Finset.mem_range.2 hi))
        have hp : (HE i).polylogPower ≤ ∑ j ∈ Finset.range UN.first, (HE j).polylogPower :=
          Finset.single_le_sum (f := fun j => (HE j).polylogPower)
            (fun j _ => Nat.zero_le _) (Finset.mem_range.2 hi)
        have he : ∀ u, (HE i).error.value u ≤ ∑ j ∈ Finset.range UN.first, (HE j).error.value u :=
          fun u => Finset.single_le_sum (f := fun j => (HE j).error.value u)
            (fun j _ => (HE j).error.nonnegative u) (Finset.mem_range.2 hi)
        have hex : ∀ (p : ℕ) (u : ℝ), ((HE i).exceptional_error p).value u ≤
            ∑ j ∈ Finset.range UN.first, ((HE j).exceptional_error p).value u :=
          fun p u => Finset.single_le_sum (f := fun j => ((HE j).exceptional_error p).value u)
            (fun j _ => ((HE j).exceptional_error p).nonnegative u) (Finset.mem_range.2 hi)
        refine ⟨H'', ?_, ?_, ?_, ?_⟩
        · rw [h1]; linarith [VN.constant_positive, UN.constant_positive]
        · rw [h2]; omega
        · intro u
          rw [h3 u]
          show (HE i).error.value u ≤ UN.error.value u + ∑ j ∈ Finset.range UN.first,
            (HE j).error.value u
          linarith [he u, UN.error.nonnegative u]
        · intro p u
          rw [h4 p u]
          show ((HE i).exceptional_error p).value u ≤ (UN.exceptional_error p).value u +
            ∑ j ∈ Finset.range UN.first, ((HE j).exceptional_error p).value u
          linarith [hex p u, (UN.exceptional_error p).nonnegative u]
      · obtain ⟨Hb, hb1, hb2, hb3, hb4⟩ := hUni (i + q₀) (by omega)
        obtain ⟨H'', h1, h2, h3, h4⟩ := probe_member_pathEstimates hPt (htst i).ord_value
          (Sup.region_open (i + q₀)) (Sup.analytic (i + q₀)) hCxr Cx.region_open Cx.analytic
          hBsub Hb
        refine ⟨H'', ?_, ?_, ?_, ?_⟩
        · rw [h1]; linarith [VN.constant_positive]
        · rw [h2]; omega
        · intro u
          rw [h3 u]
          show Hb.error.value u ≤ UN.error.value u + ∑ j ∈ Finset.range UN.first,
            (HE j).error.value u
          linarith [hb3 u, hE0 u]
        · intro p u
          rw [h4 p u]
          show (Hb.exceptional_error p).value u ≤ (UN.exceptional_error p).value u +
            ∑ j ∈ Finset.range UN.first, ((HE j).exceptional_error p).value u
          linarith [hb4 p u, hEx0 p u]
    unfold ChartPathControlFrom
    refine ⟨Cx, hdetC, hEst, ?_, ?_, ?_⟩
    · intro j l
      obtain ⟨c, hcd, hce, hcr, hcc⟩ := hbgX (i + q₀) (hSf i) j l
      refine ⟨c, ?_, ?_, ?_, ?_⟩
      · rw [hPt]
        exact (probe_angularRange_withStart (V.path (i + q₀)) _ hs' hsa' j Sup.width _ S₀
          hBsub).trans hcd
      · rw [hPt, (htst i).ord_value]
        intro z hz
        exact hce (probe_angularRange_withStart (V.path (i + q₀)) _ hs' hsa' j Sup.width _ S₀
          hBsub hz)
      · intro u
        rw [hPt]
        exact hcr u
      · have hsumC' := hsumC
        linarith [UN.constant_positive]
    · obtain ⟨O, hOv, hOs, -, hOd, hOr⟩ := exists_probeInterpolant_test_at b
        (fun j => T₀.point (σ₀ (i + q₀)) (Fin.castAdd k j))
        (probeMemberRate_pos (X.plan R).working X₀ (i + q₀)) (probeCenter X₀ (i + q₀)) Nn S₀
      have hOref : O.real_reference = (tst i).ordinary.real_reference := by
        rw [hOr, (htst i).ord_real_ref]
      refine ⟨O, ?_, ?_, ?_, ?_, ?_⟩
      · rw [(htst i).ord_value]; exact hOv
      · exact hOs.symm.le
      · rw [hOs]; linarith
      · rw [hCxr, hOd]
        intro z hz
        exact Sup.region_strip (i + q₀) hz.2
      · intro j r hr _hrN u hu
        rw [hOd] at hu
        have hu1 : S₀ < u := by simpa using hu.1
        have hmemU : (u : ℂ) ∈ (tst i).ordinary.domain := by
          rw [(htst i).ord_domain, Set.mem_setOf_eq]
          constructor
          · simp only [Complex.ofReal_re]
            linarith [hM0, hB0]
          · simp
        rw [hOref]
        exact hjetN i j r u hmemU hr
    · intro _ z hz
      have haz : (tst i).workingAnchor ≤ z.re := by
        linarith [(htst i).workingAnchor_eq, hM0, hS₀, hz.1]
      have hbd := forwardDerivative i z haz
      linarith [VN.constant_positive, UN.constant_positive]

  refine ⟨R, Tf, Ev, targets, delta, lead, hgrowth, ?_, hjoins, hlarger_sub_K, ht_small t ht,
    fun q => probeMemberRate_pos (X.plan R).working X₀ (q + q₀), ?_,
    fun q => probeMemberRate_le (X.plan R).working X₀ (q + q₀),
    fun q => Nat.cast_nonneg (q + q₀), hlead_top, ?_,
    fun q => ((htst q).path_anchor).trans ((htst q).workingAnchor_eq).symm,
    fun q j => hT₀_ord (σ q) j, ?_, ?_, hformula, ?_, hVO, hstarts, ?_, ?_⟩
  · -- SuppliedFreeFamily X Tf Ev
    refine ⟨fun q => (htst q).chart_bg_eval, fun q => (htst q).supplied_test,
      fun q => (htst q).follows_free, ?_, ?_, ⟨?_⟩, ?_, ?_, fun q => (htst q).rooms⟩
    · refine ControlledPacketTests.UniformForwardThresholds.clockFree fun H hH bk hbk => ?_
      have hHk : ∀ e ∈ H.comparisons, StandardKind e.1 := by
        intro e he
        obtain ⟨t', ht', heq⟩ := hH e he
        rw [heq]
        exact hThk t' ht'
      obtain ⟨q₃, hq₃⟩ := probe_tail_ready V hA' hJ1 H hHk
      refine ⟨q₃, fun i hi u hu e he => ?_⟩
      change (tst i).workingAnchor - bk ≤ u at hu
      change e.2 ≤ e.1.eval (tst i).path u
      rw [rateExpression_eval_eq_of_referenceLog (htst i).path_referenceLog (htst i).path_anchor]
      rw [(htst i).workingAnchor_eq] at hu
      exact hq₃ (i + q₀) (by omega) u (by
        change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < u
        linarith) e he
    · exact fun e he => Or.inl (standardKind_clockFree (hThk e he))
    · exact
        { start := 0
          start_bound := fun i => by
            have hstrong : (tst i).geometry.commonStart ≤ max (tst i).path.start 0 := by
              rw [(htst i).geom_commonStart, (htst i).path_start]
              exact le_max_left _ _
            exact le_trans hstrong (max_le_max (le_max_left _ _) le_rfl)
          path_bound := fun i => by
            change (tst i).path.start ≤ max ((tst i).workingAnchor - (X.plan R).working.backstep) 0
            rw [(htst i).path_start, (htst i).workingAnchor_eq]
            exact le_trans (by linarith) (le_max_left _ _)
          polylogPower := UC.polylogPower
          polylog_bound := fun i => (htst i).geom_polylog
          bufferPower := max UC.bufferPower 6
          buffer_bound := fun i => (htst i).geom_buffer
          sideWeight := max (X.plan R).working.minimumSideWeight (AimedContours.dominanceWeight F)
          side_weight_bound := fun i => le_of_eq (htst i).geom_sideWeight
          epsilon := probeCeiling (X.plan R).working
          epsilon_positive := probeCeiling_pos (X.plan R).working
          epsilon_fixed := fun i j => (htst i).geom_epsilon j }
    · refine tendsto_atTop.2 fun M => ?_
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (X₀.anchors_diverge.eventually_ge_atTop M)
      refine eventually_atTop.2 ⟨N₀, fun q hq => ?_⟩
      change M ≤ (tst q).workingAnchor
      rw [(htst q).workingAnchor_eq, V.same_anchor]
      exact hN₀ (q + q₀) (by omega)
    · intro i j u hu
      change (tst i).geometry.commonStart < u at hu
      rw [(htst i).geom_commonStart] at hu
      have H := U.estimate (i + q₀) (UC.first_after.trans (hfirst i))
      have h1 := (H.first_bounds j u (by linarith)).1
      change (tst i).path.referenceLog j u ≤ 2 * deriv ((tst i).path.referenceLog j) u
      rw [(htst i).path_referenceLog]
      unfold FreePath.rate at h1
      linarith
  · -- Tendsto delta atTop (𝓝 0)
    refine squeeze_zero (fun q => (probeMemberRate_pos (X.plan R).working X₀ (q + q₀)).le)
      (fun q => ?_) hinv_zero
    set x : ℝ := ((q + q₀ : ℕ) : ℝ) + 1
    have hx1 : 1 ≤ x := by dsimp [x]; have := Nat.cast_nonneg (α := ℝ) (q + q₀); linarith
    have hx_le_sq : x ≤ x ^ 2 := by nlinarith
    exact (probeMemberRate_le_sq (X.plan R).working X₀ (q + q₀)).trans
      (div_le_div_of_nonneg_left hρ0.le (by positivity) hx_le_sq)
  · -- Tendsto (fun q => delta q * lead q) atTop (𝓝 0)
    refine squeeze_zero
      (fun q => mul_nonneg (probeMemberRate_pos (X.plan R).working X₀ (q + q₀)).le
        (Nat.cast_nonneg (q + q₀)))
      (fun q => ?_) hinv_zero
    set x : ℝ := ((q + q₀ : ℕ) : ℝ) + 1
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hlead_le : lead q ≤ x := by dsimp [lead, x]; linarith
    calc delta q * lead q
        ≤ (probeRate (X.plan R).working / x ^ 2) * x :=
          mul_le_mul (probeMemberRate_le_sq (X.plan R).working X₀ (q + q₀)) hlead_le
            (Nat.cast_nonneg _) (by positivity)
      _ = probeRate (X.plan R).working / x := by
          rw [sq]
          field_simp [hx_pos.ne']
  · -- Target hit at workingAnchor + lead q
    intro q
    have hcenter : (tst q).workingAnchor + lead q = probeCenter X₀ (q + q₀) := by
      change (tst q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
      rw [(htst q).workingAnchor_eq, V.same_anchor]
      rfl
    funext j
    change (tst q).input (((tst q).workingAnchor + lead q : ℝ) : ℂ) j = (T₀.point (σ q) j : ℂ)
    unfold PacketTest.input
    rw [hcenter, (htst q).ord_value, (htst q).path_freeLog, V.same_free]
    refine Fin.addCases ?_ ?_ j
    · intro j₀
      rw [Fin.append_left]
      unfold probeOrdinary
      rw [probeInterpolant_anchor]
    · intro l
      rw [Fin.append_right]
      let Q := σ₀ (q + q₀)
      have hhit : (X₀.path (q + q₀)).freeLog ((probeCenter X₀ (q + q₀) : ℝ) : ℂ) l =
          ((Real.log (T₀.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) :=
        hX₀_hit (q + q₀) l
      have hlog_eq : ((Real.log (T₀.flag.scale Q (F.freeNode l)) : ℝ) : ℂ) =
          (T₀.logarithm Q (F.freeNode l)).value := by
        apply Complex.ext
        · rw [Complex.ofReal_re, T₀.flag_scale Q (F.freeNode l), Real.log_exp]
        · rw [Complex.ofReal_im, T₀.logarithm_real Q (F.freeNode l)]
      have hflag := (X.core.flag_identity true T₀.firstBand (T₀.lift Q)
        (fun i => (T₀.point Q i : ℂ)) (T₀.logarithm Q) (T₀.background Q)).1 l
      rw [hhit, hlog_eq]
      exact hflag
  · -- Lift identity
    intro q
    rw [(htst q).ev_lift]
    show flagBandLift (tst q).path X.core.firstBand = T₀.lift (σ q)
    rw [T₀.lift_real]
    unfold flagBandLift
    rw [if_pos X.core.firstBand_zero, X.realLift_frame]
  · -- OrdinaryConstraint is preserved by the scalar exponential return.
    intro q z e
    have hMt := hM e
    change ∑ i, (M e i : ℂ) * ((t i : ℂ) - (b i : ℂ)) = 0 at hMt
    change ∑ i, (M e i : ℂ) * ((tst q).ordinary.value z i - (b i : ℂ)) = 0
    calc
      ∑ i, (M e i : ℂ) * ((tst q).ordinary.value z i - (b i : ℂ)) =
          Complex.exp (-(delta q : ℂ) *
            (z - (((tst q).workingAnchor + lead q : ℝ) : ℂ))) *
            ∑ i, (M e i : ℂ) * ((t i : ℂ) - (b i : ℂ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hformula q z i, Complex.ofReal_sub]
        ring
      _ = 0 := by rw [hMt]; simp
  · intro i
    refine ⟨hlog i, fun c => ⟨Hm,
      hHm_cov c (i + shift),
      fun sign j z hz e he => ?_⟩⟩
    have hre' : (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working / 2 < z.re := by
      have h1 := hz.1
      rw [(tst i).geometry.common_start sign j, (htst i).geom_commonStart] at h1
      unfold seedBackstep; linarith [(X.plan R).working.backstep_positive]
    change e.2 ≤ e.1.eval (tst i).path z.re
    rw [rateExpression_eval_eq_of_referenceLog (htst i).path_referenceLog (htst i).path_anchor]
    exact hMember (i + q₀) (by dsimp [q₀, shift]; omega) z.re (by
      change (V.path (i + q₀)).anchor - seedBackstep (X.plan R).working < z.re
      linarith) e he
  · refine ⟨σ, hσ, ?_⟩
    intro q
    funext j
    change T₀.point (σ q) (Fin.natAdd n j) = W.point (σ q) (Fin.natAdd n j)
    exact hT₀_free (σ q) j


/-- `suppliedFree_probeTestsAt` whose probe families also have the later-order chart controls from
common starts (`ChartFamilyStarts`).
Source: 02-flags.tex:338–407; 03-separation.tex:91–112,1146–1166,1211–1218,1288–1299,1335–1374. -/
theorem suppliedFree_probeTestsAt_starts (X : FrameDispersal E)
    (W : PacketRegimeWitness X.core) {p : ℕ} (M : Fin p → Fin n → ℝ)
    (R₀ : PacketRequest m n k b) (hR₀ : R₀.retainedJoins = ∅)
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (hKb : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    ∃ (room : Set (Space n)) (deltaBound : ℝ), IsOpen room ∧ b ∈ room ∧ 0 < deltaBound ∧
      ∀ t ∈ room, OrdinaryConstraint b M (fun j => (t j : ℂ)) → ∃ (R : PacketRequest m n k b)
        (I : ControlledPacketTests F b (X.plan R).working ℕ)
        (Ev : ∀ q, PacketEvaluation X.core (I.test q))
        (targets : PacketTargets X.core (X.plan R).working) (delta lead : ℕ → ℝ),
        R₀.GrowthExtension R ∧
        SuppliedFreeFamily X I Ev ∧
        (X.plan R).working.retainedJoins = ∅ ∧ (X.plan R).working.ordinary.larger ⊆ K ∧
        (fun j => (t j : ℂ)) ∈ (X.plan R).working.ordinary.smaller ∧
        (∀ q, 0 < delta q) ∧ Tendsto delta atTop (𝓝 0) ∧ (∀ q, delta q ≤ deltaBound) ∧
        (∀ q, 0 ≤ lead q) ∧ Tendsto lead atTop atTop ∧
        Tendsto (fun q => delta q * lead q) atTop (𝓝 0) ∧
        (∀ q, (I.test q).path.anchor = (I.test q).workingAnchor) ∧
        (∀ q j, targets.point q (Fin.castAdd k j) = t j) ∧
        (∀ q, (I.test q).input (((I.test q).workingAnchor + lead q : ℝ) : ℂ) =
          fun j => (targets.point q j : ℂ)) ∧
        (∀ q, (Ev q).lift true X.core.firstBand = targets.lift q) ∧
        (∀ q z j, (I.test q).ordinary.value z j =
          (b j : ℂ) + ((t j - b j : ℝ) : ℂ) *
            Complex.exp (-(delta q : ℂ) *
              (z - (((I.test q).workingAnchor + lead q : ℝ) : ℂ)))) ∧
        (∀ q z, OrdinaryConstraint b M ((I.test q).ordinary.value z)) ∧
        Hilbert16.PacketCalculus.TestsValueOffsetProfile I (fun _ => t)
          (fun q => (I.test q).workingAnchor + lead q) ∧
        ChartFamilyStarts E I.test ∧
        ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ q,
          (fun j => targets.point q (Fin.natAdd n j)) = fun j => W.point (index q) (Fin.natAdd n j) := by
  obtain ⟨room, deltaBound, hroom, hb, hdb, hprobe⟩ :=
    suppliedFree_probeTestsAt_starts_ready X W M R₀ hR₀ K hK hKb
  refine ⟨room, deltaBound, hroom, hb, hdb, fun t ht hM => ?_⟩
  obtain ⟨R, I, Ev, targets, delta, lead, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, _, h21⟩ := hprobe t ht hM
  exact ⟨R, I, Ev, targets, delta, lead, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, h21⟩

end Hilbert16.RawPackets.FrameDispersal
