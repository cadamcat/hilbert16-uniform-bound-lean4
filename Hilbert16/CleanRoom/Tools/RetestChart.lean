import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Tools.WideChart
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.Pending.FlagChartExtensionExists
import Hilbert16.OneRateLayers.Pending.FlagRealDomainChart
import Hilbert16.OneRateLayers.Pending.FlagReferenceCovered
import Hilbert16.TerminalAtlas.InitialChartCore
/-! # The real chart and its initial frame on a saturated extension

The chart uses the old analytic backgrounds and the given added rows,
with the positive free orthant. The constant core fixes the complex
chart frame before the calculation of the extended scalar.
Source: `02-flags.tex:94–130`, `04-calculus.tex:1107–1136`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers Hilbert16.TerminalAtlas

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b}

open Refinement

/-- The extension preserves the old ordinary limit and projects each
reference exactly to the prescribed source anchor.
Source: `02-flags.tex:94–130`. -/
theorem retest_chart_projection
    (S : FlagSaturation (packetOrdinaryFlag P.core A)) (free : Fin k ↪o Fin S.freeCount)
    (eligible : FloorPlan.eligible S free) :
    ordinary S S.flag.ordinaryLimit = b ∧
      ∀ q, project S free (point S q) = A.point (S.subsequence q) := by
  constructor
  · have h : (fun q => ordinary S (S.flag.ordinary q)) =
        (fun q j => A.point (S.subsequence q) (Fin.castAdd k j)) :=
      funext fun q => funext fun j => S.retained_values q j
    apply tendsto_nhds_unique
      (((ordinary S).continuous.tendsto _).comp S.flag.ordinary_converges)
    change Tendsto (fun q => ordinary S (S.flag.ordinary q)) atTop (𝓝 b)
    rw [h]
    exact A.ordinary_converges.comp S.strictMono.tendsto_atTop
  · intro q
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [project, point, Fin.append_left]
      exact S.retained_values q i
    · simp only [project, point, Fin.append_right]
      rw [← eligible.1 i, S.old_scale]
      change A.flag.scale (S.subsequence q) (F.freeNode i) = _
      rw [A.flag_scale]
      exact packet_real_free_scale P.core (A.admissible _) i

/-- Pull back the original chart backgrounds and choose a holomorphic
extension. Its constant core has the complete initial chart frame and
contains a unit slice along the prescribed tail.
Source: `02-flags.tex:94–130`, `04-calculus.tex:1107–1136`. -/
theorem retest_wide_chart
    (identity : FieldFlagIdentity P C)
    (S : FlagSaturation (packetOrdinaryFlag P.core A)) (free : Fin k ↪o Fin S.freeCount)
    (eligible : FloorPlan.eligible S free) :
    ∃ (D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit)
      (E : FlagChartExtension D)
      (K : PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit)
      (N M : ℕ) (B : PacketRegimeWitness K),
      (∃ hm, K = initialChartCore D hm E D.freeDomain D.free_open Subset.rfl) ∧
      RootFrame D K ∧ K.realDomain ⊆ D.domain ∧
      (∀ x ∈ K.realDomain, K.realScaleFunction x = D.scale x ∧
        K.realBackgroundFunction x = D.background (packetOrdinaryInput x)) ∧
      D.freeDomain = {s | ∀ j, 0 < s j} ∧ K.freeDomain = D.freeDomain ∧
      (∀ t i, D.background t (S.oldNode i) = C.background (ordinary S t) i) ∧
      (∀ i, i ∉ range S.oldNode → i ∉ range S.signature.freeNode →
        ∀ t ∈ D.ordinaryDomain, ∀ y ∈ S.flag.chart,
          (fun j => y (Fin.castAdd S.scaleCount j)) = t → S.flag.backgroundValue i y = D.background t i) ∧
      (∀ q, D.reference q = point S (q + N)) ∧
      (∀ q, D.flag.scale q = S.flag.sequence.scale (q + N)) ∧
      (∀ q, B.point q = D.reference (q + M)) ∧
      (∀ q, B.point q = point S (q + M + N)) ∧
      (∀ q, B.flag.scale q = S.flag.sequence.scale (q + M + N)) ∧
      (∀ q, project S free (B.point q) = A.point (S.subsequence (q + M + N))) ∧
      slice S free K.freeDomain := by
  classical
  obtain ⟨N₀,D,freeD,oldBg,scale,ref,newBg⟩ :=
    wide_chart S free eligible.1 eligible.2.1 C.background C.ordinary_open
      C.ordinary_contains C.background_analytic (fun q _ i _ => by
        change A.flag.background q i = C.background (packetOrdinaryInput (A.point q)) i
        rw [A.flag_background q i]
        exact congrArg Complex.re (identity.backgrounds _ (A.admissible q) i))
  obtain ⟨E⟩ := nonempty_flagChartExtension D
  have hm : 0 < S.scaleCount := Fin.pos_iff_nonempty.mpr ⟨S.oldNode P.core.firstBand⟩
  let K := initialChartCore D hm E D.freeDomain D.free_open Subset.rfl
  have frame : RootFrame D K := ⟨rfl,E,flagChartRegular E,HEq.rfl,HEq.rfl,fun _ _ => HEq.rfl⟩
  obtain ⟨M,far⟩ := eventually_atTop.mp (flagReference_covered E
    (Eventually.of_forall D.reference_free))
  have covered (q : ℕ) : D.reference (q + M) ∈ K.realDomain := far _ (by omega)
  let B : PacketRegimeWitness K :=
    { point := fun q => D.reference (q + M)
      admissible := covered
      ordinary_converges := D.ordinary_limit.comp (tendsto_add_atTop_nat M)
      flag := D.flag.tail M
      flag_saturated := D.flag_saturated.tail M
      flag_scale := fun q i =>
        (congrFun (D.reference_scale (q + M)) i).trans (K.realScale_identity _ (covered q) i)
      flag_background := fun q i =>
        (congrFun (D.reference_background (q + M)) i).trans
          (congrArg Complex.re (K.realBackground_identity _ (covered q) i)).symm }
  have references (q : ℕ) : D.reference q = point S (q + N₀) := congrFun ref q
  have flagScales (q : ℕ) : D.flag.scale q = S.flag.sequence.scale (q + N₀) := congrFun scale q
  have points (q : ℕ) : B.point q = point S (q + M + N₀) := references (q + M)
  refine ⟨D,E,K,N₀,M,B,⟨hm,rfl⟩,frame,flagRealDomain_subset E Subset.rfl,fun _ _ => ⟨rfl,rfl⟩,
    freeD,rfl,oldBg,newBg,references,flagScales,fun _ => rfl,points,fun q => flagScales (q + M),
    fun q => ?_,?_⟩
  · rw [points]
    exact (retest_chart_projection S free eligible).2 _
  · change slice S free D.freeDomain
    rw [freeD]
    exact wide_slice S free

#print axioms retest_chart_projection
#print axioms retest_wide_chart

end Hilbert16.CleanRoom
