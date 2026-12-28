import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableRawLeaf
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableTerminalCoefficient
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableTerminalLeafBall
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableLeafBridge
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixRaw
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixSmooth
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.FormalArray
/-! # Requested jets of the terminal raws of a stable jet -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- The ordinary part of a complex independent point, as a continuous linear map. -/
private def terminalOrdinaryPartCLM (n k : ℕ) : ComplexSpace (n + k) →L[ℂ] ComplexSpace n :=
  ContinuousLinearMap.pi fun j : Fin n =>
    (ContinuousLinearMap.proj (Fin.castAdd k j) : ComplexSpace (n + k) →L[ℂ] ℂ)

/-- The ordinary part is 1-Lipschitz for the maximum norm. -/
private lemma dist_complexOrdinaryPart_le {n k : ℕ} (x y : ComplexSpace (n + k)) :
    dist (complexOrdinaryPart y) (complexOrdinaryPart x) ≤ dist y x :=
  (dist_pi_le_iff dist_nonneg).2 fun j => dist_le_pi_dist y x (Fin.castAdd k j)

/-- The ordinary part is analytic everywhere. -/
private lemma analyticOnNhd_terminal_ordinaryPart (n k : ℕ) (s : Set (ComplexSpace (n + k))) :
    AnalyticOnNhd ℂ (fun y : ComplexSpace (n + k) => complexOrdinaryPart y) s :=
  fun y _ => (terminalOrdinaryPartCLM n k).analyticAt y

/-- Cauchy bound for the independent jets of a function bounded on a ball, with the radius
split as `rad / (2 (len + 1))` per derivative order. -/
private lemma terminal_jet_bound_of_ball {d : ℕ} {g : ComplexSpace d → ℂ} {x : ComplexSpace d}
    {rad M : ℝ} (hrad : 0 < rad) (hana : AnalyticOnNhd ℂ g (Metric.ball x rad))
    (hbnd : ∀ y ∈ Metric.ball x rad, ‖g y‖ ≤ M) (wd : List (ComplexDerivativeSlot d)) :
    ‖complexIndependentJet wd g x‖ ≤
      |M / (rad / (2 * ((wd.length : ℝ) + 1))) ^ wd.length| := by
  have hL : (0 : ℝ) ≤ (wd.length : ℝ) := Nat.cast_nonneg _
  have hδ : 0 < rad / (2 * ((wd.length : ℝ) + 1)) := div_pos hrad (by positivity)
  have hq : (wd.length : ℝ) / (2 * ((wd.length : ℝ) + 1)) < 1 :=
    (div_lt_one (by positivity)).2 (by linarith)
  have hlt : (wd.length : ℝ) * (rad / (2 * ((wd.length : ℝ) + 1))) < rad := by
    have e : (wd.length : ℝ) * (rad / (2 * ((wd.length : ℝ) + 1))) =
        rad * ((wd.length : ℝ) / (2 * ((wd.length : ℝ) + 1))) := by ring
    rw [e]
    exact mul_lt_of_lt_one_right hrad hq
  have hy : x ∈ Metric.ball x (rad - (wd.length : ℝ) * (rad / (2 * ((wd.length : ℝ) + 1)))) := by
    rw [Metric.mem_ball, dist_self]
    linarith
  exact (ExactZeroCharts.complexIndependentJet_bound_of_ball hana hbnd wd hδ hy).trans
    (le_abs_self _)

/-- Independent jets of functions that agree near a point agree near that point. -/
private lemma terminal_complexIndependentJet_eventuallyEq {d : ℕ} {f g : ComplexSpace d → ℂ}
    {x : ComplexSpace d} (h : f =ᶠ[nhds x] g) (wd : List (ComplexDerivativeSlot d)) :
    complexIndependentJet wd f =ᶠ[nhds x] complexIndependentJet wd g := by
  induction wd with
  | nil => exact h
  | cons slot rest ih =>
    obtain ⟨j, im⟩ := slot
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    simp only [complexIndependentJet, hy]

/- Proof sketch ([critical]; assembly). `J := stableJet X C hC A word`, `W₀ :=` the working request of
`buildInitialSourcePlan (stableCore X C hC A word) R`, so `stableRequestPlan X C hC A word R = fitPlanRoom …
(stablePlanRoom X C hC A word W₀) …` (Stable/Dispersal/StablePlan.lean): its working labels and derivatives are `W₀`'s and its larger
room lies in `stablePlanRoom X C hC A word W₀` (`fitPlanRoom_inside`). The terminal labels of `W₀.labels` and the
words of `W₀.derivatives` are finitely many; let `Nw` bound the word lengths.
Fix a terminal `(sign, α)`, `e := α.terminalExponent h`, `r₀ M` from `stableLeafValue_ball_bound X C word A e`.
The raw (`stableRaw`, Stable/Dispersal/StableRawLabels.lean; `α.1 ≠ 0` as `0 < m`, `stableMap_nodes_pos`): if `labelAbsent`, the zero
lifted function (every jet `0`); otherwise `ordinaryCoefficientLift c` with `c := J.coefficient sign e` (the same
`flagCoefficient` of the same germ, `leafExponent α h = α.terminalExponent h`), value `fun x => c.value
(complexOrdinaryPart x)`. Let `V := {x | complexOrdinaryPart x ∈ stablePlanRoom X C hC A word W₀}`, open
(`isOpen_stablePlanRoom`, continuity of `complexOrdinaryPart`). On `V`, `c.value ∘ complexOrdinaryPart =
stableLeafValue X C word A e ∘ complexOrdinaryPart` (`stableCoefficient_eq_leafValue`), so their jets agree at `x ∈ V`
(`Filter.EventuallyEq.fderiv_eq`, induction on the word). `stableLeafValue X C word A e ∘ complexOrdinaryPart` is
analytic and bounded by `M` on `ball x r₀` (`complexOrdinaryPart` is a 1-Lipschitz linear projection,
`complexOrdinaryPart x ∈ stableBoxRoom B (stableChartData A)` as `stablePlanRoom ⊆ stableBoxRoom`), so
`complexIndependentJet_bound_of_ball` (ExactZeroCharts/ComplexJetCauchy.lean) with `δ := r₀ / (2 (Nw + 1))` gives
`‖jet‖ ≤ M / δ ^ wd.length ≤ max 1 M · max 1 δ⁻¹ ^ Nw`. Take `Kt` the maximum over the finitely many terminal labels.
Source: `07-regular.tex:478–509`; `08-mixed.tex:1240–1246`; `03-separation.tex:91–112`; `04-calculus.tex:90–158`. -/
/-- **Terminal raw jets of a stable jet**: for every request there is one bound for every requested jet of
every requested terminal raw at every point of its domain whose ordinary part lies in the larger ordinary
room of the plan's working request.
Source: `07-regular.tex:478–509`; `08-mixed.tex:1240–1246`; `04-calculus.tex:90–158`. -/
theorem stable_terminal_requestedRawJet_bound (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R : PacketRequest m n k b) :
    ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ sign (α : PacketLabel m), α.1 = Fin.last m →
      (stableRequestPlan X C hC A word R).working.RequestedMainLabel sign α →
      ∀ wd ∈ (stableRequestPlan X C hC A word R).working.derivatives,
      ∀ (r : ((stableJet X C hC A word).raw sign α).Representative) (x : ComplexSpace (n + k)),
        x ∈ ((stableJet X C hC A word).raw sign α).domain r →
        complexOrdinaryPart x ∈ (stableRequestPlan X C hC A word R).working.ordinary.larger →
        ‖complexIndependentJet wd (((stableJet X C hC A word).raw sign α).value r) x‖ ≤ Kt := by
  have hball := fun (α : PacketLabel m) (h : α.1 = Fin.last m) =>
    stableLeafValue_ball_bound X C word A (α.terminalExponent h)
  choose! rad bnd hh using hball
  refine ⟨∑ p ∈ requestedMainLabels (stableRequestPlan X C hC A word R).working,
      ∑ wd ∈ (stableRequestPlan X C hC A word R).working.derivatives,
        |bnd p.2 / (rad p.2 / (2 * ((wd.length : ℝ) + 1))) ^ wd.length|,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro sign α hα hlab wd hwd r x hx hxl
  obtain ⟨j, ν⟩ := α
  obtain rfl : j = Fin.last m := hα
  have hm : 0 < m := stableMap_nodes_pos A
  set W₀ := (buildInitialSourcePlan (stableCore X C hC A word) R).toPlannedPacketRequest.working
    with hW₀
  have hlab₀ : W₀.RequestedMainLabel sign (⟨Fin.last m, ν⟩ : PacketLabel m) := hlab
  have hsub : (stableRequestPlan X C hC A word R).working.ordinary.larger ⊆
      stablePlanRoom X C hC A word W₀ :=
    fitPlanRoom_inside _ _ _ _
  have hroom : complexOrdinaryPart x ∈ stablePlanRoom X C hC A word W₀ := hsub hxl
  have hbox : complexOrdinaryPart x ∈ stableBoxRoom B (stableChartData A) := hroom.1
  have hcont : Continuous (fun y : ComplexSpace (n + k) => complexOrdinaryPart y) :=
    continuous_pi fun j => continuous_apply (Fin.castAdd k j)
  have hraw : ∀ (r' : ((stableJet X C hC A word).raw sign ⟨Fin.last m, ν⟩).Representative)
      (y : ComplexSpace (n + k)),
      y ∈ ((stableJet X C hC A word).raw sign ⟨Fin.last m, ν⟩).domain r' →
      ((stableJet X C hC A word).raw sign ⟨Fin.last m, ν⟩).value r' y =
        ((stableJet X C hC A word).coefficient sign ν).value (complexOrdinaryPart y) :=
    fun r' y hy => stableRaw_leaf_value hm Φ (stableChartData A) word (stableTree X C A word)
      (stablePrefixRaw X C hC A word (stableChartExtension A) (stableChartData A)
        (stablePrefixSmooth_chartData X C word A)) sign ν r' y hy
  have hcoef : ∀ w ∈ stablePlanRoom X C hC A word W₀,
      ((stableJet X C hC A word).coefficient sign ν).value w =
        stableLeafValue X C word A ν w :=
    fun w hw => (stableRequestedCoefficient_eq_leafValue X C hC A word W₀ sign
      ⟨Fin.last m, ν⟩ rfl hlab₀ hw).2
  have hU : IsOpen ({y : ComplexSpace (n + k) | complexOrdinaryPart y ∈
      stablePlanRoom X C hC A word W₀} ∩
      ((stableJet X C hC A word).raw sign ⟨Fin.last m, ν⟩).domain r) :=
    ((isOpen_stablePlanRoom X C hC A word W₀).preimage hcont).inter
      (((stableJet X C hC A word).raw sign ⟨Fin.last m, ν⟩).domain_open r)
  have hev : (fun y => ((stableJet X C hC A word).raw sign ⟨Fin.last m, ν⟩).value r y) =ᶠ[nhds x]
      (fun y => stableLeafValue X C word A ν (complexOrdinaryPart y)) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds ⟨hroom, hx⟩) fun y hy =>
      (hraw r y hy.2).trans (hcoef (complexOrdinaryPart y) hy.1)
  have hjetEq : complexIndependentJet wd
      (((stableJet X C hC A word).raw sign ⟨Fin.last m, ν⟩).value r) x =
      complexIndependentJet wd (fun y => stableLeafValue X C word A ν (complexOrdinaryPart y)) x :=
    (terminal_complexIndependentJet_eventuallyEq hev wd).eq_of_nhds
  have hmaps : Set.MapsTo (fun y : ComplexSpace (n + k) => complexOrdinaryPart y)
      (Metric.ball x (rad ⟨Fin.last m, ν⟩))
      (Metric.ball (complexOrdinaryPart x) (rad ⟨Fin.last m, ν⟩)) :=
    fun y hy => Metric.mem_ball.2 ((dist_complexOrdinaryPart_le x y).trans_lt (Metric.mem_ball.1 hy))
  obtain ⟨hr0, _, hH⟩ := hh ⟨Fin.last m, ν⟩ rfl
  obtain ⟨hana, hbd⟩ := hH (complexOrdinaryPart x) hbox
  have hcomp : AnalyticOnNhd ℂ
      (fun y : ComplexSpace (n + k) => stableLeafValue X C word A ν (complexOrdinaryPart y))
      (Metric.ball x (rad ⟨Fin.last m, ν⟩)) :=
    AnalyticOnNhd.comp (g := fun w : ComplexSpace n => stableLeafValue X C word A ν w)
      (f := fun y : ComplexSpace (n + k) => complexOrdinaryPart y)
      (t := Metric.ball (complexOrdinaryPart x) (rad ⟨Fin.last m, ν⟩)) hana
      (analyticOnNhd_terminal_ordinaryPart n k _) hmaps
  have hjet := terminal_jet_bound_of_ball hr0 hcomp (fun y hy => hbd _ (hmaps hy)) wd
  have h1 := Finset.single_le_sum (f := fun wd' : List (ComplexDerivativeSlot (n + k)) =>
      |bnd ⟨Fin.last m, ν⟩ / (rad ⟨Fin.last m, ν⟩ / (2 * ((wd'.length : ℝ) + 1))) ^ wd'.length|)
    (fun _ _ => abs_nonneg _) hwd
  have h2 := Finset.single_le_sum (f := fun p : Bool × PacketLabel m =>
      ∑ wd' ∈ (stableRequestPlan X C hC A word R).working.derivatives,
        |bnd p.2 / (rad p.2 / (2 * ((wd'.length : ℝ) + 1))) ^ wd'.length|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_requestedMainLabels.mpr hlab)
  rw [hjetEq]
  exact hjet.trans (h1.trans h2)

/-- The terminal jet bound for explicitly listed labels. -/
theorem stable_terminal_rawJet_bound (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R : PacketRequest m n k b) :
    ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ sign (α : PacketLabel m), α.1 = Fin.last m →
      (sign, α) ∈ (stableRequestPlan X C hC A word R).working.labels →
      ∀ wd ∈ (stableRequestPlan X C hC A word R).working.derivatives,
      ∀ (r : ((stableJet X C hC A word).raw sign α).Representative) (x : ComplexSpace (n + k)),
        x ∈ ((stableJet X C hC A word).raw sign α).domain r →
        complexOrdinaryPart x ∈ (stableRequestPlan X C hC A word R).working.ordinary.larger →
        ‖complexIndependentJet wd (((stableJet X C hC A word).raw sign α).value r) x‖ ≤ Kt := by
  obtain ⟨K, nonnegative, bounded⟩ := stable_terminal_requestedRawJet_bound X C hC A word R
  exact ⟨K, nonnegative, fun sign α terminal listed => bounded sign α terminal (Or.inl listed)⟩

end Hilbert16.OneRateLayers
