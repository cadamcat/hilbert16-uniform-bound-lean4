import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.TerminalAtlas.ChartFramedRecipe.BackgroundTailCoordinates
/-! # A wide chart for every eligible extension

The added dependent rows and the retained backgrounds depend on ordinary
inputs only, so the producer may choose the chart whose free domain is all
positive inputs, whatever the domain of the chart that came with the extension.
Source: `02-flags.tex:25–49,94–130`, `04-calculus.tex:1107–1125`, `11-counting.tex:881–894`. -/
set_option autoImplicit false
noncomputable section
namespace Hilbert16.CleanRoom
open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalAtlas Hilbert16.EliminationCharts
variable {m n k : ℕ} {F : FlagSignature m k}

theorem wide_chart {O : OrdinaryFlag F n} (S : FlagSaturation O) (free : Fin k ↪o Fin S.freeCount)
    (same_free : ∀ i, S.oldNode (F.freeNode i) = S.signature.freeNode (free i)) (added : S.OrdinaryAddedBackgrounds)
    (β : Space n → Space m) {U₀ : Set (Space n)} (open₀ : IsOpen U₀) (mem₀ : O.ordinaryLimit ∈ U₀)
    (an : AnalyticOnNhd ℝ β U₀)
    (old : ∀ q, O.ordinary q ∈ U₀ → ∀ i, i ∉ range F.freeNode → O.sequence.background q i = β (O.ordinary q) i) :
    ∃ (N : ℕ) (D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit),
      D.freeDomain = {s | ∀ j, 0 < s j} ∧
      (∀ t i, D.background t (S.oldNode i) = β (fun j => t (S.retainedOrdinary j)) i) ∧
      D.flag.scale = (fun q => S.flag.sequence.scale (q + N)) ∧
      D.reference = (fun q => Fin.append (S.flag.ordinary (q + N))
        (fun j => S.flag.sequence.scale (q + N) (S.signature.freeNode j))) ∧
      ∀ i, i ∉ range S.oldNode → i ∉ range S.signature.freeNode → ∀ t ∈ D.ordinaryDomain, ∀ y ∈ S.flag.chart,
        (fun j => y (Fin.castAdd S.scaleCount j)) = t → S.flag.backgroundValue i y = D.background t i := by
  classical
  obtain ⟨U, openU, memU, rows⟩ := added
  choose! f fan feq using rows
  let π : Space S.ordinaryCount → Space n := fun t j => t (S.retainedOrdinary j)
  have πan : AnalyticOnNhd ℝ π univ := fun t _ =>
    (ContinuousLinearMap.pi fun j => (ContinuousLinearMap.proj (S.retainedOrdinary j) : Space S.ordinaryCount →L[ℝ] ℝ)).analyticAt t
  have πc : Continuous π := continuous_pi fun j => continuous_apply _
  have lim : π S.flag.ordinaryLimit = O.ordinaryLimit := by
    refine tendsto_nhds_unique ((πc.tendsto _).comp S.flag.ordinary_converges) ?_
    have e : (π ∘ S.flag.ordinary) = O.ordinary ∘ S.subsequence := funext fun q => funext fun i => S.retained_values q i
    rw [e]
    exact O.ordinary_converges.comp S.strictMono.tendsto_atTop
  let B : Space S.ordinaryCount → Space S.scaleCount := fun t i =>
    if h : ∃ a, S.oldNode a = i then β (π t) h.choose else if i ∈ range S.signature.freeNode then 0 else f i t
  have Bold : ∀ t a, B t (S.oldNode a) = β (π t) a := by
    intro t a
    have h : ∃ c, S.oldNode c = S.oldNode a := ⟨a, rfl⟩
    have e : h.choose = a := S.oldNode.injective h.choose_spec
    simp only [B, dite_eq_left h, e]
  have Bnew : ∀ t i, i ∉ range S.oldNode → i ∉ range S.signature.freeNode → B t i = f i t := by
    intro t i h₁ h₂
    have h : ¬ ∃ a, S.oldNode a = i := h₁
    simp only [B, dite_eq_right h, ite_eq_right h₂]
  let W := U ∩ π ⁻¹' U₀
  have openW : IsOpen W := openU.inter (open₀.preimage πc)
  have memW : S.flag.ordinaryLimit ∈ W := ⟨memU, by rw [mem_preimage, lim]; exact mem₀⟩
  have Ban : AnalyticOnNhd ℝ B W := by
    intro t ht
    refine analyticAt_pi_iff.mpr fun i => ?_
    by_cases h₁ : i ∈ range S.oldNode
    · obtain ⟨a, rfl⟩ := h₁
      exact (analyticAt_pi_iff.mp ((an _ ht.2).comp (πan t trivial)) a).congr (Eventually.of_forall fun t => (Bold t a).symm)
    · by_cases h₂ : i ∈ range S.signature.freeNode
      · have h : ¬ ∃ a, S.oldNode a = i := h₁
        simp only [B, dite_eq_right h, ite_eq_left h₂]
        exact analyticAt_const
      · exact (fan i h₁ h₂ t ht.1).congr (Eventually.of_forall fun t => (Bnew t i h₁ h₂).symm)
  obtain ⟨N, D, sub, dom, bg, scale, ref⟩ := dependentOrdinaryBackgroundTailCoordinates_exists S.flag.sequence S.saturated
    S.flag.ordinary S.flag.ordinary_converges W openW memW B Ban (fun q hq i hi => by
      by_cases h₁ : i ∈ range S.oldNode
      · obtain ⟨a, rfl⟩ := h₁
        have dep : a ∉ range F.freeNode := by
          rintro ⟨l, rfl⟩
          exact hi ⟨free l, (same_free l).symm⟩
        have e : π (S.flag.ordinary q) = O.ordinary (S.subsequence q) := funext fun i => S.retained_values q i
        rw [Bold, e, S.old_background q a dep]
        exact old _ (e ▸ hq.2) a dep
      · rw [Bnew _ i h₁ hi, S.flag.background_identity q i hi, feq i h₁ hi _ (S.flag.selected_inside q)]
        · simp only [Fin.append_left]
        · simpa only [Fin.append_left] using hq.1)
  refine ⟨N, D, dom, fun t i => by rw [bg, Bold], scale, ref, ?_⟩
  intro i h₁ h₂ t ht y hy e
  subst e
  rw [bg]
  exact (feq i h₁ h₂ y hy (sub ht).1).trans (Bnew _ i h₁ h₂).symm

variable {Tag : Type} {b : Space n} {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}

/-- The positive free room contains the unit slice of every extension. -/
theorem wide_slice (S : FlagSaturation (packetOrdinaryFlag P.core A)) (free : Fin k ↪o Fin S.freeCount) :
    Refinement.slice S free {s | ∀ j, 0 < s j} := by
  have far : ∀ᶠ q in atTop, ∀ j, 1 < S.flag.sequence.scale q (S.signature.freeNode j) :=
    eventually_all.mpr fun j => (S.flag.sequence.diverges _).eventually_gt_atTop 1
  refine far.mono fun q h => ?_
  intro ref x near _ j
  have close := (dist_le_pi_dist x ref j).trans_lt near
  rw [Real.dist_eq, abs_lt] at close
  have := h j
  change 1 < ref j at this
  linarith [close.1]
end Hilbert16.CleanRoom
#print axioms Hilbert16.CleanRoom.wide_chart
#print axioms Hilbert16.CleanRoom.wide_slice
