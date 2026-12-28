import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CutoffFactorControl
import Hilbert16.CleanRoom.Calculus.GraphCrossLoss
import Hilbert16.CleanRoom.Calculus.GraphEnteringLoss
import Hilbert16.CleanRoom.Calculus.GraphNumericalSourceEvents
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
/-! # Cross losses at cutoff sources between packets at different demands

At a cutoff source the loss factors of every other packet are read at points at or below the side of the source's band.
Only the cutoff clause of the scale control of the other packet is used, together with the own losses of the packet of
the source. The two packets may have different finite demands on one controlled family.
Source: `03-separation.tex:149–158,174–191`; `04-calculus.tex:407–415`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C C' : PacketCore Tag F n b}

section Control

variable {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (T.test i)} {B : DifferentiatedPacketBounds T E}

/-- The band control contains the cutoff control past the threshold of the bounds. -/
theorem GraphBandScaleDomination.cutoffControl (band : GraphBandScaleDomination T B) :
    CutoffFactorControl T B B.threshold := by
  obtain ⟨κ, c, hκ, hc, cutoff, -⟩ := band
  exact ⟨κ, c, hκ, hc, cutoff⟩

/-- The cross control of the chart frame contains the cutoff control past the threshold of the bounds. -/
theorem NumericalChartFrameCrossControl.cutoffControl (control : NumericalChartFrameCrossControl T B) :
    CutoffFactorControl T B B.threshold :=
  (GraphBandScaleDomination.of_full T control.2).cutoffControl

end Control

section Items

variable {Q : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b Q ι) {S S' : PacketRequest m n k b}
  {E : ∀ i, PacketEvaluation C ((A.withItems S).test i)} {E' : ∀ i, PacketEvaluation C' ((A.withItems S').test i)}

/-- **Losses at the cutoff sources of another packet.** The cutoff control of the bounds of one packet past one threshold
and the own losses of another packet on the same family, at other finite demands, give the factors of the first packet
at every cutoff source of the second one, past one common far threshold and at one constant.
Source: `03-separation.tex:149–158,174–191`; `04-calculus.tex:59–77,407–415`. -/
theorem cutoff_cross_loss_items (B : DifferentiatedPacketBounds (A.withItems S) E)
    (B' : DifferentiatedPacketBounds (A.withItems S') E') {H₀ : RateThreshold m}
    (scale : CutoffFactorControl (A.withItems S) B H₀) (own : NumericalSourceLossesOn E' B')
    (ε : ℝ) (positive : 0 < ε) :
    ∃ (K : ℝ) (H : RateThreshold m), 0 ≤ K ∧ CommonFar A H ∧
      ∀ c (G : RateThreshold m), K ≤ c → (∀ v ∈ H.comparisons, v ∈ G.comparisons) →
      (∀ i u, G.Ready (A.test i).path u → H₀.Ready (A.test i).path u) →
      (∀ v ∈ B'.threshold.comparisons, v ∈ G.comparisons) →
      ∀ src : PacketSourceIndex B'.toUniformPacketBounds, src.term.mechanism.joinIndex = none →
        ∀ z ∈ src.active, G.Ready (A.test src.member).path z.re →
          NumericalLossFactorsAt B.toUniformPacketBounds B.fixedSourceLossData ε c src.member src.sign src.band z
            (src.term.cost z) := by
  obtain ⟨κ, c₀, hκ, _, cutoffScale⟩ := scale
  have denom : 0 < κ + 1 := by linarith
  let δ := ε / (κ + 1)
  have δpos : 0 < δ := div_pos positive denom
  have rate : κ * δ ≤ ε := by
    dsimp [δ]
    rw [mul_div_assoc', div_le_iff₀ denom]
    nlinarith
  obtain ⟨K₁, H₁, far₁, source⟩ := numericalSourceLosses_event own δ δpos
  obtain ⟨K₂, H₂, far₂, entering⟩ := graphRateEnteringCosts_of_source B' own δ δpos
  let K₀ := max K₁ K₂
  refine ⟨max (κ * K₀ + c₀) 0, ⟨H₁.comparisons ++ H₂.comparisons⟩, le_max_right _ _,
    fun v mem => (List.mem_append.mp mem).elim (far₁ v) (far₂ v), ?_⟩
  intro c G large contains ready₀ baseline src cutoff z active ready
  have selfLoss := (source K₀ G (le_max_left _ _) (fun v h => contains v (List.mem_append_left _ h))).2 baseline
  have enterLoss := entering K₀ G (le_max_right _ _) (fun v h => contains v (List.mem_append_right _ h)) baseline
  have cost := src.term.cost_positive z (PacketSourceIndex.mem_room_of_mem_active active)
    (PacketSourceIndex.ready_of_mem_active active) (PacketSourceIndex.value_ne_zero_of_mem_active active)
  have factor := cutoffScale src.member src.sign src.band z (δ * src.term.cost z + K₀)
    (PacketSourceIndex.mem_belowSide_of_mem_active active) (ready₀ _ _ ready)
    (fun sign j l hj hz => selfLoss.cutoff_scale_loss src cutoff sign j l hj z active ready hz)
    (fun sign j hz fringe => enterLoss.1 src cutoff z active ready sign j hz fringe)
  have key : κ * (δ * src.term.cost z + K₀) + c₀ ≤ ε * src.term.cost z + c := by
    have affineLarge : κ * K₀ + c₀ ≤ c := (le_max_left _ _).trans large
    calc
      κ * (δ * src.term.cost z + K₀) + c₀ = (κ * δ) * src.term.cost z + (κ * K₀ + c₀) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right rate cost.le) affineLarge
  exact ⟨fun a b d e f g => (factor.1 a b d e f g).trans key,
    fun a b d e f g h i j => (factor.2.1 a b d e f g h i j).trans key,
    fun a b d => (factor.2.2.1 a b d).trans key,
    fun a b d e f => (factor.2.2.2 a b d e f).trans key⟩

end Items

namespace JointGrowth

section List

variable {u : ℕ} {W : ListRequest m n k u b} {ι : Type}
  {A : ControlledPacketTests F b W.controls ι} {L : Fin u → FrameAtom C}

/-- **Cross losses of a scalar with a list of cutoff members.** On a family with rate and gap comparisons, when every
member of an estimated list has only cutoff sources and the cutoff control past the list threshold, a scalar whose bounds
have only cutoff sources, rate and gap comparisons and the cross control has, past one threshold and at one constant, the
losses of each member at its sources and its own losses at the sources of each member.
Source: `03-separation.tex:174–191`; `04-calculus.tex:46–77,407–415`. -/
theorem OwnEstimates.crossLosses_of_cutoffs (B : OwnEstimates W A L)
    (control : ∀ e, CutoffFactorControl (A.withItems (W.items e)) (B.bounds e) B.threshold)
    (cutoffs : ∀ e (src : PacketSourceIndex (B.bounds e).toUniformPacketBounds), src.term.mechanism.joinIndex = none)
    (J : PacketRequest m n k b) {K : PacketCore Tag F n b} {E : ∀ i, PacketEvaluation K ((A.withItems J).test i)}
    (D : DifferentiatedPacketBounds (A.withItems J) E) (rates : CommonFar A A.threshold)
    (own : ∀ src : PacketSourceIndex D.toUniformPacketBounds, src.term.mechanism.joinIndex = none)
    (controlD : NumericalChartFrameCrossControl (A.withItems J) D) (ε : ℝ) (positive : 0 < ε) :
    ∃ (c : ℝ) (H : RateThreshold m), 0 ≤ c ∧ CommonFar A H ∧ ∀ e,
      (∀ src : PacketSourceIndex D.toUniformPacketBounds, CrossLossBetween (B.bounds e) D src
        ⟨(B.bounds e).threshold.comparisons ++ D.threshold.comparisons ++ H.comparisons⟩ ε c B.joinWeight) ∧
      ∀ src : PacketSourceIndex (B.bounds e).toUniformPacketBounds, CrossLossBetween D (B.bounds e) src
        ⟨D.threshold.comparisons ++ (B.bounds e).threshold.comparisons ++ H.comparisons⟩ ε c B.joinWeight := by
  have ownD : NumericalSourceLossesOn E D := numericalSourceLosses_of_rate_family E D rates
  choose Ka Ha _ fara eventa using fun e => cutoff_cross_loss_items A (B.bounds e) D (control e) ownD ε positive
  choose Kb Hb _ farb eventb using fun e =>
    cutoff_cross_loss_items A D (B.bounds e) (NumericalChartFrameCrossControl.cutoffControl controlD) (B.own_losses e)
      ε positive
  let c : ℝ := ∑ e, (|Ka e| + |Kb e|)
  have each (e : Fin u) : |Ka e| + |Kb e| ≤ c :=
    Finset.single_le_sum (f := fun e => |Ka e| + |Kb e|) (fun _ _ => by positivity) (Finset.mem_univ e)
  have leA (e : Fin u) : Ka e ≤ c := (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (each e))
  have leB (e : Fin u) : Kb e ≤ c := (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (each e))
  let rest : List (RateExpression m × ℝ) :=
    (List.finRange u).flatMap fun e => (Ha e).comparisons ++ (Hb e).comparisons
  let H : RateThreshold m := ⟨B.threshold.comparisons ++ rest⟩
  have inA (e : Fin u) {v : RateExpression m × ℝ} (held : v ∈ (Ha e).comparisons) : v ∈ H.comparisons :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, List.mem_append_left _ held⟩)
  have inB (e : Fin u) {v : RateExpression m × ℝ} (held : v ∈ (Hb e).comparisons) : v ∈ H.comparisons :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, List.mem_append_right _ held⟩)
  have common : CommonFar A H := by
    intro v held
    rcases List.mem_append.mp held with list | held
    · obtain ⟨t, heldT, same⟩ := B.threshold_expressions v list
      rw [same]
      exact rates t heldT
    · obtain ⟨e, -, held⟩ := List.mem_flatMap.mp held
      exact (List.mem_append.mp held).elim (fara e v) (farb e v)
  have listReady {G : List (RateExpression m × ℝ)} (i : ι) (x : ℝ)
      (ready : RateThreshold.Ready ⟨G ++ H.comparisons⟩ (A.test i).path x) : B.threshold.Ready (A.test i).path x :=
    fun v held => ready v (List.mem_append_right _ (List.mem_append_left _ held))
  refine ⟨c, H, Finset.sum_nonneg fun _ _ => by positivity, common, fun e => ⟨fun src => ⟨?_, ?_⟩, fun src => ⟨?_, ?_⟩⟩⟩
  · intro none z active ready
    exact eventa e c _ (leA e) (fun v held => List.mem_append_right _ (inA e held))
      (fun i x ready => listReady i x ready)
      (fun v held => List.mem_append_left _ (List.mem_append_right _ held)) src none z active ready
  · intro j joined
    exact absurd ((own src).symm.trans joined) (by simp)
  · intro none z active ready
    exact eventb e c _ (leB e) (fun v held => List.mem_append_right _ (inB e held))
      (fun i x ready v held => ready v (List.mem_append_left _ (List.mem_append_left _ held)))
      (fun v held => List.mem_append_left _ (List.mem_append_right _ held)) src none z active ready
  · intro j joined
    exact absurd ((cutoffs e src).symm.trans joined) (by simp)

end List

end JointGrowth

#print axioms GraphBandScaleDomination.cutoffControl
#print axioms NumericalChartFrameCrossControl.cutoffControl
#print axioms cutoff_cross_loss_items
#print axioms JointGrowth.OwnEstimates.crossLosses_of_cutoffs

end Hilbert16.CleanRoom
