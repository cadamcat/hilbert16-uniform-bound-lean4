import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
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
import Hilbert16.CleanRoom.Calculus.GraphNumericalSourceEvents
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.OrdinaryProducers.SectionBackgroundTransition
/-! # Numerical cross losses on a common graph family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C C' : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {test : PacketTest F n b R}

private theorem representative_eq_of_atlas_eq {g h : LiftedFunction Tag (n + k)}
    (same : g = h) (r : g.Representative) (s : h.Representative)
    (mark : g.tag r = h.tag s) {x : ComplexSpace (n + k)}
    (hr : x ∈ g.domain r) (hs : x ∈ h.domain s) :
    g.value r x = h.value s x := by
  subst h
  exact g.overlap r s mark ⟨hr, hs⟩

/-- On one test, the common graph logarithms at the same mark give the same ambient
normalization jets for every member, including at the join. Source: `04-calculus.tex:95–109,
337–354,416–429,1068–1087`. -/
theorem graph_normalization_jet_eq (E : PacketEvaluation C test) (E' : PacketEvaluation C' test)
    (logs : C.logarithm = C'.logarithm) {sign : Bool} (r : NormalizationRequest m)
    (mark : E.lift sign r.band = E'.lift sign r.band) {D D' : Set ℂ}
    (N : FormulaEvaluation E (Hilbert16.Blueprint.PacketFormula.normalization sign r.band r.exponent) D)
    (N' : FormulaEvaluation E' (Hilbert16.Blueprint.PacketFormula.normalization sign r.band r.exponent) D')
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ} (hz : z ∈ D) (hz' : z ∈ D') :
    N.jet word z = N'.jet word z := by
  obtain ⟨U, v, openU, memU, atoms, _, jet⟩ := N.local_formula z hz
  obtain ⟨U', v', openU', memU', atoms', _, jet'⟩ := N'.local_formula z hz'
  have local_eq :
      (Hilbert16.Blueprint.PacketFormula.normalization sign r.band r.exponent).eval v
        =ᶠ[𝓝 (test.input z)]
      (Hilbert16.Blueprint.PacketFormula.normalization sign r.band r.exponent).eval v' := by
    filter_upwards [openU.mem_nhds memU, openU'.mem_nhds memU'] with x hx hx'
    have atom_eq (i : Fin m) : v (.logarithm sign r.band i) x = v' (.logarithm sign r.band i) x := by
      obtain ⟨a, aMark, aDom, aEq⟩ := atoms (.logarithm sign r.band i)
        ((Hilbert16.OrdinaryProducers.mem_normalization_atoms _ _ _ _).2 ⟨i, rfl⟩)
      obtain ⟨a', aMark', aDom', aEq'⟩ := atoms' (.logarithm sign r.band i)
        ((Hilbert16.OrdinaryProducers.mem_normalization_atoms _ _ _ _).2 ⟨i, rfl⟩)
      have same := congrFun (congrFun (congrFun logs sign) r.band) i
      have tags : (C.logarithm sign r.band i).tag a = (C'.logarithm sign r.band i).tag a' :=
        aMark.trans ((E.logarithm_lift sign r.band i).trans
          (mark.trans ((E'.logarithm_lift sign r.band i).symm.trans aMark'.symm)))
      exact (aEq hx).trans ((representative_eq_of_atlas_eq same a a' tags (aDom hx) (aDom' hx')).trans
        (aEq' hx').symm)
    rw [Hilbert16.OrdinaryProducers.normalization_eval, Hilbert16.OrdinaryProducers.normalization_eval]
    exact congrArg Complex.exp (Finset.sum_congr rfl fun i _ =>
      congrArg (fun t => (r.exponent i : ℂ) * Complex.exp t) (atom_eq i))
  rw [jet word, jet' word]
  exact (complexIndependentJet_eventuallyEq local_eq word).eq_of_nhds

section Family

variable {ι : Type} (T : ControlledPacketTests F b R ι)
  {E : ∀ i, PacketEvaluation C (T.test i)} {E' : ∀ i, PacketEvaluation C' (T.test i)}

/-- A nonzero join source lies in the collar of that same selected join.
Source: `03-separation.tex:187–204`; `04-calculus.tex:416–429`. -/
theorem graph_source_join_collar {B : UniformPacketBounds T E'}
    (src : PacketSourceIndex B) {j : Fin m} (join : src.term.mechanism.joinIndex = some j)
    {z : ℂ} (hz : z ∈ src.active) : z ∈ ((T.test src.member).geometry.room src.sign j).collar := by
  have supported := src.term.support (PacketSourceIndex.value_ne_zero_of_mem_active hz)
  cases mechanism : src.term.mechanism with
  | cutoff => simp [mechanism, SourceMechanism.joinIndex] at join
  | join l earlier =>
    simp only [mechanism, SourceMechanism.joinIndex, Option.some.injEq] at join
    subst j
    simpa only [mechanism, SourceMechanism.region] using supported

/-- Scalar factor estimates at the regions where sources are active. A cutoff is
at or below its side and a join is on its own collar.
Source: `03-separation.tex:149–158,174–204`; `04-calculus.tex:407–429`. -/
def GraphBandScaleDomination (B : DifferentiatedPacketBounds T E) : Prop :=
  ∃ κ c : ℝ, 0 ≤ κ ∧ 0 ≤ c ∧
    (∀ i sign j z V, z ∈ ((T.test i).geometry.room sign j).belowSide →
      B.threshold.Ready (T.test i).path z.re →
      (∀ sign' (p l : Fin m), p ≤ l → z ∈ ((T.test i).geometry.room sign' p).domain →
        |(((T.test i).geometry.determination sign' p).scale l z).re| +
          logPlusNorm (((T.test i).geometry.determination sign' p).scale l z) ≤ V) →
      (∀ sign' p, z ∈ ((T.test i).geometry.room sign' p).belowSide →
        z ∉ ((T.test i).geometry.room sign' p).fringe → (T.test i).path.enteringExceptional p ≤ V) →
      NumericalLossFactorsAt B.toUniformPacketBounds B.fixedSourceLossData κ c i sign j z V) ∧
    (∀ i sign j z V, z ∈ ((T.test i).geometry.room sign j).collar →
      B.threshold.Ready (T.test i).path z.re →
      (∀ sign' (p l : Fin m), j < p → p ≤ l → z ∈ ((T.test i).geometry.room sign' p).domain →
        |(((T.test i).geometry.determination sign' p).scale l z).re| +
          logPlusNorm (((T.test i).geometry.determination sign' p).scale l z) ≤ V) →
      (∀ sign' p, j < p → z ∈ ((T.test i).geometry.room sign' p).belowSide →
        z ∉ ((T.test i).geometry.room sign' p).fringe → (T.test i).path.enteringExceptional p ≤ V) →
      JoinFactorsBoundedAt T E i j z (κ * V + c))

/-- Full-room scale control gives the active-region factor estimates. -/
theorem GraphBandScaleDomination.of_full {B : DifferentiatedPacketBounds T E}
    (full : NumericalChartFrameScaleDomination T B) : GraphBandScaleDomination T B := by
  obtain ⟨κ, c, κpos, cpos, cutoff, join⟩ := full
  exact ⟨κ, c, κpos, cpos, fun i sign j z V below => cutoff i sign j z V below.1,
    fun i _ j z V _ => join i j z V⟩

/-- The entering constants at one numerical threshold, on the same cutoff and join sources
as the differentiated packet. Source: `03-separation.tex:149–158,174–204`; `04-calculus.tex:407–429`. -/
def GraphEnteringCostsAt (B : DifferentiatedPacketBounds T E') (ε K : ℝ) (H : RateThreshold m) : Prop :=
  (∀ (src : PacketSourceIndex B.toUniformPacketBounds), src.term.mechanism.joinIndex = none →
    ∀ z ∈ src.active, H.Ready (T.test src.member).path z.re → ∀ sign j,
      z ∈ ((T.test src.member).geometry.room sign j).belowSide →
      z ∉ ((T.test src.member).geometry.room sign j).fringe →
      (T.test src.member).path.enteringExceptional j ≤ ε * src.term.cost z + K) ∧
  (∀ (src : PacketSourceIndex B.toUniformPacketBounds) j₀, src.term.mechanism.joinIndex = some j₀ →
    ∀ z ∈ src.active, H.Ready (T.test src.member).path z.re → ∀ sign j, j₀ < j →
      z ∈ ((T.test src.member).geometry.room sign j).belowSide →
      z ∉ ((T.test src.member).geometry.room sign j).fringe →
      (T.test src.member).path.enteringExceptional j ≤ ε * (T.test src.member).path.joinCost j₀ z.re + K)

private def graphLossEvent (allowed : RateThreshold m → Prop) (P : ℝ → RateThreshold m → Prop) : Prop :=
  ∃ (K : ℝ) (H : RateThreshold m), allowed H ∧
    ∀ c G, K ≤ c → (∀ v ∈ H.comparisons, v ∈ G.comparisons) → P c G

private theorem graph_cross_loss_event
    (B : DifferentiatedPacketBounds T E) (B' : DifferentiatedPacketBounds T E')
    (logs : C.logarithm = C'.logarithm) (marks : ∀ i sign j, (E i).lift sign j = (E' i).lift sign j)
    (scale : GraphBandScaleDomination T B) (allowed : RateThreshold m → Prop)
    (append_allowed : ∀ H₁ H₂, allowed H₁ → allowed H₂ → allowed ⟨H₁.comparisons ++ H₂.comparisons⟩)
    (own : ∀ δ : ℝ, 0 < δ → graphLossEvent allowed (fun K H =>
      (∀ e ∈ B'.threshold.comparisons, e ∈ H.comparisons) →
        NumericalSourceLossBounds T E' B'.toUniformPacketBounds B'.fixedSourceLossData δ K H))
    (enter : ∀ δ : ℝ, 0 < δ → graphLossEvent allowed (fun K H =>
      (∀ e ∈ B'.threshold.comparisons, e ∈ H.comparisons) → GraphEnteringCostsAt T B' δ K H)) :
    ∀ ε : ℝ, 0 < ε → graphLossEvent allowed (fun K H => 0 ≤ K ∧
      ((∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons) →
       (∀ e ∈ B'.threshold.comparisons, e ∈ H.comparisons) →
       ∀ src : PacketSourceIndex B'.toUniformPacketBounds,
         NumericalCrossLossAt B.toUniformPacketBounds B.fixedSourceLossData src H ε K B'.joinWeight)) := by
  obtain ⟨κ, c₀, hκ, _, cutoffScale, joinScale⟩ := scale
  intro ε positive
  have denom : 0 < κ + 1 := by linarith
  let δ := ε / (κ + 1)
  have δpos : 0 < δ := div_pos positive denom
  have δle : δ ≤ ε := by
    dsimp [δ]
    rw [div_le_iff₀ denom]
    nlinarith [mul_nonneg positive.le hκ]
  have rate : κ * δ ≤ ε := by
    dsimp [δ]
    rw [mul_div_assoc', div_le_iff₀ denom]
    nlinarith
  obtain ⟨K₁, H₁, named₁, source⟩ := own δ δpos
  obtain ⟨K₂, H₂, named₂, entering⟩ := enter δ δpos
  let K₀ := max K₁ K₂
  let K := max K₀ (max (κ * K₀ + c₀) 0)
  refine ⟨K, ⟨H₁.comparisons ++ H₂.comparisons⟩, append_allowed H₁ H₂ named₁ named₂, ?_⟩
  · intro c H large contains
    have baseLarge : K₀ ≤ c := (le_max_left _ _).trans large
    have affineLarge : κ * K₀ + c₀ ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans large)
    refine ⟨(le_max_right _ _).trans ((le_max_right _ _).trans large), fun left right src => ?_⟩
    have selfLoss := source K₀ H (le_max_left _ _)
      (fun e h => contains e (List.mem_append_left _ h))
    have enterLoss := entering K₀ H (le_max_right _ _)
      (fun e h => contains e (List.mem_append_right _ h))
    have selfLoss := selfLoss right
    have enterLoss := enterLoss right
    have affine (cost : ℝ) (nonnegative : 0 ≤ cost) :
        κ * (δ * cost + K₀) + c₀ ≤ ε * cost + c := by
      calc
        κ * (δ * cost + K₀) + c₀ = (κ * δ) * cost + (κ * K₀ + c₀) := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right rate nonnegative) affineLarge
    have identity sign (r : NormalizationRequest m) (hr : r ∈ R.normalizations)
        word {z : ℂ} (hz : z ∈ ((T.test src.member).geometry.room sign r.band).domain) :
        (B.normalization src.member sign r hr).jet word z =
          (B'.normalization src.member sign r hr).jet word z :=
      graph_normalization_jet_eq _ _ logs r (marks src.member sign r.band) _ _ word hz hz
    refine ⟨?_, ?_⟩
    · intro cutoff z active ready
      have boundReady : B.threshold.Ready (T.test src.member).path z.re := fun e he => ready e (left e he)
      have cost := src.term.cost_positive z (PacketSourceIndex.mem_room_of_mem_active active)
        (PacketSourceIndex.ready_of_mem_active active) (PacketSourceIndex.value_ne_zero_of_mem_active active)
      have factor := cutoffScale src.member src.sign src.band z (δ * src.term.cost z + K₀)
        (PacketSourceIndex.mem_belowSide_of_mem_active active) boundReady
        (fun sign j l hj hz => selfLoss.cutoff_scale_loss src cutoff sign j l hj z active ready hz)
        (fun sign j hz fringe => enterLoss.1 src cutoff z active ready sign j hz fringe)
      have key := affine _ cost.le
      exact ⟨fun a b d e f g => (factor.1 a b d e f g).trans key,
        fun a b d e f g h i j => (factor.2.1 a b d e f g h i j).trans key,
        fun a b d => (factor.2.2.1 a b d).trans key,
        fun a b d e f => (factor.2.2.2 a b d e f).trans key⟩
    · intro j join z active ready
      have collar := graph_source_join_collar T src join active
      have cost : 0 ≤ (T.test src.member).path.joinCost j z.re :=
        div_nonneg (Real.exp_pos _).le ((T.test src.member).geometry.rates_positive src.sign j z.re collar.1.1).le
      have boundReady : B.threshold.Ready (T.test src.member).path z.re := fun e he => ready e (left e he)
      have selfScale := (selfLoss.join_factor_loss src j join z active ready).2.2.2
      have factor := joinScale src.member src.sign j z (δ * (T.test src.member).path.joinCost j z.re + K₀)
        collar boundReady selfScale (fun sign l later hz fringe => enterLoss.2 src j join z active ready sign l later hz fringe)
      have key := affine _ cost
      have grow := add_le_add (mul_le_mul_of_nonneg_right δle cost) baseLarge
      refine ⟨?_, ?_, factor.mono key⟩
      · intro r hr band word hw collar
        have room : z ∈ ((T.test src.member).geometry.room src.sign r.band).domain := by
          rw [band]
          exact collar.1
        rw [identity _ r hr word room]
        exact (selfLoss.join_normalization_loss src j join r hr band word hw z active ready collar).trans (by linarith)
      · intro r hr later word hw room
        rw [identity _ r hr word room]
        exact (selfLoss.later_join_normalization_loss src j join r hr later word hw z active ready room).trans grow

/-- Scalar factor and entering control give all ordered cross-source losses on one
family with common graph logarithms. Current join normalizations use the weight of the
source supplier. Source: `03-separation.tex:174–204`; `04-calculus.tex:407–429,1068–1087`. -/
theorem graph_cross_loss_of_band (B : DifferentiatedPacketBounds T E) (B' : DifferentiatedPacketBounds T E')
    (logs : C.logarithm = C'.logarithm) (marks : ∀ i sign j, (E i).lift sign j = (E' i).lift sign j)
    (scale : GraphBandScaleDomination T B)
    (enter : NumericalChartFrameEnteringCosts T B') :
    FixedCrossLossEvent B.toUniformPacketBounds B.fixedSourceLossData
      B'.toUniformPacketBounds B'.joinWeight := by
  let allowed (H : RateThreshold m) := ∀ v ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, v.1 = t.1
  apply graph_cross_loss_event T B B' logs marks scale allowed
  · intro H₁ H₂ first second e mem
    exact (List.mem_append.mp mem).elim (first e) (second e)
  · intro ε positive
    obtain ⟨K, H, named, event⟩ := B'.sourceLossEvent ε positive
    exact ⟨K, H, named, fun c G larger extra => (event c G larger extra).2⟩
  · intro ε positive
    obtain ⟨K, H, named, event⟩ := enter ε positive
    exact ⟨K, H, named, fun c G larger extra => (event c G larger extra).2⟩

/-- Full-room control also supplies the numerical cross loss. -/
theorem graph_cross_loss (B : DifferentiatedPacketBounds T E) (B' : DifferentiatedPacketBounds T E')
    (logs : C.logarithm = C'.logarithm) (marks : ∀ i sign j, (E i).lift sign j = (E' i).lift sign j)
    (scale : NumericalChartFrameScaleDomination T B)
    (enter : NumericalChartFrameEnteringCosts T B') :
    FixedCrossLossEvent B.toUniformPacketBounds B.fixedSourceLossData
      B'.toUniformPacketBounds B'.joinWeight :=
  graph_cross_loss_of_band T B B' logs marks (GraphBandScaleDomination.of_full T scale) enter

/-- When the entering and self-source estimates use additional rate and gap comparisons,
the cross loss uses only those comparisons beyond the two original baselines.
Source: `04-calculus.tex:59–77,115–122,407–429,1068–1087`. -/
def GraphRateEnteringCosts (B : DifferentiatedPacketBounds T E') : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (K : ℝ) (H : RateThreshold m), CommonFar T H ∧
    ∀ c G, K ≤ c → (∀ v ∈ H.comparisons, v ∈ G.comparisons) →
    (∀ v ∈ B.threshold.comparisons, v ∈ G.comparisons) → GraphEnteringCostsAt T B δ c G

/-- Reuse the two baselines and the rate-and-gap tails for the cross loss.
Source: `04-calculus.tex:59–77,115–122,407–429,1068–1087`. -/
theorem graph_cross_loss_at_rates (B : DifferentiatedPacketBounds T E) (B' : DifferentiatedPacketBounds T E')
    (logs : C.logarithm = C'.logarithm) (marks : ∀ i sign j, (E i).lift sign j = (E' i).lift sign j)
    (scale : GraphBandScaleDomination T B) (own : NumericalSourceLossesOn E' B')
    (enter : GraphRateEnteringCosts T B')
    (ε : ℝ) (positive : 0 < ε) :
    ∃ (K : ℝ) (H : RateThreshold m), CommonFar T H ∧
      ∀ c G, K ≤ c → (∀ v ∈ H.comparisons, v ∈ G.comparisons) → 0 ≤ c ∧
      ((∀ v ∈ B.threshold.comparisons, v ∈ G.comparisons) →
       (∀ v ∈ B'.threshold.comparisons, v ∈ G.comparisons) →
       ∀ src : PacketSourceIndex B'.toUniformPacketBounds,
         NumericalCrossLossAt B.toUniformPacketBounds B.fixedSourceLossData src G ε c B'.joinWeight) := by
  apply graph_cross_loss_event T B B' logs marks scale (CommonFar T) ?_ ?_ enter ε positive
  · intro H₁ H₂ first second e mem
    exact (List.mem_append.mp mem).elim (first e) (second e)
  · intro loss pos
    obtain ⟨K, H, far, event⟩ := numericalSourceLosses_event own loss pos
    exact ⟨K, H, far, fun c G larger extra => (event c G larger extra).2⟩

end Family

#print axioms graph_normalization_jet_eq
#print axioms graph_cross_loss
#print axioms graph_cross_loss_of_band
#print axioms graph_source_join_collar
#print axioms GraphRateEnteringCosts
#print axioms graph_cross_loss_at_rates

end Hilbert16.CleanRoom
