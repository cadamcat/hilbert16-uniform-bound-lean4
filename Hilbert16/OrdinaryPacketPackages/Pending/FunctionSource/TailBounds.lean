import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.FramePolynomial.RequestBoundsRestriction
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.BoundsTransport
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Overlay
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.TailEvaluation
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.TailSafeColumn
/-! # Uniform background-tail bounds retained by an ordinary function -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The overlay preserves the path, the backstep and the owner regions.
A requested point on it is therefore a requested point for the original
tail, once the new comparisons imply the original ones.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109. -/
private theorem tailRegion {R O : PacketRequest m n k b}
    (h : (R.overlay O).Refines O) {T : PacketTest F n b O}
    {H H' : RateThreshold m} (ready : ∀ v, H'.Ready T.path v → H.Ready T.path v)
    {sign : Bool} {j : Fin m} {α : Space j.val} :
    (T.weaken h).mainRegion (R.overlay O) H' sign j α ⊆ T.mainRegion O H sign j α := by
  intro z hz
  exact ⟨⟨T.ownerRegion_weaken_subset h sign j .band hz.1.1, hz.1.2.1, ready _ hz.1.2.2⟩,
    RequestBoundsRestriction.mainDemandAt_refines h (T.ownerRegion_weaken_subset h) hz.2⟩

/-- Retain each original tail source with its exact value, cost and precision. -/
def tailSources (P : RealPacketField Tag F n b) (I : Input n b)
    {R O : PacketRequest m n k b} (hPO : (I.prepare R).Refines O)
    {ι : Type} (A : ControlledPacketTests F b O ι)
    (E : ∀ i, PacketEvaluation P.core (A.test i)) (i : ι)
    {start : Fin (m + 1)} {V : LaterTailAtlas Tag F n b start}
    (L : LaterTailEvaluation V (E i)) {H H' : RateThreshold m}
    (hReady : ∀ (path : FreePath F) (u : ℝ), H'.Ready path u → H.Ready path u)
    {sign : Bool} {l : Fin m} {α : Space l.val}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    (S : LaterTailSources L sign l α word direction H) :
    LaterTailSources (tailEvaluation P I hPO (E i) L) sign l α word direction H' := by
  have sub := tailRegion (T := A.test i) (H := H) (H' := H')
    (sign := sign) (j := l) (α := α)
    (PacketRequest.overlay_refines_right ((I.refines R).trans hPO)) (hReady _)
  exact {
    count := S.count
    source q := sourceMap P I hPO E i hReady (S.source q)
    domain := sub.trans S.domain
    exact_sum z hz := S.exact_sum z (sub hz) }

private def tailTransitionAt (P : RealPacketField Tag F n b) (I : Input n b)
    {R O : PacketRequest m n k b} (hPO : (I.prepare R).Refines O)
    {ι : Type} (A : ControlledPacketTests F b O ι)
    (E : ∀ i, PacketEvaluation P.core (A.test i))
    {start : Fin (m + 1)} {V : LaterTailAtlas Tag F n b start}
    (L : ∀ i, LaterTailEvaluation V (E i))
    {t : TransitionRequest m} {H H' : RateThreshold m} {K K' : ℝ}
    (Q : LaterTailTransition V A E L t H K)
    (hReady : ∀ (path : FreePath F) (u : ℝ), H'.Ready path u → H.Ready path u)
    (hK : K ≤ K') :
    LaterTailTransition V (I.overlayFamily hPO A)
      (fun i => I.overlayEvaluation P hPO (E i))
      (fun i => tailEvaluation P I hPO (E i) (L i)) t H' K' :=
  let transported := tailTransition P I hPO A E L Q
  { truncation := transported.truncation
    remainder := transported.remainder
    local_remainder := fun i z hz =>
      transported.local_remainder i z ⟨hz.1, hz.2.1, hReady _ _ hz.2.2⟩
    estimate := fun i word hw z hz =>
      le_trans (transported.estimate i word hw z ⟨hz.1, hz.2.1, hReady _ _ hz.2.2⟩)
        (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le) }

/-- The original tail bounds hold on the same selected columns after
adding the fixed function-jet constant. Tail truncations, remainders and
supported source functions are retained.
Source: 03-separation.tex:132–205; 04-calculus.tex:101–127,1080–1087. -/
def tailBounds (P : RealPacketField Tag F n b) (I : Input n b)
    {R O : PacketRequest m n k b} (hPO : (I.prepare R).Refines O)
    {ι : Type} (A : ControlledPacketTests F b O ι)
    (E : ∀ i, PacketEvaluation P.core (A.test i))
    {start : Fin (m + 1)} {V : LaterTailAtlas Tag F n b start}
    (L : ∀ i, LaterTailEvaluation V (E i)) (B : UniformLaterTailBounds V A E L) :
    UniformLaterTailBounds V (I.overlayFamily hPO A)
      (fun i => I.overlayEvaluation P hPO (E i))
      (fun i => tailEvaluation P I hPO (E i) (L i)) := by
  let F' := I.overlayFamily hPO A
  let req := PacketRequest.overlay_refines_right ((I.refines R).trans hPO)
  let K := max B.constant (I.growthConst (R.overlay O) + 1)
  let rate := Hilbert16.ExponentialMonomial.displayedGrowthThreshold A
  let J : RateThreshold m := ⟨B.threshold.comparisons ++ rate.comparisons⟩
  have large : B.constant ≤ K := le_max_left _ _
  have imp (path : FreePath F) (v : ℝ) (hv : J.Ready path v) :
      B.threshold.Ready path v :=
    fun e he => hv e (List.mem_append_left _ he)
  have terms (e) (he : e ∈ J.comparisons) :
      ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    rcases List.mem_append.mp he with orig | shown
    · exact B.threshold_expressions e orig
    · exact Hilbert16.ExponentialMonomial.displayedGrowthThreshold_expressions A e shown
  have demand {i : ι} {sign : Bool} {label : PacketLabel m} {z : ℂ}
      (h : (F'.test i).MainDemandAt (R.overlay O) sign label z) :
      (A.test i).MainDemandAt O sign label z :=
    RequestBoundsRestriction.mainDemandAt_refines req ((A.test i).ownerRegion_weaken_subset req) h
  have request {sign : Bool} {label : PacketLabel m}
      (h : (R.overlay O).RequestedMainLabel sign label) : O.RequestedMainLabel sign label :=
    RequestBoundsRestriction.requestedMainLabel_refines req h
  have region (i : ι) {sign : Bool} {j : Fin m} {α : Space j.val} :
      (F'.test i).mainRegion (R.overlay O) J sign j α ⊆
        (A.test i).mainRegion O B.threshold sign j α :=
    tailRegion (T := A.test i) req (imp _)
  have scale (i : ι) {sign : Bool} {j : Fin m} {z : ℂ}
      (hz : z ∈ ((A.test i).geometry.room sign j).domain) :
      B.constant * (((A.test i).geometry.determination sign j).scale j z).re ≤
        K * (((A.test i).geometry.determination sign j).scale j z).re :=
    mul_le_mul_of_nonneg_right large ((A.test i).geometry.scale_re_positive le_rfl hz).le
  refine {
    constant := K
    constant_positive := B.constant_positive.trans_le large
    threshold := J
    threshold_expressions := terms
    coverage := fun i sign α z later time used =>
      B.coverage i sign α z later ⟨time.1, imp _ _ time.2⟩ (demand used)
    comparisons_diverge := ?_
    growth := ?_
    side_growth := ?_
    safe_columns := ?_
    transition := fun t ht later =>
      tailTransitionAt P I hPO A E L
        (B.transition t (req.2.2.2.2.2.2.1 t ht) later) imp large
    sourceCount := B.sourceCount
    sourcePrecision := B.sourcePrecision
    sourcePrecision_positive := B.sourcePrecision_positive
    sources := fun i sign l α later use word hw dir =>
      tailSources P I hPO A E i (L i) imp
        (B.sources i sign l α later (request use) word (req.2.2.1 hw) dir)
    source_count := fun i sign l α later use word hw dir =>
      B.source_count i sign l α later (request use) word (req.2.2.1 hw) dir
    source_precision := fun i sign l α later use word hw dir q =>
      B.source_precision i sign l α later (request use) word (req.2.2.1 hw) dir q
    source_prefactor := fun i sign l α later use word hw dir q =>
      (B.source_prefactor i sign l α later (request use) word (req.2.2.1 hw) dir q).trans large
    source_cost := fun i sign l α later use word hw dir q =>
      B.source_cost i sign l α later (request use) word (req.2.2.1 hw) dir q }
  · intro i e he
    obtain ⟨t, ht, eq⟩ := terms e he
    rw [eq]
    exact A.comparisons_diverge i t ht
  · intro i sign l α later word hw z hz
    have old := region i hz
    exact (B.growth i sign l α later word (req.2.2.1 hw) z old).trans
      (add_le_add (scale i old.1.1.1)
        (mul_le_mul_of_nonneg_right large ((A.test i).path.enteringExceptional_nonnegative l)))
  · intro i sign l α later word hw z hz used
    have fringe := (A.test i).ownerRegion_weaken_subset req sign l .fringe hz.1
    exact (B.side_growth i sign l α later word (req.2.2.1 hw) z
      ⟨fringe, hz.2.1, imp _ _ hz.2.2⟩ (demand used)).trans
        (scale i (BandRoom.belowSide_subset_domain _ (BandRoom.fringe_subset_belowSide _ fringe)))
  · intro i a ha ready
    obtain ⟨u, hu, safe, vertical, entering⟩ :=
      B.safe_columns i a ((A.test i).weaken_commonStart_of_backstep req rfl ▸ ha)
        (fun v hv => imp _ v (ready v hv))
    refine ⟨u, hu, tailSafeColumn P I hPO A E _ _ i u safe, ?_, ?_⟩
    · intro sign l α later word hw z hz eq
      have old := region i hz
      exact (vertical sign l α later word (req.2.2.1 hw) z old eq).trans (scale i old.1.1.1)
    · intro sign l pos α later entry word hw z collar dom time used close
      have oldCollar := (A.test i).weaken_collar_subset req collar
      have oldDomain := (A.test i).weaken_domain_subset req dom
      exact (entering sign l pos α later entry word (req.2.2.1 hw) z oldCollar oldDomain
        ⟨time.1, imp _ _ time.2⟩ (demand used) close).trans (scale i oldDomain)

end Hilbert16.OrdinaryPacketPackages.FunctionSource
