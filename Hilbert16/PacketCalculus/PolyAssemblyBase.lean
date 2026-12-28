import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPointGrowth
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FramePolynomial.Pending.OverlayMonoLeft
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.BelowSideScale
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.OrdinaryCoefficientJetBound
import Hilbert16.PacketCalculus.Pending.PolyInputSideNeed
import Hilbert16.PacketCalculus.PolyGrowth
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.PolyOccurrenceCoverage
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.RaisedOverlay
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.CollarDefects
/-!
# Assembly of the polynomial packet

The polynomial core is evaluated from one common prepared source request. Its
prepared evaluation map carries the growth and bounds transports; its plan
hands the base packet the prepared request with the side weight raised from
the base growth constant, so that the transports apply to the anchor families
the base produces.
Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

private theorem polyOverlayRoom {R O : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) (h : R.Refines O) (i : ι) (sign : Bool) (j : Fin m) :
    ((A.weaken (PacketRequest.overlay_refines_right h) rfl).test i).geometry.room sign j =
      (A.test i).geometry.room sign j :=
  (A.test i).weaken_room_of_backstep (PacketRequest.overlay_refines_right h) rfl sign j

private theorem polyOverlayTestRoom {R O : PacketRequest m n k b}
    (T : PacketTest F n b O) (h : R.Refines O) (sign : Bool) (j : Fin m) :
    (T.weaken (PacketRequest.overlay_refines_right h)).geometry.room sign j =
      T.geometry.room sign j :=
  T.weaken_room_of_backstep (PacketRequest.overlay_refines_right h) rfl sign j

/-- Label growth reads only labels, uses and words, which raising the side
weight keeps. -/
theorem PacketLabelGrowth.raiseSideWeight {C' : PacketCore Tag F n b}
    {R L : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C' (A.test i)} {K W : ℝ}
    (h : PacketLabelGrowth A E L K) : PacketLabelGrowth A E (L.raiseSideWeight W) K := by
  obtain ⟨H, hH, g⟩ := h
  exact ⟨H, hH, ⟨g.raw_growth, g.side_growth, g.background_raw_growth, g.background_raw_side⟩⟩

section Leaves

variable (A : LooseSourceTuple C s) (p : PacketPolynomial s)

/-- The requesting owner and the point are unchanged when labels
and uses are included in a larger request.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109. -/
theorem polyMainDemand_refines {R L W : PacketRequest m n k b}
    {T : PacketTest F n b W} (h : L.Refines R)
    {sign : Bool} {α : PacketLabel m} {z : ℂ} (use : T.MainDemandAt L sign α z) :
    T.MainDemandAt R sign α z := by
  rcases use with ⟨j, v, rfl, hl, hz⟩ | ⟨u, hu, rest⟩
  · exact Or.inl ⟨j, v, rfl, h.1 hl, hz⟩
  · exact Or.inr ⟨u, h.2.2.2.1 u hu, rest⟩

/-- Each prefix of the polynomial occurrence remains a requested use,
including at the parent fringe.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,245–313. -/
theorem polyOperandDemand {R W : PacketRequest m n k b} {T : PacketTest F n b W}
    {sign : Bool} {j : Fin m} {α : Space j.val} {z : ℂ}
    (use : T.MainDemandAt R sign ⟨j.castSucc, α⟩ z)
    (β : Space j.val) (hβ : β ∈ polyRawSourcePrefixes A.toPacketTuple sign p j.castSucc α) :
    T.MainDemandAt (polyOrdinarySourceRequest A.toPacketTuple p
      (polyTransitionClosure A.toPacketTuple p R)) sign ⟨j.castSucc, β⟩ z :=
  polyPrefixDemand A.toPacketTuple p
    (polyMainDemand_refines (polyTransitionClosure_refines A.toPacketTuple p R) use) β hβ

/-- A nonterminal loss occurrence has a main demand on its actual band.
Source: 03-separation.tex:174–205 and 04-calculus.tex:101–127,407–429. -/
theorem polyLossDemand_band {W R : PacketRequest m n k b} {T : PacketTest F n b W}
    {sign : Bool} {j : Fin m} {α : Space j.val} {z : ℂ}
    (h : T.MainLossDemandAt R sign ⟨j.castSucc, α⟩ z) :
    T.MainDemandAt R sign ⟨j.castSucc, α⟩ z :=
  h.resolve_right fun he => j.isLt.ne he.1

/-- Label growth of a request passes to every request it refines: only labels,
uses and words enter. -/
theorem PacketLabelGrowth.of_refines {C' : PacketCore Tag F n b}
    {R L L' : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C' (A.test i)} {K : ℝ}
    (hLL : L.Refines L') (h : PacketLabelGrowth A E L' K) : PacketLabelGrowth A E L K := by
  obtain ⟨H, hH, g⟩ := h
  have hreq : ∀ {sign j α l}, RequestedBackgroundLabel L sign j α l →
      RequestedBackgroundLabel L' sign j α l := by
    rintro sign j α l ⟨u, hu, hs, hbn, hlab⟩
    exact ⟨u, hLL.2.2.2.1 u hu, hs, hbn, hlab⟩
  have bg {i : ι} {l : Fin m} {sign : Bool} {α : PacketLabel m} {z : ℂ}
      (use : (A.test i).BackgroundDemandAt L l sign α z) :
      (A.test i).BackgroundDemandAt L' l sign α z := by
    obtain ⟨v, hv, rest⟩ := use
    exact ⟨v, hLL.2.2.2.1 v hv, rest⟩
  refine ⟨H, hH, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact fun i sign j α w hw z hz => g.raw_growth i sign j α w (hLL.2.2.1 hw)
      z ⟨hz.1, polyMainDemand_refines hLL hz.2⟩
  · exact fun i sign j α w hw z hz use => g.side_growth i sign j α w (hLL.2.2.1 hw)
      z hz (polyMainDemand_refines hLL use)
  · exact fun i sign j α l hα w hw z hz hr use =>
      g.background_raw_growth i sign j α l (hreq hα) w (hLL.2.2.1 hw) z hz hr (bg use)
  · exact fun i sign j α l hα w hw z hz hr use =>
      g.background_raw_side i sign j α l (hreq hα) w (hLL.2.2.1 hw) z hz hr (bg use)

/-- Growth of the prepared input labels along the sublists of every requested
word, on the family. Each input label grows by its input transport on the same
family (the input preparations refine the joint one); the sublists of a
requested word are requested words. Source: 04-calculus.tex:101–109,245–313. -/
theorem polyInputSublistGrowth {ι : Type} {R O : PacketRequest m n k b}
    (hPO : ((polyOrdinaryEvaluationMap A p).prepare R).Refines O)
    (A_base : ControlledPacketTests F b O ι) (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (L : PacketRequest m n k b) (K : ℝ) (hL : L.GrowthExtension R)
    (_hG : PacketLabelGrowth A_base E_base ((polyOrdinaryEvaluationMap A p).prepare L) K) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ A_base.threshold.comparisons, e.1 = t.1) ∧
      ∀ (i : ι) (e : Fin s) (sign : Bool) (j : Fin m) (β : Space j.val),
        ∀ w ∈ L.derivatives, ∀ u : List (ComplexDerivativeSlot (n+k)), u.Sublist w → ∀ z : ℂ,
        (A_base.test i).InWindow H z.re →
        (A_base.test i).MainDemandAt
          (polyOrdinarySourceRequest A.toPacketTuple p (polyTransitionClosure A.toPacketTuple p L))
          sign ⟨j.castSucc, β⟩ z →
        let value := logPlusNorm (((polyOperandEvaluation A.toPacketTuple A.evaluationMap p R O hPO
          (E_base i) e).raw sign ⟨j.castSucc, β⟩).jet u z)
        (z ∈ ((A_base.test i).geometry.room sign j).belowSide →
          value ≤ polyInputGrowth A p L K * (((A_base.test i).geometry.determination sign j).scale j z).re +
              polyInputGrowth A p L K * (A_base.test i).path.enteringExceptional j) ∧
        (z ∈ ((A_base.test i).geometry.room sign j).fringe →
          value ≤ polyInputGrowth A p L K * (((A_base.test i).geometry.determination sign j).scale j z).re) := by
  classical
  have hext := polyOrdinarySourceRequest_growthExtension A.toPacketTuple p
    (polyTransitionClosure_growthExtension A.toPacketTuple p hL)
  have hSO := (commonSourcePreparation A (polyOrdinarySourceRequest A.toPacketTuple p
    (polyTransitionClosure A.toPacketTuple p R))).refines.trans hPO
  have hper := fun e : Fin s => (A.evaluationMap e).growthOfBase ι
    (polyOrdinarySourceRequest A.toPacketTuple p (polyTransitionClosure A.toPacketTuple p R)) O
    (((commonSourcePreparation A (polyOrdinarySourceRequest A.toPacketTuple p
      (polyTransitionClosure A.toPacketTuple p R))).source e).trans hPO) A_base E_base
    (polyOrdinarySourceRequest A.toPacketTuple p (polyTransitionClosure A.toPacketTuple p L)) K hext
    (PacketLabelGrowth.of_refines ((commonSourcePreparation A (polyOrdinarySourceRequest
      A.toPacketTuple p (polyTransitionClosure A.toPacketTuple p L))).source e) _hG)
  choose H hH hg using hper
  refine ⟨⟨(List.finRange s).flatMap fun e => (H e).comparisons⟩, ?_, ?_⟩
  · intro c hc
    obtain ⟨e, _, hc⟩ := List.mem_flatMap.mp hc
    exact hH e c hc
  intro i e sign j β w hw u hu z hr use value
  have hLe := (polyTransitionClosure_refines A.toPacketTuple p L).trans
    (polyOrdinarySourceRequest_refines A.toPacketTuple p (polyTransitionClosure A.toPacketTuple p L))
  have hu' := hLe.2.2.1 (L.derivatives_sublist w hw u hu)
  have hre : (H e).Ready (A_base.test i).path z.re :=
    fun c hc => hr.2 c (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, hc⟩)
  have hc : (A.evaluationMap e).growthTransport
      (polyOrdinarySourceRequest A.toPacketTuple p (polyTransitionClosure A.toPacketTuple p L)) K ≤
      polyInputGrowth A p L K := by
    unfold polyInputGrowth
    refine (le_abs_self _).trans (le_add_of_nonneg_of_le (abs_nonneg K) ?_)
    exact Finset.single_le_sum (f := fun e => |(A.evaluationMap e).growthTransport
      (polyOrdinarySourceRequest A.toPacketTuple p (polyTransitionClosure A.toPacketTuple p L)) K|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ e)
  have hent := (A_base.test i).path.enteringExceptional_nonnegative j
  have demand := mainDemandAt_same_backstep (A_base.test i)
    (PacketRequest.overlay_refines_right hSO) rfl use
  constructor
  · intro hz
    have hS := (A_base.test i).geometry.scale_re_positive le_rfl hz.1
    exact ((hg e).raw_growth i sign j β u hu' z
      ⟨⟨by simpa only [PacketTest.ownerRegion, polyOverlayRoom A_base hSO] using hz,
        hr.1, hre⟩, demand⟩).trans
      (add_le_add (mul_le_mul_of_nonneg_right hc hS.le) (mul_le_mul_of_nonneg_right hc hent))
  · intro hz
    have hS := (A_base.test i).geometry.scale_re_positive le_rfl hz.1
    exact ((hg e).side_growth i sign j β u hu' z
      ⟨by simpa only [PacketTest.ownerRegion, polyOverlayRoom A_base hSO] using hz,
        hr.1, hre⟩ demand).trans
      (mul_le_mul_of_nonneg_right hc hS.le)

/-- The logarithm threshold making the scale at least one below the side. -/
def polyScaleOneThreshold {O : PacketRequest m n k b} {ι : Type}
    (A_base : ControlledPacketTests F b O ι) : RateThreshold m :=
  ⟨(List.finRange m).map fun j => (RateExpression.logarithm j, 720 * A_base.commonBound + 1)⟩

theorem polyScaleOneThreshold_expressions {O : PacketRequest m n k b} {ι : Type}
    (A_base : ControlledPacketTests F b O ι) :
    ∀ e ∈ (polyScaleOneThreshold A_base).comparisons,
      ∃ t ∈ A_base.threshold.comparisons, e.1 = t.1 := by
  intro e he
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
  obtain ⟨t, ht, hte⟩ := A_base.logarithm_comparisons j
  exact ⟨t, ht, hte.symm⟩

theorem polyScaleOneThreshold_one_le {O : PacketRequest m n k b} {ι : Type}
    (A_base : ControlledPacketTests F b O ι) (i : ι) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ ((A_base.test i).geometry.room sign j).belowSide)
    (hr : (polyScaleOneThreshold A_base).Ready (A_base.test i).path z.re) :
    1 ≤ (((A_base.test i).geometry.determination sign j).scale j z).re :=
  one_le_belowSide_scale _ hz (A_base.geometry_bound i)
    (hr _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))

/-- Growth of the polynomial labels from growth of the prepared base labels:
input growth along sublists, the polynomial reduction with the scale at least
one, and the base background growth.
Source: 04-calculus.tex:245–313. -/
theorem polyOrdinaryGrowthOfBase :
    PreparedGrowthTransport (polyOrdinaryEvaluationMap A p).prepare
      (polyOrdinaryEvaluationMap A p).refines (polyOrdinaryEvaluationMap A p).evaluateOn
      (polyGrowthTransport A p) := by
  intro ι R O hPO A_base E_base L K hL hG
  have href := PacketRequest.overlay_refines_right
    (((polyOrdinaryEvaluationMap A p).refines R).trans hPO)
  have orig (i : ι) := (A_base.test i).ownerRegion_weaken_subset href
  obtain ⟨H_in, hH_in, hin⟩ := polyInputSublistGrowth A p hPO A_base E_base L K hL hG
  obtain ⟨H_b, hH_b, hb⟩ := hG
  let H : RateThreshold m :=
    ⟨H_in.comparisons ++ (H_b.comparisons ++ (polyScaleOneThreshold A_base).comparisons)⟩
  have r_in : ∀ {P : FreePath F} {u : ℝ}, H.Ready P u → H_in.Ready P u :=
    fun h e he => h e (List.mem_append_left _ he)
  have r_b : ∀ {P : FreePath F} {u : ℝ}, H.Ready P u → H_b.Ready P u :=
    fun h e he => h e (List.mem_append_right _ (List.mem_append_left _ he))
  have r_one : ∀ {P : FreePath F} {u : ℝ}, H.Ready P u →
      (polyScaleOneThreshold A_base).Ready P u :=
    fun h e he => h e (List.mem_append_right _ (List.mem_append_right _ he))
  have hKG : K ≤ polyGrowthTransport A p L K := by
    unfold polyGrowthTransport
    have := polyGrowthConst_nonneg A.toPacketTuple p (polyGrowthLabels L) L.derivatives
      (polyInputGrowth A p L K) one_pos
    have := le_abs_self K
    linarith
  have hGc : polyGrowthConst A.toPacketTuple p (polyGrowthLabels L) L.derivatives (polyInputGrowth A p L K) 1 ≤
      polyGrowthTransport A p L K := by
    unfold polyGrowthTransport
    have := abs_nonneg K
    linarith
  have hreq : ∀ {sign j α l}, RequestedBackgroundLabel L sign j α l →
      RequestedBackgroundLabel ((polyOrdinaryEvaluationMap A p).prepare L) sign j α l := by
    rintro sign j α l ⟨u, hu, hs, hbn, hlab⟩
    exact ⟨u, ((polyOrdinaryEvaluationMap A p).refines L).2.2.2.1 u hu, hs, hbn, hlab⟩
  have hword : ∀ w ∈ L.derivatives, w ∈ ((polyOrdinaryEvaluationMap A p).prepare L).derivatives :=
    fun w hw => ((polyOrdinaryEvaluationMap A p).refines L).2.2.1 hw
  have bg {i : ι} {l : Fin m} {sign : Bool} {α : PacketLabel m} {z : ℂ}
      (use : (A_base.test i).BackgroundDemandAt L l sign α z) :
      (A_base.test i).BackgroundDemandAt ((polyOrdinaryEvaluationMap A p).prepare L) l sign α z := by
    obtain ⟨v, hv, rest⟩ := use
    exact ⟨v, ((polyOrdinaryEvaluationMap A p).refines L).2.2.2.1 v hv, rest⟩
  refine ⟨H, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH_in e he
    · rcases List.mem_append.mp he with he | he
      · exact hH_b e he
      · exact polyScaleOneThreshold_expressions A_base e he
  · intro i sign j α w hw z point
    have hz : z ∈ ((A_base.test i).geometry.room sign j).belowSide := orig i sign j .band point.1.1
    have hr : H.Ready (A_base.test i).path z.re := point.1.2.2
    have use : (A_base.test i).MainDemandAt L sign ⟨j.castSucc, α⟩ z :=
      PacketTest.mainDemandAt_mono (orig i) point.2
    have hα := use.requestedMainLabel
    have hent := (A_base.test i).path.enteringExceptional_nonnegative j
    have hS := (A_base.test i).geometry.scale_re_positive le_rfl hz.1
    have hg := polyOutputGrowthOfInput A.toPacketTuple A.evaluationMap p hPO (E_base i)
      (polyInputGrowth A p L K) ((A_base.test i).path.enteringExceptional j) 1 one_pos hent
      sign j α hα w L.derivatives hw z hz.1 (polyScaleOneThreshold_one_le A_base i hz (r_one hr))
      (fun e _ β hβ u hu => (hin i e sign j β w hw u hu z
        ⟨point.1.2.1, r_in hr⟩ (polyOperandDemand A p use β hβ)).1 hz)
    refine hg.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right hGc hS.le
    · exact mul_le_mul_of_nonneg_right hGc hent
  · intro i sign j α w hw z point use
    have hz : z ∈ ((A_base.test i).geometry.room sign j).fringe := orig i sign j .fringe point.1
    have use := PacketTest.mainDemandAt_mono (orig i) use
    have hr : H.Ready (A_base.test i).path z.re := point.2.2
    have hzb := BandRoom.fringe_subset_belowSide _ hz
    have hα := use.requestedMainLabel
    have hS := (A_base.test i).geometry.scale_re_positive le_rfl hz.1
    have hg := polyOutputGrowthOfInput A.toPacketTuple A.evaluationMap p hPO (E_base i)
      (polyInputGrowth A p L K) 0 1 one_pos le_rfl
      sign j α hα w L.derivatives hw z hz.1 (polyScaleOneThreshold_one_le A_base i hzb (r_one hr))
      (fun e _ β hβ u hu => by
        rw [mul_zero, add_zero]
        exact (hin i e sign j β w hw u hu z
          ⟨point.2.1, r_in hr⟩ (polyOperandDemand A p (T := A_base.test i) use β hβ)).2 hz)
    rw [mul_zero, add_zero] at hg
    exact hg.trans (mul_le_mul_of_nonneg_right hGc hS.le)
  · intro i sign j α l hα w hw z hz hr use
    have hz := orig i sign j .band hz
    have use := PacketTest.backgroundDemandAt_mono (orig i) use
    have hS := (A_base.test i).geometry.scale_re_positive le_rfl hz.1
    have hent := (A_base.test i).path.enteringExceptional_nonnegative j
    refine (hb.background_raw_growth i sign j α l (hreq hα) w (hword w hw) z hz ⟨hr.1, r_b hr.2⟩ (bg (i := i) use)).trans
      (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right hKG hS.le
    · exact mul_le_mul_of_nonneg_right hKG hent
  · intro i sign j α l hα w hw z hz hr use
    have hz := orig i sign j .fringe hz
    have use := PacketTest.backgroundDemandAt_mono (orig i) use
    have hS := (A_base.test i).geometry.scale_re_positive le_rfl hz.1
    exact (hb.background_raw_side i sign j α l (hreq hα) w (hword w hw) z hz ⟨hr.1, r_b hr.2⟩ (bg (i := i) use)).trans
      (mul_le_mul_of_nonneg_right hKG hS.le)

/-- Growth of the polynomial raws on the band room and on the own fringe, at
their own threshold and constant. -/
structure PolyRawGrowth {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) : Prop where
  /-- All operand reads and the four growth estimates share one finite
  threshold. Source: 03-separation.tex:91–172 and 04-calculus.tex:46–77,95–109,245–313. -/
  growth : ∃ (H : RateThreshold m) (K : ℝ),
    (∀ e ∈ H.comparisons, ∃ t ∈ A_base.threshold.comparisons, e.1 = t.1) ∧
    (∀ i (z : ℂ), (A_base.test i).InWindow H z.re →
      PolyOperandReadsAt A.toPacketTuple A.evaluationMap p R Q h_src (E_base i) z) ∧
    (∀ (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val),
      ∀ word ∈ (R.overlay Q).derivatives,
      ∀ z : ℂ, z ∈ ((A_base.test i).geometry.room sign j).belowSide →
      (A_base.test i).InWindow H z.re →
      (A_base.test i).MainDemandAt R sign ⟨j.castSucc, α⟩ z →
      logPlusNorm (((polyEvalOfBase A.toPacketTuple A.evaluationMap p h_src (E_base i)).raw
        sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * (((A_base.test i).geometry.determination sign j).scale j z).re +
          K * (A_base.test i).path.enteringExceptional j) ∧
    (∀ (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val),
      ∀ word ∈ (R.overlay Q).derivatives,
      ∀ z : ℂ, z ∈ ((A_base.test i).geometry.room sign j).fringe →
      (A_base.test i).InWindow H z.re →
      (A_base.test i).MainDemandAt R sign ⟨j.castSucc, α⟩ z →
      logPlusNorm (((polyEvalOfBase A.toPacketTuple A.evaluationMap p h_src (E_base i)).raw
        sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * (((A_base.test i).geometry.determination sign j).scale j z).re) ∧
    (∀ (i : ι) (u : ℝ),
      SafeColumn (E_base i) B_base.threshold B_base.constant u →
      (∀ sign (j : Fin m) (α : Space j.val),
        ∀ word ∈ (R.overlay Q).derivatives, ∀ z,
        z ∈ ((A_base.test i).geometry.room sign j).belowSide → z.re = u →
        (A_base.test i).InWindow H z.re →
        (A_base.test i).MainDemandAt R sign ⟨j.castSucc, α⟩ z →
        logPlusNorm (((polyEvalOfBase A.toPacketTuple A.evaluationMap p h_src (E_base i)).raw
          sign ⟨j.castSucc, α⟩).jet word z) ≤
          K * (((A_base.test i).geometry.determination sign j).scale j z).re) ∧
      (∀ sign (j : Fin m) (h : 0 < j.val) (α : Space j.val),
        (A_base.test i).path.scale j u /
            Real.rpow ((A_base.test i).path.referenceLog j u)
              ((A_base.test i).geometry.sidePower + 3) <
          (A_base.test i).path.enteringExceptional j →
        ∀ word ∈ (R.overlay Q).derivatives, ∀ z,
        z ∈ ((A_base.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar →
        z ∈ ((A_base.test i).geometry.room sign j).domain →
        (A_base.test i).InWindow H z.re →
        (A_base.test i).MainDemandAt R sign ⟨j.castSucc, α⟩ z →
        |(A_base.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
          (A_base.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
            (R.overlay Q).collarWindowConstant *
              Real.log (2 + (A_base.test i).path.enteringExceptional j) →
        logPlusNorm (((polyEvalOfBase A.toPacketTuple A.evaluationMap p h_src (E_base i)).raw
          sign ⟨j.castSucc, α⟩).jet word z) ≤
          K * (((A_base.test i).geometry.determination sign j).scale j z).re))

/-- Entering collars of a band lie below its side. -/
theorem poly_entering_collar_belowSide {P : FreePath F} (G : AngularGeometry P) {sign : Bool}
    {j : Fin m} (h : 0 < j.val) {z : ℂ}
    (hzc : z ∈ (G.room sign ⟨j.val - 1, by omega⟩).collar) (hzd : z ∈ (G.room sign j).domain) :
    z ∈ (G.room sign j).belowSide := by
  have hj : (j.val - 1) + 1 < m := by omega
  have hside := (Hilbert16.Separation.collar_inward_next G (j := ⟨j.val - 1, by omega⟩) hj hzc).2.2
  have he : (⟨(j.val - 1) + 1, hj⟩ : Fin m) = j := Fin.ext (by simp only; omega)
  rw [he] at hside
  exact ⟨hzd, hside.le⟩

/-- Growth of the polynomial raws from the input bounds: each input evaluation
has differentiated bounds by its input transport (the input preparation
refines the joint one, so its labels grow at `K`, and the side weight
dominates its side need), and the polynomial reduction with the scale at least
one bounds the polynomial raws. Source: 04-calculus.tex:245–313. -/
theorem polyRawGrowth_exists {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (K : ℝ)
    (hG : PacketLabelGrowth A_base E_base (polyPrepReq A.toPacketTuple A.evaluationMap p R) K)
    (hside : polySideNeed A p R K ≤ R.minimumSideWeight) :
    PolyRawGrowth A p h_src ι A_base E_base B_base := by
  classical
  let R_src := polyOrdinarySourceRequest A.toPacketTuple p (polyTransitionClosure A.toPacketTuple p R)
  let P_prep := commonSourcePreparation A R_src
  have hSO := P_prep.refines.trans h_src
  have hside_e : ∀ e : Fin s, (A.evaluationMap e).sideNeed R_src K ≤ R_src.minimumSideWeight :=
    fun e => polyInput_sideNeed_le A p R K hside e
  have hbounds := fun e : Fin s => (A.evaluationMap e).boundsOfBase ι R_src Q
    ((P_prep.source e).trans h_src) A_base E_base K B_base
    (PacketLabelGrowth.of_refines (P_prep.source e) hG) (hside_e e)
  let Bin := fun e => (hbounds e).choose
  let H : RateThreshold m := ⟨((List.finRange s).flatMap fun e => (Bin e).threshold.comparisons) ++
    (polyScaleOneThreshold A_base).comparisons⟩
  let C_in : ℝ := ∑ e, |(Bin e).constant|
  have hCe : ∀ e, (Bin e).constant ≤ C_in := fun e =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun e => |(Bin e).constant|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ e))
  have r_e : ∀ {P : FreePath F} {u : ℝ} (e : Fin s), H.Ready P u → (Bin e).threshold.Ready P u :=
    fun e h c hc => h c (List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, hc⟩))
  have r_one : ∀ {P : FreePath F} {u : ℝ}, H.Ready P u → (polyScaleOneThreshold A_base).Ready P u :=
    fun h c hc => h c (List.mem_append_right _ hc)
  have reads : ∀ i (z : ℂ), (A_base.test i).InWindow H z.re →
      PolyOperandReadsAt A.toPacketTuple A.evaluationMap p R Q h_src (E_base i) z :=
    polyOperandReadsOfBounds A.toPacketTuple A.evaluationMap p h_src A_base E_base
      Bin H (fun e _ _ hr => r_e e hr)
  have hQ : ∀ {w}, w ∈ (R.overlay Q).derivatives → ∀ u, u.Sublist w →
      u ∈ (R_src.overlay Q).derivatives :=
    fun hw u hu =>
      (polyOrdinarySourceRequest_refines A.toPacketTuple p
        (polyTransitionClosure A.toPacketTuple p R)).2.2.1
        ((polyTransitionClosure_refines A.toPacketTuple p R).2.2.1
          (R.derivatives_sublist _ hw u hu))
  refine ⟨⟨H, polyGrowthConst A.toPacketTuple p (polyGrowthLabels R) Q.derivatives C_in 1, ?_, reads, ?_, ?_, ?_⟩⟩
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨e, _, hc⟩ := List.mem_flatMap.mp hc
      exact (Bin e).threshold_expressions c hc
    · exact polyScaleOneThreshold_expressions A_base c hc
  · intro i sign j α w hw z hz hr use
    have hent := (A_base.test i).path.enteringExceptional_nonnegative j
    exact polyOutputGrowthOfInput A.toPacketTuple A.evaluationMap p h_src (E_base i) C_in
      ((A_base.test i).path.enteringExceptional j) 1 one_pos hent sign j α use.requestedMainLabel w Q.derivatives
        ((polyOverlay_refines_right A.toPacketTuple A.evaluationMap p h_src).2.2.1 hw)
      z hz.1 (polyScaleOneThreshold_one_le A_base i hz (r_one hr.2))
      (fun e _ β hβ u hu => by
        have hS := (A_base.test i).geometry.scale_re_positive le_rfl hz.1
        exact ((Bin e).raw_growth i sign j β u (hQ hw u hu) z
          ⟨⟨by simpa only [PacketTest.ownerRegion, polyOverlayRoom A_base hSO] using hz,
            hr.1, r_e e hr.2⟩, mainDemandAt_same_backstep (A_base.test i)
              (PacketRequest.overlay_refines_right hSO) rfl (polyOperandDemand A p use β hβ)⟩).trans
          (add_le_add (mul_le_mul_of_nonneg_right (hCe e) hS.le)
            (mul_le_mul_of_nonneg_right (hCe e) hent)))
  · intro i sign j α w hw z hz hr use
    have hzb := BandRoom.fringe_subset_belowSide _ hz
    have h := polyOutputGrowthOfInput A.toPacketTuple A.evaluationMap p h_src (E_base i) C_in
      0 1 one_pos le_rfl sign j α use.requestedMainLabel w Q.derivatives
        ((polyOverlay_refines_right A.toPacketTuple A.evaluationMap p h_src).2.2.1 hw)
      z hz.1 (polyScaleOneThreshold_one_le A_base i hzb (r_one hr.2))
      (fun e _ β hβ u hu => by
        rw [mul_zero, add_zero]
        have hS := (A_base.test i).geometry.scale_re_positive le_rfl hz.1
        exact ((Bin e).side_growth i sign j β u (hQ hw u hu) z
          ⟨by simpa only [PacketTest.ownerRegion, polyOverlayRoom A_base hSO] using hz,
            hr.1, r_e e hr.2⟩ (mainDemandAt_same_backstep (A_base.test i)
              (PacketRequest.overlay_refines_right hSO) rfl (polyOperandDemand A p use β hβ))).trans
          (mul_le_mul_of_nonneg_right (hCe e) hS.le))
    rw [mul_zero, add_zero] at h
    exact h
  · intro i u hcol
    have hcol_e : ∀ e, SafeColumn (preparedOverlayEvaluation (A.evaluationMap e).prepare
        (A.evaluationMap e).refines (A.evaluationMap e).evaluateOn ((P_prep.source e).trans h_src)
        (E_base i)) (Bin e).threshold (Bin e).constant u := by
      intro e
      exact (hbounds e).choose_spec.safe_columns i u hcol
    refine ⟨fun sign j α w hw z hz hzu hr use => ?_,
      fun sign j hj α hineq w hw z hzc hzd hr use hwin => ?_⟩
    · have h := polyOutputGrowthOfInput A.toPacketTuple A.evaluationMap p h_src (E_base i) C_in
        0 1 one_pos le_rfl sign j α use.requestedMainLabel w Q.derivatives
        ((polyOverlay_refines_right A.toPacketTuple A.evaluationMap p h_src).2.2.1 hw)
        z hz.1 (polyScaleOneThreshold_one_le A_base i hz (r_one hr.2))
        (fun e _ β hβ v hv => by
          rw [mul_zero, add_zero]
          have hS := (A_base.test i).geometry.scale_re_positive le_rfl hz.1
          exact ((hcol_e e).growth sign j β v (hQ hw v hv) z (by rw [polyOverlayTestRoom _ hSO]; exact hz) hzu
            ⟨hr.1, r_e e hr.2⟩ (mainDemandAt_same_backstep (A_base.test i)
              (PacketRequest.overlay_refines_right hSO) rfl (polyOperandDemand A p use β hβ))).trans
            (mul_le_mul_of_nonneg_right (hCe e) hS.le))
      rw [mul_zero, add_zero] at h
      exact h
    · have hzb := poly_entering_collar_belowSide (A_base.test i).geometry hj hzc hzd
      have h := polyOutputGrowthOfInput A.toPacketTuple A.evaluationMap p h_src (E_base i) C_in
        0 1 one_pos le_rfl sign j α use.requestedMainLabel w Q.derivatives
        ((polyOverlay_refines_right A.toPacketTuple A.evaluationMap p h_src).2.2.1 hw)
        z hzd (polyScaleOneThreshold_one_le A_base i hzb (r_one hr.2))
        (fun e _ β hβ v hv => by
          rw [mul_zero, add_zero]
          have hS := (A_base.test i).geometry.scale_re_positive le_rfl hzd
          exact ((hcol_e e).entering sign j hj β hineq v (hQ hw v hv) z
            (by rw [polyOverlayTestRoom _ hSO]; exact hzc) (by rw [polyOverlayTestRoom _ hSO]; exact hzd)
            ⟨hr.1, r_e e hr.2⟩ (mainDemandAt_same_backstep (A_base.test i)
              (PacketRequest.overlay_refines_right hSO) rfl (polyOperandDemand A p use β hβ))
            hwin).trans (mul_le_mul_of_nonneg_right (hCe e) hS.le))
      rw [mul_zero, add_zero] at h
      exact h


/-- The source part of the polynomial raw input at a given threshold. -/
structure PolySourcePart {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (H : RateThreshold m) where
  rawSources : ∀ (i : ι) (sign : Bool) (j : Fin m) (s : Bool) (α : PacketLabel m),
    RequestedSourceObject (R.overlay Q) sign j
      (PacketAtom.raw s α : PacketAtom (polyOrdinaryTerminalCore A.toPacketTuple p)) →
    ∀ word ∈ (R.overlay Q).derivatives,
    ∀ direction : DefectDirection (n + k),
    SourceDecomposition (polyEvalOfBase A.toPacketTuple A.evaluationMap p h_src (E_base i))
      sign j (PacketAtom.raw s α) word direction H
  rawSourceCount : ℕ
  rawSource_count : ∀ i sign j s α ha word hw direction,
    (rawSources i sign j s α ha word hw direction).count ≤ rawSourceCount
  rawSourcePrecision : ℝ
  rawSourcePrecision_positive : 0 < rawSourcePrecision
  rawSource_precision : ∀ i sign j s α ha word hw direction q,
    rawSourcePrecision ≤ ((rawSources i sign j s α ha word hw direction).source q).precision
  rawSource_cost_lower : ∀ i sign j s α ha word hw direction q,
    rawSourcePrecision ≤ ((rawSources i sign j s α ha word hw direction).source q).costLower
  prefactorBound : ℝ
  rawSource_prefactor : ∀ i sign j s α ha word hw direction q,
    ((rawSources i sign j s α ha word hw direction).source q).prefactor ≤ prefactorBound
  joinReserve : ℝ
  joinReserve_base : B_base.joinReserve ≤ joinReserve
  joinReserve_lt_one : joinReserve < 1
  /-- Common numerical tails of these same source functions, retaining both
  original baselines before use (04-calculus.tex:407–452). -/
  rawSource_losses : ∀ epsilon : ℝ, 0 < epsilon →
    EventuallyInFamilyThreshold A_base (fun K cut =>
      0 ≤ K ∧
      ((∀ e ∈ H.comparisons, e ∈ cut.comparisons) →
        (∀ e ∈ B_base.threshold.comparisons, e ∈ cut.comparisons) →
        ∀ i sign j s α ha word hw direction q,
          PolyTermLosses A.toPacketTuple A.evaluationMap p h_src A_base E_base i (.raw s α)
            ((rawSources i sign j s α ha word hw direction).source q)
            epsilon K B_base.joinWeight joinReserve cut))
  rawSource_base : ∀ i sign j s α ha word hw direction q,
    ((rawSources i sign j s α ha word hw direction).source q).mechanism.joinIndex = none →
    ∃ s_b : PacketSourceIndex B_base.toUniformPacketBounds,
      s_b.term.mechanism.joinIndex = none ∧ s_b.member = i ∧ s_b.sign = sign ∧ s_b.band = j ∧
      ∀ z ∈ ((A_base.test i).geometry.room sign j).domain,
        H.Ready (A_base.test i).path z.re →
        ((rawSources i sign j s α ha word hw direction).source q).value z ≠ 0 →
        z ∈ s_b.active ∧
          ((rawSources i sign j s α ha word hw direction).source q).cost z = s_b.term.cost z
  rawSource_join_base : ∀ i sign j s α ha word hw direction q (j' : Fin m),
    ((rawSources i sign j s α ha word hw direction).source q).mechanism.joinIndex = some j' →
    ∃ s_b : PacketSourceIndex B_base.toUniformPacketBounds,
      s_b.term.mechanism.joinIndex = some j' ∧ s_b.member = i ∧ s_b.sign = sign ∧ s_b.band = j ∧
      B_base.joinReserve * (s_b.term.precision * s_b.term.costLower) ≤
        joinReserve * (((rawSources i sign j s α ha word hw direction).source q).precision *
          ((rawSources i sign j s α ha word hw direction).source q).costLower) ∧
      ∀ z ∈ ((A_base.test i).geometry.room sign j).domain,
        H.Ready (A_base.test i).path z.re →
        ((rawSources i sign j s α ha word hw direction).source q).value z ≠ 0 → z ∈ s_b.active

theorem polyTerminalUseDomain_leaf (A : PacketTuple C s) (p : PacketPolynomial s)
    (u : PacketDomainUse m) (hbg : u.backgroundNode = none) (hm : u.label.1.val = m) :
    polyTerminalUseDomain A p u = (polyTerminalCoefficient A p u.sign (castLeaf u.label hm)).domain := by
  simp [polyTerminalUseDomain, hbg, dite_eq_left hm]

theorem packetLabel_eq_leaf' (α : PacketLabel m) (h : α.1.val = m) :
    α = PacketLabel.leaf m (castLeaf α h) := by
  rcases α with ⟨d, c⟩
  have hd : d = Fin.last m := Fin.ext h
  subst hd
  rfl

/-- Leaf: the leaf raws of the polynomial packet (its ordinary terminal
coefficients, polynomials in the input coefficients) have jets bounded on their
domains, uniformly over the family: the ordinary values of the tests on the band
rooms lie in the ordinary room of the request, whose closure is compact inside
the domains of the coefficients.
Source: 04-calculus.tex:245–313; 03-separation.tex:62–92. -/
theorem polyLeafRaw_bounded {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : ι) (sign : Bool) (ν : Space m),
      R.RequestedMainLabel sign (PacketLabel.leaf m ν) →
      ∀ word ∈ (R.overlay Q).derivatives, ∀ z : ℂ,
      z ∈ (polyEvalOfBase A.toPacketTuple A.evaluationMap p h_src (E_base i)).domain sign
        (PacketLabel.leaf m ν) →
      logPlusNorm (((polyEvalOfBase A.toPacketTuple A.evaluationMap p h_src (E_base i)).raw
        sign (PacketLabel.leaf m ν)).jet word z) ≤ M := by
  classical
  let Rc := polyTransitionClosure A.toPacketTuple p R
  let K := Metric.closedBall (fun j => (b j : ℂ)) (2 * polySourceRadius A.toPacketTuple p Rc)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hlargerK : (polyOrdinarySourceRoom A.toPacketTuple p Rc).larger ⊆ K :=
    polyOrdinarySourceRoom_larger_subset_closedBall A.toPacketTuple p Rc
  have hprep : (polyOrdinarySourceRequest A.toPacketTuple p Rc).Refines
      (polyPrepReq A.toPacketTuple A.evaluationMap p R) :=
    (commonSourcePreparation { A.toPacketTuple with evaluationMap := A.evaluationMap }
      (polyOrdinarySourceRequest A.toPacketTuple p Rc)).refines
  have hQK : ∀ w ∈ Q.ordinary.larger, w ∈ K := fun w hw =>
    hlargerK (hprep.2.2.2.2.2.2.2.2.2.2.2.2.1 (h_src.2.2.2.2.2.2.2.2.2.2.2.2.1 hw))
  -- the coefficient domain of a requested leaf label contains `K`
  have hKdom : ∀ (sign : Bool) (α : PacketLabel m) (hα : α.1.val = m), (sign, α) ∈ polyGrowthLabels R →
      K ⊆ (polyTerminalCoefficient A.toPacketTuple p sign (castLeaf α hα)).domain := by
    intro sign α hα hν
    unfold polyGrowthLabels displayedFactorKeys at hν
    rcases List.mem_append.mp (List.mem_toFinset.mp hν) with hl | hu
    · have hmem : polyLabelUse C (sign, α) ∈ polyTerminalSources C Rc :=
        List.mem_append_right _ (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr
          ((polyTransitionClosure_refines A.toPacketTuple p R).1 (Finset.mem_toList.mp hl)), rfl⟩)
      have h := closedBall_polySourceRadius_subset A.toPacketTuple p Rc
        (List.mem_append_left _ (List.mem_map_of_mem hmem))
      rw [polyTerminalUseDomain_leaf A.toPacketTuple p _ rfl hα] at h
      exact h
    · obtain ⟨v, hv, eq⟩ := List.mem_map.mp hu
      obtain ⟨listed, hb⟩ := List.mem_filter.mp hv
      have hnone : v.backgroundNode = none := by simpa using hb
      change (v.sign, v.label) = (sign, α) at eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      have hmem : v ∈ polyTerminalSources C Rc :=
        List.mem_append_left _ (List.mem_append_left _ listed)
      have h := closedBall_polySourceRadius_subset A.toPacketTuple p Rc
        (List.mem_append_left _ (List.mem_map_of_mem hmem))
      rw [polyTerminalUseDomain_leaf A.toPacketTuple p v hnone hα] at h
      exact h
  -- one bound per requested leaf label and word
  let f : (Bool × PacketLabel m) × List (ComplexDerivativeSlot (n + k)) → ℝ := fun x =>
    if hx : x.1 ∈ polyGrowthLabels R ∧ x.1.2.1.val = m then
      max 1 (ordinaryCoefficient_jet_bounded (k := k)
        (polyTerminalCoefficient A.toPacketTuple p x.1.1 (castLeaf x.1.2 hx.2)) hK
        (hKdom x.1.1 x.1.2 hx.2 hx.1) x.2).choose
    else 1
  have hf1 : ∀ x, 1 ≤ f x := fun x => by
    simp only [f]; split
    · exact le_max_left _ _
    · exact le_rfl
  refine ⟨∑ x ∈ (polyGrowthLabels R) ×ˢ Q.derivatives, Real.log (f x),
    Finset.sum_nonneg fun x _ => Real.log_nonneg (hf1 x), ?_⟩
  intro i sign ν hν word hw z hd
  have hlab : (sign, PacketLabel.leaf m ν) ∈ polyGrowthLabels R := mem_polyGrowthLabels hν
  have hxm : (PacketLabel.leaf m ν).1.val = m := rfl
  have hzroom : ∃ j, z ∈ ((A_base.test i).geometry.room sign j).domain := by
    have h := hd.1.1.2
    unfold polyLabelRoom at h
    split at h
    · rename_i hlt
      exact absurd hlt (by simp [PacketLabel.leaf])
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
      exact ⟨j, (A_base.test i).weaken_domain_subset
        (polyOverlay_refines_right A.toPacketTuple A.evaluationMap p h_src) hj⟩
  obtain ⟨j, hzj⟩ := hzroom
  have hordK : (A_base.test i).ordinary.value z ∈ K :=
    hQK _ ((A_base.test i).room_ordinary_range hzj).2
  have hproj : ordinaryProjection ((A_base.test i).input z) = (A_base.test i).ordinary.value z := by
    funext j'
    simp [ordinaryProjection, ordinaryProjectionCLM, PacketTest.input]
  have hraw : (polyOrdinaryTerminalCore A.toPacketTuple p).raw sign (PacketLabel.leaf m ν) =
      ordinaryLifted Tag k
        (polyTerminalCoefficient A.toPacketTuple p sign (castLeaf (PacketLabel.leaf m ν) hxm)) := by
    show polyOrdinaryTerminalRaw A.toPacketTuple p sign (PacketLabel.leaf m ν) = _
    rw [polyOrdinaryTerminalRaw, dif_pos hxm]
  let E' := polyEvalOfBase A.toPacketTuple A.evaluationMap p h_src (E_base i)
  have hdom : (A_base.test i).input z ∈ (ordinaryLifted Tag k (polyTerminalCoefficient
      A.toPacketTuple p sign (castLeaf (PacketLabel.leaf m ν) hxm))).domain
        ((E'.raw sign (PacketLabel.leaf m ν)).lift) := by
    change ordinaryProjection ((A_base.test i).input z) ∈ (polyTerminalCoefficient A.toPacketTuple p
      sign (castLeaf (PacketLabel.leaf m ν) hxm)).domain
    rw [hproj]
    exact hKdom sign _ hxm hlab hordK
  have hjet := liftedEvaluation_jet_eq_rep_of_eq hraw (E'.raw sign (PacketLabel.leaf m ν)) hd
    ((E'.raw sign (PacketLabel.leaf m ν)).lift) rfl hdom word
  have hspec := (ordinaryCoefficient_jet_bounded (k := k)
    (polyTerminalCoefficient A.toPacketTuple p sign (castLeaf (PacketLabel.leaf m ν) hxm)) hK
    (hKdom sign _ hxm hlab) word).choose_spec ((A_base.test i).input z) (by rw [hproj]; exact hordK)
  have hfx : f ((sign, PacketLabel.leaf m ν), word) = max 1 (ordinaryCoefficient_jet_bounded (k := k)
      (polyTerminalCoefficient A.toPacketTuple p sign (castLeaf (PacketLabel.leaf m ν) hxm)) hK
      (hKdom sign _ hxm hlab) word).choose := by
    simp only [f]
    rw [dif_pos ⟨hlab, hxm⟩]
  have hle : logPlusNorm ((E'.raw sign (PacketLabel.leaf m ν)).jet word z) ≤
      Real.log (f ((sign, PacketLabel.leaf m ν), word)) := by
    rw [hjet]
    unfold logPlusNorm
    refine Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) ?_
    rw [hfx]
    exact max_le_max le_rfl hspec
  refine hle.trans ?_
  exact Finset.single_le_sum (f := fun x => Real.log (f x)) (fun x _ => Real.log_nonneg (hf1 x))
    (Finset.mem_product.mpr ⟨hlab, (polyOverlay_refines_right A.toPacketTuple A.evaluationMap p h_src).2.2.1 hw⟩)

end Leaves

end Hilbert16.PacketCalculus
