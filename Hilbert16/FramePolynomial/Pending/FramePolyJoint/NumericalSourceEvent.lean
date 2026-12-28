import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FiniteNumericalEvents
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CompleteSourceData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.InheritedSources
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointNormalization
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalFactorData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalFactorLoss
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalSourceData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.OriginalSourceOrigins
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.PreparationData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawSources
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Sources
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.UniformBounds
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Numerical loss events on one polynomial source witness

Source: 03-separation.tex:174–204; 04-calculus.tex:407–452.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

private theorem numericalEventAnd
    {Q : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b Q ι}
    {P Q' : ℝ → RateThreshold m → Prop}
    (hP : EventuallyInFamilyThreshold T P) (hQ : EventuallyInFamilyThreshold T Q') :
    EventuallyInFamilyThreshold T (fun K H => P K H ∧ Q' K H) := by
  rcases hP with ⟨c, H, hc, hP⟩
  rcases hQ with ⟨d, G, hd, hQ⟩
  refine ⟨max c d, ⟨H.comparisons ++ G.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hc e he
    · exact hd e he
  · intro K L hK hL
    exact ⟨hP K L ((le_max_left _ _).trans hK)
      (fun e he => hL e (List.mem_append_left _ he)),
      hQ K L ((le_max_right _ _).trans hK)
      (fun e he => hL e (List.mem_append_right _ he))⟩

private theorem numericalBoundsCastCore
    {D : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {T : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation D (T.test i)}
    (h : D = C) (B : DifferentiatedPacketBounds T E) {eta c : ℝ} {H : RateThreshold m}
    (hB : NumericalSourceLossBounds T E B.toUniformPacketBounds B.fixedSourceLossData eta c H) :
    NumericalSourceLossBounds T (fun i => evaluationCastCore h (E i))
      (boundsCastCore h B).toUniformPacketBounds (boundsCastCore h B).fixedSourceLossData
      eta c H := by
  subst D
  exact hB

private def numericalCutoffIdentifier {D : PacketCore Tag F n b} {j : Fin m} :
    SourceMechanism D j → Option D.Cutoff
  | .cutoff c _ _ _ _ _ _ => some c
  | .join _ _ => none

private theorem numericalCutoffIdentifier_heq {D : PacketCore Tag F n b} {j l : Fin m}
    (hjl : j = l) {mu : SourceMechanism D j} {nu : SourceMechanism D l}
    (h : HEq mu nu) : numericalCutoffIdentifier mu = numericalCutoffIdentifier nu := by
  subst l
  exact congrArg numericalCutoffIdentifier (eq_of_heq h)

private theorem numericalRuleLossOfOrigin {C₁ C₂ : PacketCore Tag F n b}
    {R₁ R₂ : PacketRequest m n k b} {ι : Type}
    {T₁ : ControlledPacketTests F b R₁ ι} {T₂ : PacketTest F n b R₂}
    {E₁ : ∀ i, PacketEvaluation C₁ (T₁.test i)} {E₂ : PacketEvaluation C₂ T₂}
    (B₁ : DifferentiatedPacketBounds T₁ E₁)
    {eta c epsilon K : ℝ} {H : RateThreshold m}
    (hB : NumericalSourceLossBounds T₁ E₁ B₁.toUniformPacketBounds B₁.fixedSourceLossData eta c H)
    (heta : eta ≤ epsilon) (hc : c ≤ K)
    (src : PacketSourceIndex B₁.toUniformPacketBounds) {sign : Bool} {j : Fin m}
    {G : RateThreshold m} (t : PacketSource E₂ sign j G) (f : C₁.Cutoff → C₂.Cutoff)
    (hband : src.band = j)
    (hmech : HEq t.mechanism (frameMechanismMap (D := C₂) f src.term.mechanism))
    (hcost : t.cost = src.term.cost)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R₁.derivatives)
    (z : ℂ) (hz : z ∈ src.active) (hready : H.Ready (T₁.test src.member).path z.re)
    (hjet : ∀ cut, (E₂.cutoff (f cut)).jet word z = ((E₁ src.member).cutoff cut).jet word z)
    (cut : C₂.Cutoff) (r : Fin m) (hr : r < j) (hd : r ∉ Set.range F.freeNode)
    (hl : ∀ l, l < j → F.coefficient r l = 0) (cos : Option (Fin m))
    (hcos : ∀ l, cos = some l → j ≤ l)
    (hterm : t.mechanism = .cutoff cut r hr hd hl cos hcos) :
    logPlusNorm ((E₂.cutoff cut).jet word z) ≤ epsilon * t.cost z + K := by
  have hid := numericalCutoffIdentifier_heq hband.symm hmech
  rw [hterm] at hid
  cases hm : src.term.mechanism with
  | cutoff cut₀ r₀ hr₀ hd₀ hl₀ cos₀ hcos₀ =>
    have heq : cut = f cut₀ := Option.some.inj (by
      simpa only [hm, frameMechanismMap, numericalCutoffIdentifier] using hid)
    rw [heq, hjet cut₀, hcost]
    exact (hB.cutoff_rule_loss src cut₀ r₀ hr₀ hd₀ hl₀ cos₀ hcos₀ hm word hw z hz hready).trans
      (add_le_add (mul_le_mul_of_nonneg_right heta
        (src.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2).le) hc)
  | join r₀ hr₀ => simp [hm, frameMechanismMap, numericalCutoffIdentifier] at hid

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) (hRO : R.Refines O) {ι : Type}
  (T : ControlledPacketTests F b O ι) {u : ℕ} (Z : Fin u → FrameAtom C)
  (seed : ∀ e i, PacketEvaluation (Z e).core
    ((T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl).test i))
  (B : FrameEstimates (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) u Z seed
    (fun _ _ _ _ => True))
  (c₀ : Fin u) (hc₀ : (Z c₀).core = C)
  (inp : Fin s → Fin u) (hinp : ∀ e, (Z (inp e)).core = A.core e)
  (hseed : ∀ x i sign j, (seed x i).lift sign j = (seed c₀ i).lift sign j)

local notation "Output" => frameRawOutput A p R X O hsrc hXO hRO T
  (frameJointContext B c₀ hc₀) (frameJointInputs A B inp hinp)
  (frameJointInputBands A B c₀ hc₀ inp hinp hseed)
local notation "Tout" => T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl
local notation "Prep" => FrameJointPreparation A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed

local notation "Uniform" => frameJointUniformBounds A p R X O hsrc hXO hRO T Z seed B
  c₀ hc₀ inp hinp hseed
local notation "FixedData" => frameJointFixedSourceLossData A p R X O hsrc hXO hRO T Z seed B
  c₀ hc₀ inp hinp hseed

private theorem numericalSourceRule (P : Prep) {eta c epsilon K : ℝ} {H : RateThreshold m}
    (hown : ∀ e, NumericalSourceLossBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl)
      (B.evaluation e) (B.bounds e).toUniformPacketBounds (B.bounds e).fixedSourceLossData eta c H)
    (heta : eta ≤ epsilon) (hc : c ≤ K)
    (src : PacketSourceIndex (Uniform P))
    (cut : (framePolyCore A p).Cutoff) (r : Fin m) (hr₀ : r < src.band)
    (hd : r ∉ Set.range F.freeNode) (hl : ∀ l, l < src.band → F.coefficient r l = 0)
    (cos : Option (Fin m)) (hcos : ∀ l, cos = some l → src.band ≤ l)
    (hmech : src.term.mechanism = .cutoff cut r hr₀ hd hl cos hcos)
    (v : List (ComplexDerivativeSlot (n + k))) (hvword : v ∈ (R.frameOverlay O).derivatives)
    (z : ℂ) (hz : z ∈ src.active) (hrH : H.Ready (T.test src.member).path z.re) :
    logPlusNorm (((Output src.member).cutoff cut).jet v z) ≤ epsilon * src.term.cost z + K := by
  have hRX : (R.frameOverlay O).Refines (X.frameOverlay O) :=
    PacketRequest.frameOverlay_mono_left O
      (((polyTransitionClosure_refines A p R).trans
        (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc)
  rcases P.sources.origin src.member src.sign src.band src.atom src.requested
      src.word src.word_requested src.direction src.index with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hact := t.active_origin z (PacketSourceIndex.mem_room_of_mem_active hz)
      (PacketSourceIndex.ready_of_mem_active hz) (by rw [ht]; exact hz.2)
    have hB := numericalBoundsCastCore (hinp t.inputIdx) (B.bounds (inp t.inputIdx)) (hown _)
    have h := numericalRuleLossOfOrigin (frameJointInputBounds A B inp hinp t.inputIdx)
      hB heta hc t.origin t.term (fun cut => Sum.inr ⟨t.inputIdx, cut⟩)
      t.band_eq t.mechanism_eq t.cost_eq v (hRX.2.2.1 hvword) z hact
      (by rw [t.member_eq]; exact hrH)
      (fun cut => by
        change ((frameJointInputs A B inp hinp t.inputIdx src.member).cutoff cut).jet v z =
          ((frameJointInputs A B inp hinp t.inputIdx t.origin.member).cutoff cut).jet v z
        rw [t.member_eq])
      cut r hr₀ hd hl cos hcos (by rw [ht]; exact hmech)
    simpa only [ht, PacketSourceIndex.term, frameJointUniformBounds] using h
  · have hact := t.active_origin z (PacketSourceIndex.mem_room_of_mem_active hz)
      (PacketSourceIndex.ready_of_mem_active hz) (by rw [ht]; exact hz.2)
    have hB := numericalBoundsCastCore hc₀ (B.bounds c₀) (hown c₀)
    have h := numericalRuleLossOfOrigin (boundsCastCore hc₀ (B.bounds c₀))
      hB heta hc t.origin t.term Sum.inl t.band_eq t.mechanism_eq t.cost_eq
      v (hRX.2.2.1 hvword) z hact
      (by rw [t.member_eq]; exact hrH)
      (fun cut => by
        change ((frameJointContext B c₀ hc₀ src.member).cutoff cut).jet v z =
          ((frameJointContext B c₀ hc₀ t.origin.member).cutoff cut).jet v z
        rw [t.member_eq])
      cut r hr₀ hd hl cos hcos (by rw [ht]; exact hmech)
    simpa only [ht, PacketSourceIndex.term, frameJointUniformBounds] using h

private theorem numericalAt (P : Prep) {eta c epsilon K : ℝ} {H : RateThreshold m}
    (heta : eta ≤ epsilon) (hc : c ≤ K)
    (hown : ∀ e, NumericalSourceLossBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl)
      (B.evaluation e) (B.bounds e).toUniformPacketBounds (B.bounds e).fixedSourceLossData eta c H)
    (hcross : ∀ e e' (src : PacketSourceIndex (B.bounds e').toUniformPacketBounds),
      CrossLossAt (B.bounds e) src H eta c (B.crossJoinWeight e e'))
    (hcut : ∀ i sign j z cost, 0 ≤ cost →
      z ∈ ((T.test i).geometry.room sign j).domain →
      (∀ e, LossFactorsAt (B.bounds e) eta c i sign j z cost) →
      FramePolyNumericalLossFactorsAt A p (T := Tout) Output epsilon K i sign j z cost)
    (hjoin : ∀ i sign j z,
      (∀ e, JoinLossFactorsAt (B.bounds e) eta c P.w i sign j z) →
      FramePolyNumericalJoinFactorsAt A p Tout Output epsilon K P.w i sign j z) :
    NumericalSourceLossBounds Tout Output (Uniform P) (FixedData P) epsilon K H := by
  have room (src : PacketSourceIndex (Uniform P)) {z : ℂ} (hz : z ∈ src.active) :
      z ∈ ((T.test src.member).geometry.room src.sign src.band).domain :=
    (T.test src.member).weaken_domain_subset (PacketRequest.frameOverlay_refines_right hRO)
      (PacketSourceIndex.mem_room_of_mem_active hz)
  have horigin (src : PacketSourceIndex (Uniform P)) :
      ∃ (e : Fin u) (old : PacketSourceIndex (B.bounds e).toUniformPacketBounds),
        old.member = src.member ∧ old.sign = src.sign ∧ old.band = src.band ∧
        src.term.mechanism.joinIndex = old.term.mechanism.joinIndex ∧
        src.term.cost = old.term.cost ∧ (∀ z ∈ src.active, z ∈ old.active) := by
    obtain ⟨e, old, hm, hs, hb, hj, hcost, _, _, hact⟩ :=
      frameJointSource_original A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
        P.sources src.member src.sign src.band src.atom src.requested
        src.word src.word_requested src.direction src.index
    exact ⟨e, old, hm, hs, hb, hj, hcost, fun z hz => hact z (room src hz)
      (PacketSourceIndex.ready_of_mem_active hz) hz.2⟩
  have hcutoff (src : PacketSourceIndex (Uniform P))
      (hn : src.term.mechanism.joinIndex = none) (z : ℂ) (hz : z ∈ src.active)
      (hr : H.Ready (T.test src.member).path z.re) :
      FramePolyNumericalLossFactorsAt A p (T := Tout) Output epsilon K
        src.member src.sign src.band z (src.term.cost z) := by
    obtain ⟨e', old, hm, hs, hb, hj, hcost, hact⟩ := horigin src
    apply hcut src.member src.sign src.band z (src.term.cost z)
      (src.term.cost_positive z (PacketSourceIndex.mem_room_of_mem_active hz)
        (PacketSourceIndex.ready_of_mem_active hz) hz.2).le (room src hz)
    intro e
    have h := (hcross e e' old).1 (hj.symm.trans hn) z (hact z hz)
      (by rw [hm]; exact hr)
    simpa only [LossFactorsAt, hm, hs, hb, hcost] using h
  have hjoined (src : PacketSourceIndex (Uniform P)) (j : Fin m)
      (hj : src.term.mechanism.joinIndex = some j) (z : ℂ) (hz : z ∈ src.active)
      (hr : H.Ready (T.test src.member).path z.re) :
      FramePolyNumericalJoinFactorsAt A p Tout Output epsilon K P.w
        src.member src.sign j z := by
    obtain ⟨e', old, hm, hs, hb, hidx, _, hact⟩ := horigin src
    apply hjoin src.member src.sign j z
    intro e
    have h := (hcross e e' old).2 j (hidx.symm.trans hj) z (hact z hz)
      (by rw [hm]; exact hr)
    have hw : JoinLossFactorsAt (B.bounds e) eta c P.w old.member old.sign j z := by
      refine ⟨?_, h.2.1, h.2.2⟩
      intro r hr hb word hv hz'
      have hscale := ((T.test old.member).geometry.scale_re_positive le_rfl
        ((T.test old.member).weaken_domain_subset (PacketRequest.frameOverlay_refines_right hXO) hz'.1)).le
      exact (h.1 r hr hb word hv hz').trans
        (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right (P.weight_dominates e e') hscale) le_rfl) le_rfl)
    simpa only [hm, hs] using hw
  refine {
    cost_large := ?_
    cutoff_raw_loss := ?_
    cutoff_background_raw_loss := ?_
    cutoff_background_loss := ?_
    cutoff_rule_loss := ?_
    cutoff_normalization_loss := ?_
    cutoff_scale_loss := ?_
    join_normalization_loss := ?_
    later_join_normalization_loss := ?_
    join_factor_loss := ?_ }
  · intro src z hz hr
    obtain ⟨e, old, hm, _, _, _, hcost, hact⟩ := horigin src
    have h := (hown e).cost_large old z (hact z hz) (by rw [hm]; exact hr)
    rw [← hcost] at h
    exact h.trans (mul_le_mul_of_nonneg_right heta
      (src.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2).le)
  · intro src hn sign alpha word hw z hz hr ha hd
    exact (hcutoff src hn z hz hr).1 sign alpha ha word hw hd
  · intro src hn sign j alpha l ha word hw z hz hr use hd
    exact (hcutoff src hn z hz hr).2.1 sign j alpha l ha word hw use hd
  · intro src hn l word hw z hz hr
    exact (hcutoff src hn z hz hr).2.2.1 l word hw
  · intro src cut r hr hd hl cos hcos hmech word hw z hz hready
    exact numericalSourceRule A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
      P hown heta hc src cut r hr hd hl cos hcos hmech word hw z hz hready
  · intro src hn r hr hb word hw z hz hready
    exact (hcutoff src hn z hz hready).2.2.2 r hr hb word hw
  · intro src hn sign j l hjl z hz hr hd
    obtain ⟨e, old, hm, _, _, hj, hcost, hact⟩ := horigin src
    have h := (hown e).cutoff_scale_loss old (hj.symm.trans hn) sign j l hjl z
      (hact z hz) (by rw [hm]; exact hr) (by rw [hm]; exact hd)
    change |(((T.test old.member).geometry.determination sign j).scale l z).re| +
      logPlusNorm (((T.test old.member).geometry.determination sign j).scale l z) ≤
        eta * old.term.cost z + c at h
    rw [← hcost, hm] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right heta
      (src.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2).le) hc)
  · intro src j hj r hr hb word hw z hz hready hcollar
    exact (hjoined src j hj z hz hready).1 r hr hb word hw hcollar
  · intro src j hj r hr hb word hw z hz hready hdom
    exact (hjoined src j hj z hz hready).2.1 r hr hb word hw hdom
  · intro src j hj z hz hready
    exact (hjoined src j hj z hz hready).2.2

/-- At one fixed cut the actual source origins transfer all numerical
source losses of a prepared polynomial. The affine factors are chosen
before the numerical level, cut and original own and pair losses.
Source: 03-separation.tex:174–205; 04-calculus.tex:407–429. -/
theorem frameJointNumericalSourceLossAt (P : Prep) :
    ∃ kappa offset : ℝ, 1 ≤ kappa ∧ 0 ≤ offset ∧
      ∀ eta c K : ℝ, 0 ≤ eta → 0 ≤ c → kappa * c + offset ≤ K → ∀ H : RateThreshold m,
        (∀ e, NumericalSourceLossBounds (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl)
          (B.evaluation e) (B.bounds e).toUniformPacketBounds (B.bounds e).fixedSourceLossData eta c H) →
        (∀ e e' (src : PacketSourceIndex (B.bounds e').toUniformPacketBounds),
          CrossLossAt (B.bounds e) src H eta c (B.crossJoinWeight e e')) →
        NumericalSourceLossBounds Tout Output (Uniform P) (FixedData P) (kappa * eta) K H := by
  obtain ⟨kappa, offset, hkappa, hoffset, hcut, hjoin⟩ :=
    frameJointNumericalFactorLoss_exists A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
  refine ⟨kappa, offset, hkappa, hoffset, ?_⟩
  intro eta c K heta hc hK H hown hcross
  have he : eta ≤ kappa * eta := le_mul_of_one_le_left heta hkappa
  have hcK : c ≤ K := ((le_mul_of_one_le_left hc hkappa).trans (le_add_of_nonneg_right hoffset)).trans hK
  apply numericalAt A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
    P he hcK hown hcross
  · intro i sign j z cost hcost hz hin
    have h := hcut eta c heta hc i sign j z cost hcost hz (hin c₀)
      (fun e => hin (inp e))
    have hb : (kappa * eta) * cost + (kappa * c + offset) ≤ (kappa * eta) * cost + K :=
      add_le_add le_rfl hK
    exact ⟨fun s a ha word hw hd => (h.1 s a ha word hw hd).trans hb,
      fun s j a l ha word hw use hd => (h.2.1 s j a l ha word hw use hd).trans hb,
      fun l word hw => (h.2.2.1 l word hw).trans hb,
      fun r hr hj word hw => (h.2.2.2 r hr hj word hw).trans hb⟩
  · intro i sign j z hin
    have h := hjoin eta c heta hc i sign j z P.w (hin c₀)
      (fun e => hin (inp e))
    refine ⟨?_, ?_, h.2.2.mono (add_le_add le_rfl hK)⟩
    · intro r hr hb word hw hz
      exact (h.1 r hr hb word hw hz).trans (add_le_add le_rfl hK)
    · intro r hr hj word hw hz
      exact (h.2.1 r hr hj word hw hz).trans (add_le_add le_rfl hK)

/- Fix the affine numerical factor coefficients before epsilon, then use eta=epsilon/kappa.
Combine every original own/cross event at eta, retaining BOTH baselines and P.threshold.
For each SAME output source use its product/inherited origin, costs and active-point link.
Transport the actual cutoff injection/rule and scales from its own event; use cross
factors and the affine estimate for the other fields, preserving the current join weight. -/
/-- All ten numerical loss clauses hold on the same already fixed polynomial sources
and normalizations. Source: 03-separation.tex:174–204; 04-calculus.tex:407–452. -/
theorem frameJointNumericalSourceLossEvent (P : Prep) :
    FixedSourceLossEvent Tout Output (Uniform P) (FixedData P) := by
  classical
  obtain ⟨kappa, offset, hkappa, hoffset, transfer⟩ :=
    frameJointNumericalSourceLossAt A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P
  have hkpos : 0 < kappa := lt_of_lt_of_le zero_lt_one hkappa
  intro epsilon hepsilon
  let eta := epsilon / kappa
  have heta : 0 < eta := div_pos hepsilon hkpos
  have hke : kappa * eta = epsilon := by
    dsimp only [eta]
    field_simp [hkpos.ne']
  have hevents := frameEventuallyInFamilyThreshold_finite
    (fun ee : Fin u × Fin u => fun c H =>
      (0 ≤ c ∧ ((∀ e ∈ (B.bounds ee.1).threshold.comparisons, e ∈ H.comparisons) →
        NumericalSourceLossBounds
          (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl)
          (B.evaluation ee.1) (B.bounds ee.1).toUniformPacketBounds
          (B.bounds ee.1).fixedSourceLossData eta c H)) ∧
      (0 ≤ c ∧ ((∀ e ∈ (B.bounds ee.1).threshold.comparisons, e ∈ H.comparisons) →
        (∀ e ∈ (B.bounds ee.2).threshold.comparisons, e ∈ H.comparisons) →
        ∀ src : PacketSourceIndex (B.bounds ee.2).toUniformPacketBounds,
          CrossLossAt (B.bounds ee.1) src H eta c (B.crossJoinWeight ee.1 ee.2))))
    (fun ee => numericalEventAnd ((B.bounds ee.1).sourceLossEvent eta heta)
      (B.cross_loss ee.1 ee.2 eta heta))
  rcases hevents with ⟨c₀', H₀, hH₀, htail⟩
  let c := max c₀' 0
  have hc : 0 ≤ c := le_max_right _ _
  have hcc : c ≤ kappa * c + offset := by
    have h := mul_le_mul_of_nonneg_right hkappa hc
    linarith
  let bases := (List.finRange u).flatMap (fun e => (B.bounds e).threshold.comparisons)
  refine ⟨kappa * c + offset,
    ⟨H₀.comparisons ++ (B.commonThreshold.comparisons ++
      (bases ++ P.threshold.comparisons))⟩, ?_, ?_⟩
  · intro e he
    simp only [List.mem_append] at he
    rcases he with he | he | he | he
    · exact hH₀ e he
    · exact B.common_threshold_expressions e he
    · rcases List.mem_flatMap.mp he with ⟨e', _, he'⟩
      exact (B.bounds e').threshold_expressions e he'
    · exact P.threshold_expressions e he
  · intro K H hK hH
    have hinput (e : Fin u) :
        ∀ t ∈ (B.bounds e).threshold.comparisons, t ∈ H.comparisons := by
      intro t ht
      apply hH t
      exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, by simp, ht⟩)))
    have hinputtail := htail c H (le_max_left _ _)
      (fun e he => hH e (List.mem_append_left _ he))
    have hown (e : Fin u) := (hinputtail (e, e)).1.2 (hinput e)
    have hcross (e e' : Fin u) := (hinputtail (e, e')).2.2 (hinput e) (hinput e')
    have hcK : c ≤ K := hcc.trans hK
    refine ⟨hc.trans hcK, fun _ => ?_⟩
    have atCut := transfer eta c K heta.le hc hK H hown hcross
    rwa [hke] at atCut

#print axioms frameJointNumericalSourceLossAt
#print axioms frameJointNumericalSourceLossEvent

end Hilbert16.FramePolynomial
