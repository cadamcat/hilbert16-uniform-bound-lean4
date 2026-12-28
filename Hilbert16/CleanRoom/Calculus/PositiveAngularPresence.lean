import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Presence of the zero-prefix raws on a response

A response which is started and ready at the forward targets of a common far threshold keeps, at the targets of one
more numerical threshold, the old window up to its own working anchor, so it covers its demands there. The zero-prefix
labels and the fringe uses of the next zero prefixes are demands of the working request, so the zero-prefix raws are
present on the usable bands and the next one on the owning fringe. The response may narrow the family and move its
working anchors; a request with an earlier backstep reads the same targets.
Source: `03-separation.tex:91–147`; `04-calculus.tex:40–77,101–109,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- A response reads the same rate expressions on its paths as the family it answers.
Source: `03-separation.tex:93–109`. -/
theorem _root_.Hilbert16.Blueprint.FlagPacketResponse.eval_eq (O : FlagPacketResponse A seed) (i : ι)
    (e : RateExpression m) (u : ℝ) : e.eval (O.family.test i).path u = e.eval (A.test i).path u := by
  obtain ⟨_, hlog, _, _, ha, _⟩ := O.same_inputs i
  induction e <;> simp only [RateExpression.eval, FreePath.rate, FreePath.scale, hlog, ha, *]

/-- A threshold is ready on a path of the response exactly when it is ready on the path of the family. -/
theorem _root_.Hilbert16.Blueprint.FlagPacketResponse.ready_iff (O : FlagPacketResponse A seed) (i : ι)
    (H : RateThreshold m) (u : ℝ) : H.Ready (O.family.test i).path u ↔ H.Ready (A.test i).path u := by
  constructor
  · intro h e he
    rw [← O.eval_eq i e.1 u]
    exact h e he
  · intro h e he
    rw [O.eval_eq i e.1 u]
    exact h e he

/-- The response has the reference logarithms of the family. -/
theorem _root_.Hilbert16.Blueprint.FlagPacketResponse.referenceLog_eq (O : FlagPacketResponse A seed) (i : ι) :
    (O.family.test i).path.referenceLog = (A.test i).path.referenceLog :=
  (O.same_inputs i).2.1.symm

/-- Readiness of a response at the targets of a threshold passes to a larger threshold. -/
theorem ResponseAtTargets.append {O : FlagPacketResponse A seed} {far : RateThreshold m}
    (h : ResponseAtTargets O far) (far' : RateThreshold m) :
    ResponseAtTargets O ⟨far.comparisons ++ far'.comparisons⟩ :=
  fun i z target => h i z target.left

/-- Readiness at the forward targets of the request gives readiness at the targets from an earlier backstep.
Source: `04-calculus.tex:40–43`. -/
theorem ResponseAtTargets.from_backstep {back : ℝ} (smaller : back ≤ R.backstep) {O : FlagPacketResponse A seed}
    {far : RateThreshold m} (h : ResponseAtTargets O far) : ResponseAtTargetsFrom back O far := by
  intro i z target
  obtain ⟨starts, ready⟩ := h i z (target.forward smaller)
  exact ⟨fun late => starts (by linarith), ready⟩

/-- A response started and ready at the targets of a common far threshold has, at the targets of one larger common
threshold, the point in its own window, even where it has moved its working anchor.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,101–122`. -/
theorem exists_response_window (O : FlagPacketResponse A seed) {far : RateThreshold m} (common : CommonFar A far)
    (ready : ResponseAtTargets O far) :
    ∃ far' : RateThreshold m, CommonFar A far' ∧ ResponseAtTargets O far' ∧
      ∀ i z, ForwardTarget A far' i z → (O.family.test i).workingAnchor - R.backstep ≤ z.re := by
  obtain ⟨cut, numerical, window⟩ := ready.numerical_seed_window O common
  exact ⟨⟨far.comparisons ++ cut.comparisons⟩, common.append numerical, ready.append _,
    fun i z target => window i z.re ⟨target.1, target.right.2.2⟩⟩

/-- A response covers its demands at the targets where it is ready and which lie in its own window. -/
theorem _root_.Hilbert16.Blueprint.FlagPacketResponse.cover_of_window (O : FlagPacketResponse A seed) {far : RateThreshold m}
    (ready : ResponseAtTargets O far) {i : ι} {z : ℂ} (target : ForwardTarget A far i z)
    (window : (O.family.test i).workingAnchor - R.backstep ≤ z.re) :
    (O.family.test i).CoverAt (O.evaluation i).domain (O.evaluation i).backgroundRawDomain z :=
  O.bounds.coverage i z ⟨window, (ready i z target).2⟩

/-- A response started and ready at the targets of a common far threshold covers its demands at the targets of one
larger common threshold. Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,101–122`. -/
theorem exists_response_cover (O : FlagPacketResponse A seed) {far : RateThreshold m} (common : CommonFar A far)
    (ready : ResponseAtTargets O far) :
    ∃ far' : RateThreshold m, CommonFar A far' ∧ ResponseAtTargets O far' ∧
      ∀ i z, ForwardTarget A far' i z →
        (O.family.test i).CoverAt (O.evaluation i).domain (O.evaluation i).backgroundRawDomain z := by
  obtain ⟨far', common', ready', window⟩ := exists_response_window O common ready
  exact ⟨far', common', ready', fun i z target => O.cover_of_window ready' target (window i z target)⟩

/-- The zero-prefix raws of a response are present on the usable bands, and the next ones on the owning fringe, at
the forward targets of one common far threshold. Source: `04-calculus.tex:40–77,101–109,494–537`. -/
theorem zeroPrefixPresence_of_reply (O : FlagPacketResponse A seed)
    (forward : ∃ H : RateThreshold m, CommonFar A H ∧ ResponseAtTargets O H)
    (labels : ∀ sign (j : Fin m), (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ R.labels)
    (uses : ∀ sign (j : Fin m) (h : j.val + 1 < m),
      ({sign := sign, label := ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩,
        backgroundNode := none, owner := j, region := .fringe} : PacketDomainUse m) ∈ R.domainUses) :
    ZeroPrefixPresence O := by
  obtain ⟨H, common, ready⟩ := forward
  obtain ⟨far, common', ready', cover⟩ := exists_response_cover O common ready
  refine ⟨far, common', ready', fun i sign j z hz target => ?_,
    fun i sign j z hz target h => ?_⟩
  · exact (cover i z target).1 _ _ (.inl ⟨j, 0, rfl, labels sign j, hz⟩)
  · exact (cover i z target).1 _ _
      (.inr ⟨_, uses sign j h, rfl, rfl, rfl, .inr (.inl ⟨rfl, rfl⟩), hz⟩)

#print axioms Hilbert16.Blueprint.FlagPacketResponse.ready_iff
#print axioms ResponseAtTargets.from_backstep
#print axioms exists_response_window
#print axioms exists_response_cover
#print axioms zeroPrefixPresence_of_reply

end Hilbert16.CleanRoom
