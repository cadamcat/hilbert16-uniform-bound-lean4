import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakeningData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialStripData
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
/-! # Ordinary profiles on cofinal families of smaller rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Filter
open scoped Topology

variable {Tag Tag' : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {C' : PacketCore Tag' F n b} {R W : PacketRequest m n k b}
  {plan : ∀ Q, PlannedPacketRequest C Q} {plan' : ∀ Q, PlannedPacketRequest C' Q}
  {V : PacketAvailability C plan} {V' : PacketAvailability C' plan'} {rate rate' : ℝ}
  {S : SelectedHistoryFamily V rate W} {T : SelectedHistoryFamily V' rate' R}
  {index : ℕ → ℕ}

private def ValueOffsetProfileAt (S : SelectedHistoryFamily V rate W)
    (x : ℕ → Space n) (centers : ℕ → ℝ) (φ : ℕ → OrdinaryTest 1 (0 : Space 1) W.jetOrder) : Prop :=
  (∀ q sign j, ((S.family.test q).geometry.room sign j).domain ⊆ (φ q).domain) ∧
  (∀ q, (φ q).start ≤ (S.family.test q).workingAnchor - W.backstep) ∧
  (∀ q, (φ q).value (centers q : ℂ) 0 = 1) ∧
  (∀ q sign j z, z ∈ ((S.family.test q).geometry.room sign j).domain → ‖(φ q).value z 0‖ ≤ 2) ∧
  (∀ q z i, (S.family.test q).ordinary.value z i =
    (b i : ℂ) + (φ q).value z 0 * ((x q i : ℂ) - (b i : ℂ))) ∧
  (∀ M : ℕ, Nonempty (OrdinaryTaylorControlData φ
    (fun q sign j => ((S.family.test q).geometry.room sign j).domain)
    (fun q => (S.family.test q).workingAnchor - W.backstep) centers M)) ∧
  ScalarForwardRealControls φ (fun q => (S.family.test q).workingAnchor - W.backstep) ∧
  ScalarForwardRoomControls φ (fun q sign j => ((S.family.test q).geometry.room sign j).domain)
    (fun q => (S.family.test q).geometry.commonStart) (fun q => (S.family.test q).workingAnchor - W.backstep) ∧
  ∀ M : ℕ, OrdinaryDerivativeTaylor φ (fun q sign j => ((S.family.test q).geometry.room sign j).domain) M

private theorem valueOffsetProfileAt_onIndex
    {x : ℕ → Space n} {centers : ℕ → ℝ} {φ : ℕ → OrdinaryTest 1 (0 : Space 1) W.jetOrder}
    (profile : ValueOffsetProfileAt S x centers φ)
    (jets : R.jetOrder ≤ W.jetOrder) (backstep : R.backstep ≤ W.backstep)
    (anchors : ∀ q, (T.family.test q).workingAnchor = (S.family.test (index q)).workingAnchor)
    (starts : ∀ q, (S.family.test (index q)).geometry.commonStart ≤ (T.family.test q).geometry.commonStart)
    (rooms : ∀ q sign j, ((T.family.test q).geometry.room sign j).domain ⊆
      ((S.family.test (index q)).geometry.room sign j).domain)
    (values : ∀ q, (T.family.test q).ordinary.value = (S.family.test (index q)).ordinary.value) :
    ValueOffsetProfileAt T (x ∘ index) (centers ∘ index) (fun q => (φ (index q)).weaken jets) := by
  obtain ⟨domains, beginning, centered, size, formula, taylor, real, room, derivative⟩ := profile
  have forward (q : ℕ) :
      (S.family.test (index q)).workingAnchor - W.backstep ≤ (T.family.test q).workingAnchor - R.backstep := by
    rw [anchors q]
    exact sub_le_sub_left backstep _
  refine ⟨fun q sign j => (rooms q sign j).trans (domains (index q) sign j),
    fun q => (beginning (index q)).trans (forward q), fun q => centered (index q),
    fun q sign j z hz => size (index q) sign j z (rooms q sign j hz),
    fun q z a => (congrFun (congrFun (values q) z) a).trans (formula (index q) z a),
    ?_, ?_, ?_, ?_⟩
  · intro M
    obtain ⟨control⟩ := taylor M
    exact ⟨{
      constant := control.constant
      constant_positive := control.constant_positive
      smallJets := control.smallJets
      real_jet_bound := fun q a j order u hz past =>
        control.real_jet_bound (index q) a j order u hz ((forward q).trans past)
      positive_jet_small := fun L q a j pos order u hz past near =>
        control.positive_jet_small L (index q) a j pos order u hz ((forward q).trans past) near
      comparison := fun q sign j a u v hz past =>
        control.comparison (index q) sign j a u v (rooms q sign j hz) ((forward q).trans past) }⟩
  · intro M
    obtain ⟨control⟩ := real M
    exact ⟨{
      constant := control.constant
      constant_positive := control.constant_positive
      smallJets := control.smallJets
      real_jet_bound := fun q j order u hz past =>
        control.real_jet_bound (index q) j order u hz ((forward q).trans past)
      positive_jet_small := fun q j pos order u hz past =>
        control.positive_jet_small (index q) j pos order u hz ((forward q).trans past)
      comparison := fun q u v hz past => control.comparison (index q) u v hz ((forward q).trans past) }⟩
  · obtain ⟨strip, D, bound⟩ := room
    exact ⟨⟨fun q z hz hh => strip.forward_strip (index q) z ((starts q).trans_lt hz) hh,
      fun q sign j z hz => strip.room_width (index q) sign j z (rooms q sign j hz)⟩,
      D, fun q sign j z hz past => bound (index q) sign j z (rooms q sign j hz) ((forward q).trans past)⟩
  · intro M
    exact (derivative M).restrict index (fun _ => rfl) (fun _ => rfl) rooms le_rfl

/-- The selected value-offset profiles keep their original centers and
finite estimates on the actual smaller rooms.
Source: 03-separation.tex:91–112,1146–1166,1288–1299;
04-calculus.tex:46–77,717–785. -/
theorem SelectedHistoryFamily.valueOffsetProfile_onIndex
    {x : ℕ → Space n} {centers : ℕ → ℝ} (profile : S.ValueOffsetProfile x centers)
    (jets : R.jetOrder ≤ W.jetOrder) (backstep : R.backstep ≤ W.backstep)
    (anchors : ∀ q, (T.family.test q).workingAnchor = (S.family.test (index q)).workingAnchor)
    (starts : ∀ q, (S.family.test (index q)).geometry.commonStart ≤ (T.family.test q).geometry.commonStart)
    (rooms : ∀ q sign j, ((T.family.test q).geometry.room sign j).domain ⊆
      ((S.family.test (index q)).geometry.room sign j).domain)
    (values : ∀ q, (T.family.test q).ordinary.value = (S.family.test (index q)).ordinary.value) :
    T.ValueOffsetProfile (x ∘ index) (centers ∘ index) := by
  obtain ⟨φ, data⟩ := profile
  exact ⟨_, valueOffsetProfileAt_onIndex data jets backstep anchors starts rooms values⟩

/-- Selecting a cofinal tail and smaller rooms keeps the original scalar
profiles, including their common slow strips, at the same sample centers.
The lower request's real jet order and backward interval suffice.
Source: 03-separation.tex:91–112,1146–1166,1288–1299,1335–1374;
04-calculus.tex:46–77,717–785. -/
theorem SelectedHistoryFamily.slowValueOffsetProfile_onCofinal
    (cofinal : Tendsto index atTop atTop)
    {x : ℕ → Space n} {centers : ℕ → ℝ} (profile : S.SlowValueOffsetProfile x centers)
    (jets : R.jetOrder ≤ W.jetOrder) (backstep : R.backstep ≤ W.backstep)
    (anchors : ∀ q, (T.family.test q).workingAnchor = (S.family.test (index q)).workingAnchor)
    (starts : ∀ q, (S.family.test (index q)).geometry.commonStart ≤ (T.family.test q).geometry.commonStart)
    (rooms : ∀ q sign j, ((T.family.test q).geometry.room sign j).domain ⊆
      ((S.family.test (index q)).geometry.room sign j).domain)
    (values : ∀ q, (T.family.test q).ordinary.value = (S.family.test (index q)).ordinary.value) :
    T.SlowValueOffsetProfile (x ∘ index) (centers ∘ index) := by
  obtain ⟨φ, domains, beginning, centered, size, formula, controls, slow⟩ := profile
  have data : ValueOffsetProfileAt S x centers φ := ⟨domains, beginning, centered, size, formula, controls⟩
  obtain ⟨domains, beginning, centered, size, formula, controls⟩ :=
    valueOffsetProfileAt_onIndex data jets backstep anchors starts rooms values
  refine ⟨_, domains, beginning, centered, size, formula, controls, ?_⟩
  · intro back fit
    obtain ⟨width, slope, pos, vanish, bound⟩ := slow back (fit.trans backstep)
    exact ⟨width, slope ∘ index, pos, vanish.comp cofinal, fun q z past height =>
      bound (index q) z ((anchors q) ▸ past) height⟩

/-- The same ordinary functions on the retained strips preserve their
slow derivative bounds at each of the cofinally selected anchors.
Source: 03-separation.tex:1146–1166,1288–1299; 04-calculus.tex:704–790. -/
theorem SelectedHistoryFamily.slowStrips_onCofinal
    (cofinal : Tendsto index atTop atTop) (slow : S.SlowStrips)
    (backstep : R.backstep ≤ W.backstep)
    (anchors : ∀ q, (T.family.test q).workingAnchor = (S.family.test (index q)).workingAnchor)
    (domains : ∀ q, (S.family.test (index q)).ordinary.domain ⊆ (T.family.test q).ordinary.domain)
    (values : ∀ q, (T.family.test q).ordinary.value = (S.family.test (index q)).ordinary.value) :
    T.SlowStrips := by
  intro back fit
  obtain ⟨width, slope, pos, vanish, bound⟩ := slow back (fit.trans backstep)
  refine ⟨width, slope ∘ index, pos, vanish.comp cofinal, fun q z past height => ?_⟩
  rw [anchors q] at past
  obtain ⟨inside, rate⟩ := bound (index q) z past height
  exact ⟨domains q inside, values q ▸ rate⟩

#print axioms SelectedHistoryFamily.valueOffsetProfile_onIndex
#print axioms SelectedHistoryFamily.slowValueOffsetProfile_onCofinal
#print axioms SelectedHistoryFamily.slowStrips_onCofinal

end Hilbert16.Blueprint
