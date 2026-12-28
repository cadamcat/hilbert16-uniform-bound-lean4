import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
/-! # Value-offset profiles of families of packet tests

`SelectedHistoryFamily.ValueOffsetProfile` read on a family of packet tests, before the family
is realized by selected histories, and its transfer to a selected family with the same tests. -/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint

/-- `SelectedHistoryFamily.ValueOffsetProfile`, stated on a family of packet tests.
Source: 02-flags.tex:288–336,429–487; 03-separation.tex:1146–1166,1288–1299,1335–1374;
04-calculus.tex:704–790. -/
def TestsValueOffsetProfile {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (I : ControlledPacketTests F b R ℕ)
    (x : ℕ → Space n) (center : ℕ → ℝ) : Prop :=
  ∃ φ : ℕ → OrdinaryTest 1 (0 : Space 1) R.jetOrder,
    (∀ q sign j,
      ((I.test q).geometry.room sign j).domain ⊆ (φ q).domain) ∧
    (∀ q, (φ q).start ≤ (I.test q).workingAnchor - R.backstep) ∧
    (∀ q, (φ q).value (center q : ℂ) 0 = 1) ∧
    (∀ q sign j z,
      z ∈ ((I.test q).geometry.room sign j).domain →
        ‖(φ q).value z 0‖ ≤ 2) ∧
    (∀ q z i,
      (I.test q).ordinary.value z i =
        (b i : ℂ) + (φ q).value z 0 * ((x q i : ℂ) - (b i : ℂ))) ∧
    ((∀ M : ℕ, Nonempty (OrdinaryTaylorControlData φ
      (fun q sign j => ((I.test q).geometry.room sign j).domain)
      (fun q => (I.test q).workingAnchor - R.backstep) center M)) ∧
      ScalarForwardRealControls φ (fun q => (I.test q).workingAnchor - R.backstep) ∧
      ScalarForwardRoomControls φ
        (fun q sign j => ((I.test q).geometry.room sign j).domain)
        (fun q => (I.test q).geometry.commonStart)
        (fun q => (I.test q).workingAnchor - R.backstep) ∧
      (∀ M : ℕ, OrdinaryDerivativeTaylor φ
        (fun q sign j => ((I.test q).geometry.room sign j).domain) M))

/-- A selected family whose tests are those of `I` has the value-offset profile of `I`. -/
theorem valueOffsetProfile_of_tests {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ} {R : PacketRequest m n k b}
    {S : SelectedHistoryFamily V rateConstant R} {I : ControlledPacketTests F b R ℕ}
    (hT : ∀ q, S.family.test q = I.test q) {x : ℕ → Space n} {center : ℕ → ℝ}
    (h : TestsValueOffsetProfile I x center) : S.ValueOffsetProfile x center := by
  have hfam : S.family.test = I.test := funext hT
  unfold SelectedHistoryFamily.ValueOffsetProfile
  rw [hfam]
  exact h

#print axioms valueOffsetProfile_of_tests

/-- `SelectedHistoryFamily.SlowValueOffsetProfile`, stated on a family of packet tests.
Source: 04-calculus.tex:704–790 (725–727, 751–752, 773, 782–784); 02-flags.tex:288–336,429–487;
03-separation.tex:1146–1166,1288–1299,1335–1374. -/
def TestsSlowValueOffsetProfile {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (I : ControlledPacketTests F b R ℕ)
    (x : ℕ → Space n) (center : ℕ → ℝ) : Prop :=
  ∃ φ : ℕ → OrdinaryTest 1 (0 : Space 1) R.jetOrder,
    (∀ q sign j,
      ((I.test q).geometry.room sign j).domain ⊆ (φ q).domain) ∧
    (∀ q, (φ q).start ≤ (I.test q).workingAnchor - R.backstep) ∧
    (∀ q, (φ q).value (center q : ℂ) 0 = 1) ∧
    (∀ q sign j z,
      z ∈ ((I.test q).geometry.room sign j).domain →
        ‖(φ q).value z 0‖ ≤ 2) ∧
    (∀ q z i,
      (I.test q).ordinary.value z i =
        (b i : ℂ) + (φ q).value z 0 * ((x q i : ℂ) - (b i : ℂ))) ∧
    ((∀ M : ℕ, Nonempty (OrdinaryTaylorControlData φ
      (fun q sign j => ((I.test q).geometry.room sign j).domain)
      (fun q => (I.test q).workingAnchor - R.backstep) center M)) ∧
      ScalarForwardRealControls φ (fun q => (I.test q).workingAnchor - R.backstep) ∧
      ScalarForwardRoomControls φ
        (fun q sign j => ((I.test q).geometry.room sign j).domain)
        (fun q => (I.test q).geometry.commonStart)
        (fun q => (I.test q).workingAnchor - R.backstep) ∧
      (∀ M : ℕ, OrdinaryDerivativeTaylor φ
        (fun q sign j => ((I.test q).geometry.room sign j).domain) M)) ∧
    ∀ backstep : ℝ, backstep ≤ R.backstep → ∃ (width : ℝ) (slope : ℕ → ℝ), 0 < width ∧
      Filter.Tendsto slope Filter.atTop (nhds 0) ∧
      ∀ q (z : ℂ), (I.test q).workingAnchor - backstep ≤ z.re → |z.im| < width →
        z ∈ (φ q).domain ∧ ‖deriv (φ q).value z‖ ≤ slope q

/-- A selected family whose tests are those of `I` has the slow value-offset profile of `I`. -/
theorem slowValueOffsetProfile_of_tests {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ} {R : PacketRequest m n k b}
    {S : SelectedHistoryFamily V rateConstant R} {I : ControlledPacketTests F b R ℕ}
    (hT : ∀ q, S.family.test q = I.test q) {x : ℕ → Space n} {center : ℕ → ℝ}
    (h : TestsSlowValueOffsetProfile I x center) : S.SlowValueOffsetProfile x center := by
  have hfam : S.family.test = I.test := funext hT
  unfold SelectedHistoryFamily.SlowValueOffsetProfile
  rw [hfam]
  exact h

/-- A slow value-offset profile is a value-offset profile on the same tests. -/
theorem TestsSlowValueOffsetProfile.toTestsValueOffsetProfile {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}
    {I : ControlledPacketTests F b R ℕ} {x : ℕ → Space n} {center : ℕ → ℝ}
    (h : TestsSlowValueOffsetProfile I x center) : TestsValueOffsetProfile I x center := by
  obtain ⟨φ, h1, h2, h3, h4, h5, h6, -⟩ := h
  exact ⟨φ, h1, h2, h3, h4, h5, h6⟩

#print axioms slowValueOffsetProfile_of_tests

end Hilbert16.PacketCalculus
