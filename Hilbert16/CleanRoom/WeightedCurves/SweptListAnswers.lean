import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Finite answers with native short column windows

An answered list carries its good-window estimates on the middle-third
width of the safe interval. A constant chart has these estimates on
every real input.
Source: `03-separation.tex:149–172`; `04-calculus.tex:101–127,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

/-- The chosen family of sweeps reads the ordinary room of every answer.
Its estimates need only the short window used by native columns. -/
structure ListAnswers.ShortWindows (S : ListAnswers V L G) : Prop where
  fits : ∀ a, closure (S.working a).controls.ordinary.larger ⊆ (S.good a).sweeps.near
  orders : ∀ a, (S.good a).sweeps.order ≤ (S.working a).controls.jetOrder ∧
    (S.good a).sweeps.order ≤ (S.working a).controls.taylorOrder
  reply : ∀ a {u : ℕ} (index : Fin (u + 1) → Fin v) (on : S.On a (range index)) (ι : Type)
    (A : ControlledPacketTests F b (S.working a).controls ι), A.InAngularRooms → V.carrier.Carries A →
    ∀ seed : ∀ e i, PacketFlagEvaluation (L (index e)).core ((A.withItems ((S.working a).items (index e))).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
      ListReplyWithin ((S.working a).select index) A (fun e => L (index e))
        (fun e => S.cuts a (index e) (S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on)) seed
        (fun e => G (index e)) (fun _ => (S.good a).sets δ) ((S.working a).controls.safeIntervalLength / 3)

/-- Answers without sweeps are safe on their native short windows. -/
theorem ListAnswers.shortWindows_of_empty (S : ListAnswers V L G) (empty : ∀ a, S.good a = GoodSweeps.empty V.chart) :
    S.ShortWindows where
  fits a := by rw [empty a]; exact subset_univ _
  orders a := by rw [empty a]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  reply a u index on ι A angular carried seed lifts δ positive := by
    obtain ⟨J, read, cutoff, cuts, back, grows, far, numerical, ready, columns⟩ :=
      S.reply a index on ι A angular carried seed lifts δ positive
    refine ⟨J, read, cutoff, cuts, back, grows, far, numerical, ready, ?_⟩
    intro e i t after target good
    apply columns e i t after target
    rw [empty a]
    exact ⟨by simp only [GoodSweeps.sets_empty, mem_univ],
      fun j _ _ u _ _ => by simp only [GoodSweeps.sets_empty, mem_univ]⟩

#print axioms ListAnswers.shortWindows_of_empty

end Hilbert16.CleanRoom.JointGrowth
