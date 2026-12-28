import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedWindowFrameRoom
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
/-! # The common frame lead before the analytic probe backstep -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}

/-- The frame service at the chosen representative of each reserved
working class. It serves every later backstep and allowed smaller angle
of that class.
Source: `02-flags.tex:305–336,581–634,659–697`; `04-calculus.tex:40–77,795–855`. -/
def AnalyticFrameStartsOnClasses (C : PacketCore Tag F n b)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ) (depth : RayDepth C)
    {Key : Type} (keys : Finset Key) (representative : Key → PacketRequest m n k b)
    (rooms : Key → Set (ComplexSpace n)) (jets : Key → ℕ) : Prop :=
  ∀ key ∈ keys, WindowServesRoomsWith C mark order power (rooms key) depth (jets key) (representative key)

/-- Choose the trial span, earlier step, reserve and common frame room
before the probes' working requests. The common frame lead serves each
selected request in its reserved class below the common angle ceiling.
Source: `03-separation.tex:91–112`; `04-calculus.tex:40–77,795–855`. -/
theorem exists_nativeProbeOffsets_of_frameStarts {Key : Type} {keys : Finset Key} {depth : RayDepth C}
    {representative : Key → PacketRequest m n k b} {rooms : Key → Set (ComplexSpace n)} {jets : Key → ℕ}
    (frame : AnalyticFrameStartsOnClasses C mark order power depth keys representative rooms jets)
    (opened : ∀ key ∈ keys, IsOpen (rooms key)) (contains : ∀ key ∈ keys, complexify b ∈ rooms key)
    (angularLead : Fin s → ℝ) :
    ∃ (frameLead span step reserve : ℝ) (near : Set (ComplexSpace n)) (ceiling : Fin m → ℝ),
      0 ≤ frameLead ∧ 0 < span ∧ 0 ≤ step ∧ 0 ≤ reserve ∧
      IsOpen near ∧ complexify b ∈ near ∧ (∀ j, 0 < ceiling j) ∧
      (∑ _ : Fin s, |frameLead|) ≤ step ∧ (∑ _ : Fin s, |frameLead|) < span ∧
      (∑ e : Fin s, |angularLead e|) < span ∧ span + step + 1 < reserve ∧
      ∀ (key : Fin s → Key) (working : Fin s → PacketRequest m n k b), (∀ e, key e ∈ keys) →
        (∀ e, (representative (key e)).SameBeforeCeiling (working e)) →
        (∀ e j, (working e).maximumJoinEpsilon j ≤ ceiling j) →
        ∃ side : Fin s → ℝ, ∀ e,
          WindowServesStartsAt C mark order power near (jets (key e)) (working e) (side e) frameLead := by
  obtain ⟨frameLead, near, ceiling, lead0, openNear, inNear, angle0, atClass⟩ :=
    exists_reservedWindowFrameStarts keys representative rooms jets opened contains frame
  let step : ℝ := ∑ _ : Fin s, |frameLead|
  let angular : ℝ := ∑ e : Fin s, |angularLead e|
  let span := max step angular + 1
  let reserve := span + step + 2
  have step0 : 0 ≤ step := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have early : step < span := by
    change step < max step angular + 1
    linarith only [le_max_left step angular]
  have angleEarly : angular < span := by
    change angular < max step angular + 1
    linarith only [le_max_right step angular]
  have enough : span + step + 1 < reserve := by
    change span + step + 1 < span + step + 2
    linarith
  have positive := step0.trans_lt early
  have reserve0 : 0 ≤ reserve := by
    change 0 ≤ span + step + 2
    linarith only [positive, step0]
  refine ⟨frameLead, span, step, reserve, near, ceiling, lead0, positive, step0, reserve0,
    openNear, inNear, angle0, le_rfl, early, angleEarly, enough, ?_⟩
  intro key working members classes fits
  choose side serve using fun e => atClass (key e) (members e) (working e) (classes e) (fits e)
  exact ⟨side, serve⟩

#print axioms exists_nativeProbeOffsets_of_frameStarts

end Hilbert16.CleanRoom.PositiveAnalytic
