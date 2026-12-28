import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PlainWindowBandReads
import Hilbert16.CleanRoom.Calculus.PlainWindowReadAssembly
import Hilbert16.CleanRoom.Calculus.PreparedWindowBandSeams
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledScalarGaps
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.RequestRooms.AngularRooms
/-! # The common ordinary room for scalar zero-prefix estimates

Use the equation readings at weight zero. At each finite order the
frame lead is fixed from the selected representatives, before the
final distance of the shorter reference is known.
Source: `03-separation.tex:91–147`, `04-calculus.tex:46–77,494–537,540–605,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint JointGrowth

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}

def CommonPlainWindows (K : Fin s → PacketCore Tag F n b) (V : ServedChart C) : Prop :=
  ∃ (U : Set (ComplexSpace n)) (cap : Fin m → ℝ),
    IsOpen U ∧ Blueprint.complexify b ∈ U ∧ (∀ j, 0 < cap j) ∧
    ∀ N : ℕ, ∃ (step lead : ℝ) (jets : ℕ), 0 ≤ step ∧ 0 ≤ lead ∧
      ∀ back : ℝ, ∃ (R : PacketRequest m n k b) (side : ℝ), back < R.backstep ∧
        (∀ word : List (ComplexDerivativeSlot (n + k)), word.length ≤ N → word ∈ R.derivatives) ∧
        PlainWindowBandReadsIn V.chart V.mark V.order V.power K R side step cap jets U lead

set_option maxHeartbeats 3200000 in
theorem commonPlainWindows (K : Fin s → PacketCore Tag F n b) (fixed : CommonFrameRooms V near)
    (background : ∀ e, (K e).background = V.chart.background)
    (logarithm : ∀ e, (K e).logarithm = V.chart.logarithm)
    (gaps : ∀ e, CommonGapSelections (K e) V) (shape : LeftSlack.BlockShape F) :
    CommonPlainWindows K V := by
  classical
  obtain ⟨real, _, ray, upper, upper0, through⟩ := fixed
  obtain ⟨cap, pos, U, below, opened, centre, plans⟩ := jointGapSelections_of_gaps gaps upper upper0
  refine ⟨U ∩ near, fun j => cap j / 4, opened.inter real.opened, ⟨centre, real.contains⟩,
    fun j => div_pos (pos j) four_pos, fun N => ?_⟩
  obtain ⟨paid, model, lead, lead0, select⟩ := plans N
  let key (e : Fin s) := { model e with maximumJoinEpsilon := cap, maximumJoinEpsilon_positive := pos }
  have service (e : Fin s) :
      ∃ jets, WindowServesRoomsWith V.chart V.mark V.order V.power near ray jets (key e) := by
    obtain ⟨jets, ready⟩ := through (max (key e).jetOrder (key e).taylorOrder)
    exact ⟨jets, ready V.power V.room le_rfl _ (le_max_left _ _) (le_max_right _ _) below⟩
  choose jets step step0 frame using service
  refine ⟨∑ e, step e, ∑ e, lead e, ∑ e, jets e, Finset.sum_nonneg (fun e _ => step0 e),
    Finset.sum_nonneg (fun e _ => lead0 e), fun back => ?_⟩
  let R := windowWordRequest m k b N paid back Finset.univ pos
  obtain ⟨W, into, classOf, angles, room, read⟩ := select back
  choose reserve reserve0 pad reply using read
  let reference (e : Fin s) := (W e).familyAdmission (reserve e) (reserve0 e)
  have same (e : Fin s) : (key e).SameBeforeCeiling (reference e) := by
    have first : (key e).SameBeforeCeiling (model e) :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact first.trans ((classOf e).trans (sameBeforeCeiling_withBackstep _ _ _))
  choose side serve using fun e => frame e (reference e) (same e) (fun j => (angles e j).le)
  refine ⟨R, ∑ e, |side e|, (lt_add_one _).trans_le (le_max_right _ _),
    fun _ short => Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr short, ?_⟩
  apply plainWindowBandReadsIn_of_members
  intro e
  have one : PlainWindowBandReadsIn V.chart V.mark V.order V.power (fun _ : Fin 1 => K e)
      R (side e) (step e) (fun j => cap j / 4) (jets e) (U ∩ near) (lead e) := by
    intro n₁ b₁ Q ι A sides joins jet taylor shorter angular tuned explicit inner less powers area X fit
    obtain ⟨start, M, _, common, M0, _, estimates⟩ :=
      WindowServesStartsAt.bandReadAt_of_preparedWindowControls (background e) (logarithm e)
        (into e) (pad e) (reply e) (WindowServesRoomsAt.startsAt (serve e)) (step0 e) shape A sides
        (fun j => by rw [angles e j]; exact joins j) jet taylor shorter angular tuned explicit inner less powers X
        (fit.trans (fun _ hx => ⟨room e hx.1, hx.2⟩))
    refine ⟨start, M, common, M0, fun ε ε0 => ?_⟩
    obtain ⟨far, named, values⟩ := estimates 0 ε ε0
    refine ⟨far, named, fun a ready gap high leads before _ => ?_⟩
    obtain ⟨rep, band, _⟩ := values a ready gap high leads before
    exact ⟨rep, band⟩
  intro n₁ b₁ Q κ
  exact PlainWindowBandReadsIn.mono one
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |side i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ e)))
    (Finset.single_le_sum (fun i _ => step0 i) (Finset.mem_univ e))
    (Finset.single_le_sum (fun i _ => lead0 i) (Finset.mem_univ e)) (fun _ => le_rfl)
    (Finset.single_le_sum (fun i _ => Nat.zero_le (jets i)) (Finset.mem_univ e)) subset_rfl
    (n₁ := n₁) (b₁ := b₁) (Q := Q) (κ := κ)

#print axioms commonPlainWindows

end Hilbert16.CleanRoom.PositiveAnalytic
