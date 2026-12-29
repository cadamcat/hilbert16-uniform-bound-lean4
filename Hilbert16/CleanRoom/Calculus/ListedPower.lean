import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.RoomService
/-! # Restriction to a smaller side power

The same chart serves with its original determinations at a smaller upper side power. Estimates
and mark readings of the original chart serve every family of the restricted chart.

Source: `03-separation.tex:43–54,91–112`; `04-calculus.tex:34–77,128–134,223–241`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- Keep the chart and its determinations, restricting the allowed side powers. -/
def ServedChart.atPower (V : ServedChart C) (power : ℝ) (low : 2 < power) (high : power ≤ V.power) :
    ServedChart C :=
  { V with
    power
    room := low
    serves_at_power := fun r hr le => V.serves_at_power r hr (le.trans high) }

/-- A family carried by the restricted chart is carried by the original chart. -/
theorem ServedChart.carries_of_atPower (V : ServedChart C) {power : ℝ} (low : 2 < power) (high : power ≤ V.power)
    {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
    (h : (V.atPower power low high).carrier.Carries A) : V.carrier.Carries A :=
  ⟨h.tuned, fun i => (h.side_power i).trans high, h.references, h.taylor⟩

/-- The midpoint between the least side power and the power of the chart. -/
def ServedChart.floorPower (V : ServedChart C) : ℝ := (2 + V.power) / 2

theorem ServedChart.two_lt_floorPower (V : ServedChart C) : 2 < V.floorPower := by
  unfold ServedChart.floorPower
  linarith [V.room]

theorem ServedChart.floorPower_lt (V : ServedChart C) : V.floorPower < V.power := by
  unfold ServedChart.floorPower
  linarith [V.room]

/-- Restrict the chart to its midpoint power. -/
def ServedChart.atFloor (V : ServedChart C) : ServedChart C :=
  V.atPower V.floorPower V.two_lt_floorPower V.floorPower_lt.le

namespace JointGrowth

variable {V : ServedChart C} {p : ℝ} (low : 2 < p) (high : p ≤ V.power)

/-- The same answers and good sets serve the restricted families. -/
def ListAnswers.atPower {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
    (S : ListAnswers V L G) : ListAnswers (V.atPower p low high) L G :=
  { S with
    reply := by
      intro a u index on ι A angular carried seed marks δ hδ
      exact S.reply a index on ι A angular (V.carries_of_atPower low high carried) seed marks δ hδ }

/-- The mark reading only tests carried families, so it passes to the restricted chart. -/
theorem ReadsAtMarks.atPower {K : PacketCore Tag F n b} (h : ReadsAtMarks V.carrier V.mark K) :
    ReadsAtMarks (V.atPower p low high).carrier (V.atPower p low high).mark K :=
  fun A angular carried => h A angular (V.carries_of_atPower low high carried)

end JointGrowth

end Hilbert16.CleanRoom
