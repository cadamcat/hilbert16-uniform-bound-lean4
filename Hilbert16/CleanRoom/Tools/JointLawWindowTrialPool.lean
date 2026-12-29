import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Tools.JointLawMatchedWindowFrames
import Hilbert16.CleanRoom.Calculus.WindowRoomService
/-! # One served family of all eligible two-point trials -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}

/-- The two prescribed ordinary inputs have one real column and the
required separation of their squared heights. The trial's earlier
start leaves the service lead along the same path.
Source: `04-calculus.tex:46–77,695–817`. -/
structure WindowTrialTarget (A : ControlledPacketTests F b W ι) (room : OrdinaryRoom n b)
    (least sep step : ℝ) (s : ℕ) where
  member : ι
  point : ℂ
  second : ℂ
  sign : Bool
  band : Fin m
  secondSign : Bool
  secondBand : Fin m
  start : ℝ
  nonreal : point.im ≠ 0
  thin : |point.im| ≤ least
  usable : point ∈ usablePacketBand (A.test member) sign band
  upward : 0 ≤ signedHeight sign point
  column : second.re = point.re
  secondThin : |second.im| ≤ least
  secondRoom : second ∈ ((A.test member).geometry.room secondSign secondBand).domain
  apart : second = point ∨ (second.im ≠ 0 ∧ sep * |second.im| ^ s ≤ |point.im ^ 2 - second.im ^ 2|)
  realRoom : complexify ((A.test member).ordinary.real_reference point.re) ∈ room.smaller
  cut : (A.test member).workingAnchor - W.backstep < start - step
  before : start < point.re
  afterAnchor : (A.test member).path.anchor - R.backstep ≤ start

end Hilbert16.CleanRoom.JointGrowth
