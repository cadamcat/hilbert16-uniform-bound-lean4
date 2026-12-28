import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ControlledPacketStartRestriction
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
noncomputable section

namespace Hilbert16.OneRateLayers.PlannedFrom

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {core : PacketCore Tag F n b}
  {T U : PacketTest F n b R} {s a : ℝ}

private theorem determination_log {P Q : FreePath F}
    (hp : P = Q) {G : AngularGeometry P} {H : AngularGeometry Q}
    (hd : HEq G.determination H.determination)
    (sign : Bool) (j l : Fin m) (z : ℂ) :
    (G.determination sign j).logarithm l z = (H.determination sign j).logarithm l z := by
  subst hp
  exact congrArg (fun D : Bool → Fin m → BandDetermination P =>
    (D sign j).logarithm l z) (eq_of_heq hd)

private theorem determination_background {P Q : FreePath F}
    (hp : P = Q) {G : AngularGeometry P} {H : AngularGeometry Q}
    (hd : HEq G.determination H.determination)
    (sign : Bool) (j l : Fin m) (z : ℂ) :
    (G.determination sign j).background z l = (H.determination sign j).background z l := by
  subst hp
  exact congrArg (fun D : Bool → Fin m → BandDetermination P =>
    (D sign j).background z l) (eq_of_heq hd)

theorem restriction_log (h : PacketTestStartRestriction T U s a)
    (sign : Bool) (j l : Fin m) (z : ℂ) :
    (U.geometry.determination sign j).logarithm l z =
      (T.geometry.determination sign j).logarithm l z :=
  determination_log h.path h.determination sign j l z

theorem restriction_background (h : PacketTestStartRestriction T U s a)
    (sign : Bool) (j l : Fin m) (z : ℂ) :
    (U.geometry.determination sign j).background z l =
      (T.geometry.determination sign j).background z l :=
  determination_background h.path h.determination sign j l z

private def restrictEvaluation {N : ℕ} {g : LiftedFunction Tag N}
    {D V : Set ℂ} {input input' : ℂ → ComplexSpace N}
    (hD : V ⊆ D) (hi : input' = input) (e : LiftedEvaluation g D input) :
    LiftedEvaluation g V input' where
  lift := e.lift
  jet := e.jet
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hW, hzW, ht, hr⟩ := e.locally_represented z (hD hz)
    refine ⟨W, r, hW, hzW, ht, fun w hw => ?_⟩
    simpa only [hi] using hr w ⟨hw.1, hD hw.2⟩

/-- Retain the flag atoms when only room starts change. -/
def restrictFlag (h : PacketTestStartRestriction T U s a)
    (seed : PacketFlagEvaluation core T) : PacketFlagEvaluation core U where
  lift := seed.lift
  root_lifts := seed.root_lifts
  background := fun sign j l => restrictEvaluation
    (by rw [h.domains sign j]; exact inter_subset_left) h.input (seed.background sign j l)
  logarithm := fun sign j l => restrictEvaluation
    (by rw [h.domains sign j]; exact inter_subset_left) h.input (seed.logarithm sign j l)
  background_lift := seed.background_lift
  logarithm_lift := seed.logarithm_lift
  background_identity := by
    intro sign j l z hz
    change (seed.background sign j l).jet [] z = _
    rw [restriction_background h]
    exact seed.background_identity sign j l z (by rw [h.domains sign j] at hz; exact hz.1)
  logarithm_identity := by
    intro sign j l z hz
    change (seed.logarithm sign j l).jet [] z = _
    rw [restriction_log h]
    exact seed.logarithm_identity sign j l z (by rw [h.domains sign j] at hz; exact hz.1)
  cutoffDomain := seed.cutoffDomain
  cutoff := fun c => restrictEvaluation subset_rfl h.input (seed.cutoff c)

theorem restriction_chartRooms {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    (h : PacketTestStartRestriction T U s a) (hs : T.geometry.commonStart ≤ s)
    (hT : ChartTestRooms E T) : ChartTestRooms E U := by
  have hstart (sign : Bool) (j : Fin m) {u : ℝ}
      (hu : (U.geometry.room sign j).start < u) : (T.geometry.room sign j).start < u := by
    rw [U.geometry.common_start, h.start] at hu
    rw [T.geometry.common_start]
    exact lt_of_le_of_lt hs hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign j z hz l
    rw [restriction_background h, h.ordinary]
    exact hT.1 sign j z (by rw [h.domains sign j] at hz; exact hz.1) l
  · intro sign j u hu
    rcases hT.2.1 sign j u (hstart sign j hu) with ⟨hupp, hwidth⟩
    rw [(h.rooms sign j).2.2.2.1, (h.rooms sign j).2.2.1,
      (h.rooms sign j).2.2.2.2.2, h.constant, h.bufferPower,
      congrArg (fun P : FreePath F => P.rate j u) h.path,
      congrArg (fun P : FreePath F => P.referenceLog j u) h.path]
    exact ⟨hupp, hwidth⟩
  · rw [h.sidePower, h.bufferPower]
    exact hT.2.2.1
  · intro sign j hj u hu
    rw [(h.rooms sign j).1, h.path]
    exact hT.2.2.2 sign j hj u (hstart sign j hu)

end Hilbert16.OneRateLayers.PlannedFrom
