import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.CleanRoom.Calculus.BandSegments
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
/-! # The lifts of an evaluation of a solved scalar are the marks of its free path

An evaluation of a solved scalar on a test has in every band one lift, at which the sheets of the graph are defined on
the whole room of the band. A sheet of a later band is recorded along a free path whose inputs lie extremely near to
the inputs of the graph. So on the whole room of the band the inputs of the test lie extremely near to that path, and a
free path with this property is the free path of the test. The lift of the evaluation is then the mark of the free
path of the test, and every scalar has the same germs at both.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:95–109,223–241,927–939,998–1004`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- **Whole-room rigidity of free paths.** A free path whose inputs at the points of the room of one band of another
path, far out, lie extremely near to its own inputs at some time below the first period is that path.
Source: `02-flags.tex:288–336,581–697`; `04-calculus.tex:223–241,927–939,998–1004`. -/
def RoomRigidity : Prop :=
  ∀ {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F} (G : AngularGeometry P), FollowsFreeRules P →
    FollowsFreeRules Q → ∀ (sign : Bool) (j : Fin m),
      (∀ᶠ u in atTop, ∀ z ∈ (G.room sign j).domain, z.re = u → ∃ z' : ℂ, |z'.im| < Real.pi ∧
        |(Complex.exp z').im| < Real.pi ∧ ∀ l, ‖Complex.exp (P.freeLog z l) - Complex.exp (Q.freeLog z' l)‖ <
          ‖Complex.exp (Q.freeLog z' l)‖ * Real.exp (-Real.exp (Real.exp (pathSize Q.freeLog z')))) →
      Q.freeLog = P.freeLog

/-- **Whole-room rigidity of free paths holds**: the room of a band has a segment of band points at every far real
time, along which the difference of the two paths at each node is carried to the real time.
Source: `02-flags.tex:288–336,581–697`; `04-calculus.tex:223–241,927–939,998–1004`. -/
theorem roomRigidity : RoomRigidity := by
  intro m k F P Q G rulesP rulesQ sign j near
  obtain ⟨κ, κ0, κ1, segments⟩ := G.band_segments sign j near
  exact freeLog_eq_of_segments rulesP rulesQ
    (fun i i' h => G.gap_diverges _ _ (F.freeNode.lt_iff_lt.mpr h)) κ0 κ1 segments

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- A room of a test has a point at every real part past its start. -/
theorem exists_room_point {R₁ : PacketRequest m n k b} (T : PacketTest F n b R₁) (sign : Bool) (j : Fin m) {u₀ : ℝ}
    (late : (T.geometry.room sign j).start < u₀) : ∃ z : ℂ, z ∈ (T.geometry.room sign j).domain ∧ z.re = u₀ := by
  have ord := (T.geometry.room sign j).ordered u₀ late
  have cp := (T.geometry.room sign j).collar_positive u₀ late
  have sp := (T.geometry.room sign j).side_positive u₀ late
  have unit : lateralSign sign * lateralSign sign = 1 := by cases sign <;> simp [lateralSign]
  set v := (T.geometry.room sign j).good u₀
  have hre : (atHeight sign u₀ v).re = u₀ := by simp [atHeight]
  have him : (atHeight sign u₀ v).im = lateralSign sign * v := by simp [atHeight]
  have hh : signedHeight sign (atHeight sign u₀ v) = v := by
    rw [signedHeight, him, ← mul_assoc, unit, one_mul]
  refine ⟨atHeight sign u₀ v, ⟨?_, ?_, ?_⟩, hre⟩
  · rw [hre]
    exact late
  · rw [hre, hh]
    linarith [ord.1]
  · rw [hre, hh]
    linarith [ord.2.1, ord.2.2]

end SheetGraph

end Hilbert16.CleanRoom
