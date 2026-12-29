import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.CleanRoom.Calculus.RoomGaps
import Hilbert16.CleanRoom.Calculus.MemberRestart
import Hilbert16.CleanRoom.Calculus.LabelPull
import Hilbert16.CleanRoom.Calculus.WideSlotSlow
/-! # A core of the graph over a sheet room serves its frame

A core of the graph over a sheet room, whose backgrounds and logarithms contain those of the old chart pulled back along
the band sheets, serves its frame when the old chart grows on its frame, exactly as a solved slot over the room of the
graph does: the provisional family over its trials is a family of the graph over the sheet room, and the far targets,
the jets and the gaps of its solved determinations hold there. So the wide chart of the solved slots is served, and
every solved slot has a wide frame.
Source: `02-flags.tex:288–407,581–774`; `03-separation.tex:91–147`;
`04-calculus.tex:36–127,223–241,663–694,795–855,905–1004`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- The first lower edge of a cut member lies below the smaller of the inverse rate and the depth over the larger of
the constant of the members and the inverse of the smaller of one and the constant of the cut. -/
theorem cutFirst_le {r d K Dm D L : ℝ} (r0 : 0 < r) (d0 : 0 ≤ d) (d1 : d ≤ 1) (K0 : 0 < K) (Dm0 : 0 < Dm)
    (hD : D = max Dm (1 / min 1 K)) (low : L ≤ -(min (1 / r) d / Dm)) :
    max L (-(1 / max r (1 / K))) ≤ -(min (1 / r) d / D) := by
  have k0 : 0 < min 1 K := lt_min one_pos K0
  have DmD : Dm ≤ D := hD ▸ le_max_left _ _
  have kD : 1 / min 1 K ≤ D := hD ▸ le_max_right _ _
  have D0 : 0 < D := lt_of_lt_of_le Dm0 DmD
  have μ0 : 0 ≤ min (1 / r) d := le_min (by positivity) d0
  have μ1 : min (1 / r) d ≤ 1 := (min_le_right _ _).trans d1
  have μr : min (1 / r) d ≤ 1 / r := min_le_left _ _
  set μ := min (1 / r) d
  have h1 : μ / D ≤ μ / Dm := div_le_div_of_nonneg_left μ0 Dm0 DmD
  have h2 : μ / D ≤ μ * min 1 K := by
    rw [div_le_iff₀ D0]
    have one : 1 ≤ D * min 1 K := (div_le_iff₀ k0).mp kD
    linarith [mul_le_mul_of_nonneg_left one μ0]
  have h3 : μ * min 1 K ≤ 1 / max r (1 / K) := by
    rcases le_total r (1 / K) with h | h
    · rw [max_eq_right h, one_div_one_div]
      linarith [mul_le_mul_of_nonneg_right μ1 k0.le, min_le_right 1 K]
    · rw [max_eq_left h]
      linarith [mul_le_of_le_one_right μ0 (min_le_left 1 K)]
  exact max_le (low.trans (neg_le_neg h1)) (neg_le_neg (h2.trans h3))

/-- The depth of the first band below the real ray along the free paths, as a depth of a core of the graph.
Source: `03-separation.tex:276–277`; `04-calculus.tex:675–687,905–922`. -/
def firstRayDepth (Z : PacketCore G.graph.Lift F n b) : JointGrowth.RayDepth Z where
  value := fun φ t x => G.firstBandDepth φ t x
  continuous := fun P _ => (G.firstBandDepth_continuous P.freeLog).continuousOn

/-- The old request of the solved gaps for a served request: joins sixteen times those of the request, the Taylor
order at least twenty-four, and a backstep one beyond. Source: `04-calculus.tex:46–77,795–869`. -/
def roomOldRequest (Wq : PacketRequest m n k b) : PacketRequest m (n + q) k (Fin.append b u) :=
  plainRequest (concentricRoom (Fin.append b u) one_pos) (fun j => 16 * Wq.maximumJoinEpsilon j)
    (fun j => by have := Wq.maximumJoinEpsilon_positive j; positivity) 0 (max 24 Wq.taylorOrder) (Wq.backstep + 1)
    (by linarith [Wq.backstep_positive])

/-- The old request at a lead has its backstep at most two beyond the request and the lead. -/
theorem roomOldRequest_backstep_le (Wq : PacketRequest m n k b) {lead : ℝ} (lead0 : 0 ≤ lead) :
    (roomOldRequest (q := q) (u := u) Wq).backstep ≤ Wq.backstep + lead + 2 := by
  change Wq.backstep + 1 ≤ Wq.backstep + lead + 2
  linarith

/-- The path marks of the first band are the real determination of a core of the graph over a sheet room.
Source: `04-calculus.tex:95–109,675–687`. -/
theorem roomSlot_firstMarks (σ : G.SheetRoom) {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z) :
    FirstMarks Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) := by
  intro φ sign x hx
  have fb : Z.firstBand = S.context.firstBand := Fin.ext (Z.firstBand_zero.trans S.context.firstBand_zero.symm)
  rw [slot.lift x hx, fb]
  simp [pathMark, G.first_tag (σ.wide (slot.room hx)) φ sign] <;> rfl

end SheetGraph

end Hilbert16.CleanRoom
