import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Context
/-! # Chart rooms and contexts on later angular starts -/

noncomputable section

namespace Hilbert16.RawPackets

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
  {R : PacketRequest m n k b}

/- Proof sketch. Eliminate the retained path and ordinary-test equalities.
Copy the four ChartTestRooms clauses using the determination/room/power fields;
the later start gives the old room-start guard. Keep the same chart context
and use the retained determination. All inputs precede the restriction and
no coverage or evaluation is used. Source: 03-separation.tex:91–112,132–147;
04-calculus.tex:46–77. -/

private theorem background_point_eq_of_path {P Qp : FreePath F}
    (G : AngularGeometry P) (H : AngularGeometry Qp) (path : P = Qp)
    (determination : HEq G.determination H.determination)
    (sign : Bool) (j : Fin m) (z : ℂ) (l : Fin m) :
    (G.determination sign j).background z l =
      (H.determination sign j).background z l := by
  cases path
  have h := eq_of_heq determination
  rw [h]

private theorem path_rate_eq {P Qp : FreePath F} (path : P = Qp) (j : Fin m) (u : ℝ) :
    P.rate j u = Qp.rate j u := by
  cases path
  rfl

private theorem path_referenceLog_eq {P Qp : FreePath F} (path : P = Qp) (j : Fin m) (u : ℝ) :
    P.referenceLog j u = Qp.referenceLog j u := by
  cases path
  rfl

private theorem chartContext_of_path {P Qp : FreePath F} {f g : ℂ → ComplexSpace n}
    (G : AngularGeometry P) (H : AngularGeometry Qp) (path : P = Qp) (ordinary : f = g)
    (determination : HEq G.determination H.determination)
    (Cx : ChartPathContext E Qp g)
    (hdet : ∀ sign j, H.determination sign j =
      chartDetermination E Qp g Cx.region Cx.region_open Cx.analytic) :
    ∃ Cx' : ChartPathContext E P f, ∀ sign j, G.determination sign j =
      chartDetermination E P f Cx'.region Cx'.region_open Cx'.analytic := by
  cases path
  cases ordinary
  have h := eq_of_heq determination
  refine ⟨Cx, ?_⟩
  intro sign j
  rw [h]
  exact hdet sign j

/-- The buffered chart rooms persist when a response begins farther
along the same path. This depends on the restricted determinations and
the contour inequalities. Source: `03-separation.tex:91–112,132–147`,
`04-calculus.tex:46–77,128–133`. -/
theorem chartRooms_of_startRestriction
    (T U : PacketTest F n b R) (s anchor : ℝ)
    (Q : PacketTestStartRestriction T U s anchor)
    (hs : T.geometry.commonStart ≤ s) (hrooms : ChartTestRooms E T)
    : ChartTestRooms E U := by
  rcases hrooms with ⟨hbackground, hwidth, hpower, hlower⟩
  have hvalue : U.ordinary.value = T.ordinary.value := by
    rw [Q.ordinary]
  have hstart (sign : Bool) (j : Fin m) {u : ℝ}
      (hu : (U.geometry.room sign j).start < u) :
      (T.geometry.room sign j).start < u := by
    have hus : s < u := by
      rwa [U.geometry.common_start sign j, Q.start] at hu
    rw [T.geometry.common_start sign j]
    exact lt_of_le_of_lt hs hus
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign j z hz l
    have hzT : z ∈ (T.geometry.room sign j).domain := by
      rw [Q.domains sign j] at hz
      exact hz.1
    rw [background_point_eq_of_path U.geometry T.geometry Q.path Q.determination sign j z l,
      hvalue]
    exact hbackground sign j z hzT l
  · intro sign j u hu
    rcases hwidth sign j u (hstart sign j hu) with ⟨hupper, hside⟩
    rcases Q.rooms sign j with ⟨_, _, hsideEq, hupperEq, _, hwidthEq⟩
    rw [hupperEq, hsideEq, hwidthEq, Q.constant, Q.bufferPower,
      path_rate_eq Q.path j u, path_referenceLog_eq Q.path j u]
    exact ⟨hupper, hside⟩
  · rw [Q.sidePower, Q.bufferPower]
    exact hpower
  · intro sign j hj u hu
    rw [(Q.rooms sign j).1, path_rate_eq Q.path j u]
    exact hlower sign j hj u (hstart sign j hu)

/-- Moving only angular starts and the working anchor retains the chart rooms
and the same chart-path context. Source: 03-separation.tex:91–112,132–147;
04-calculus.tex:46–77. -/
theorem chartRooms_context_of_startRestriction
    (T U : PacketTest F n b R) (s anchor : ℝ)
    (Q : PacketTestStartRestriction T U s anchor)
    (hs : T.geometry.commonStart ≤ s) (hrooms : ChartTestRooms E T)
    (hcontext : ∃ Cx : ChartPathContext E T.path T.ordinary.value,
      ∀ sign j, T.geometry.determination sign j =
        chartDetermination E T.path T.ordinary.value Cx.region Cx.region_open Cx.analytic) :
    ChartTestRooms E U ∧
      ∃ Cx : ChartPathContext E U.path U.ordinary.value,
        ∀ sign j, U.geometry.determination sign j =
          chartDetermination E U.path U.ordinary.value Cx.region Cx.region_open Cx.analytic := by
  obtain ⟨Cx, hretained⟩ := hcontext
  have hvalue : U.ordinary.value = T.ordinary.value := by rw [Q.ordinary]
  exact ⟨chartRooms_of_startRestriction T U s anchor Q hs hrooms,
    chartContext_of_path U.geometry T.geometry Q.path hvalue Q.determination Cx hretained⟩

end Hilbert16.RawPackets
