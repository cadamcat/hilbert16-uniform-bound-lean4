import Hilbert16.CleanRoom.Calculus.SheetFamily
import Hilbert16.CleanRoom.Calculus.SolvedBands
import Hilbert16.CleanRoom.Calculus.BoundedRows
/-! # Common thresholds of the far columns of a family

The rate and gap part of a threshold is common to every family, and readiness for it gives the rate and gap
inequalities of the threshold.
Beyond one common threshold the upward points of the usable bands of a family served by the graph are far targets
over the real branch, and the logarithms of determinations close to those of the geometries are close to them.
Source: `04-calculus.tex:46–77,675–687,795–849`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The rate and gap comparisons of a threshold. -/
def rateGapPart (H : RateThreshold m) : RateThreshold m :=
  ⟨H.comparisons.filter fun e => @decide (RateGapExpression e.1) (Classical.propDecidable _)⟩

theorem commonFar_rateGapPart {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (H : RateThreshold m) : CommonFar A (rateGapPart H) := by
  intro e he
  exact @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp he).2

theorem rateGapPart_ready {H : RateThreshold m} {P : FreePath F} {u : ℝ} (h : (rateGapPart H).Ready P u) :
    RateReady H P u := by
  intro e he shape
  exact h e (List.mem_filter.mpr ⟨he, @decide_eq_true _ (Classical.propDecidable _) shape⟩)

/-- Beyond one common threshold the logarithms of determinations whose backgrounds are close to those of the geometry
of a member, to the ninth power of the height, are close to its logarithms.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–77`. -/
theorem controlledFamily_logsReady {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i sign j z, H.Ready (A.test i).path z.re →
      z ∈ ((A.test i).geometry.room sign j).domain →
      ∀ D : BandDetermination (A.test i).path, z ∈ D.domain →
      (∀ l, j ≤ l → ‖D.background z l - ((A.test i).geometry.determination sign j).background z l‖ ≤
        L * |z.im| ^ 9) →
      ∀ l, j ≤ l → ‖D.logarithm l z - ((A.test i).geometry.determination sign j).logarithm l z‖ ≤
        ε / ((1 + (A.test i).path.referenceLog j z.re) ^ 6 * (A.test i).path.rate j z.re) := by
  choose H common close using fun j : Fin m => controlledFamily_logPerturbation_of_order A j 6 1 hL hε
  obtain ⟨far, commonF, weaker⟩ := exists_commonFar_finite A H common
  refine ⟨far, commonF, fun i sign j z ready room D hD bg l jl => ?_⟩
  have h := close j i sign z room (weaker j _ _ ready) (A.test i).path D hD rfl bg l jl
  rwa [pow_one] at h

variable {Tag : Type} {q : ℕ} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable (G : SheetGraph X L weight)

end SheetGraph

end Hilbert16.CleanRoom
