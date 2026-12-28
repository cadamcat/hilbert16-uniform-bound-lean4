import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.ProbeFamilies
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.ScalarGraphSources
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchOneRoom
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedRegime
import Hilbert16.CleanRoom.Calculus.SolvedServedBridge
import Hilbert16.CleanRoom.Calculus.WideReads
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.EliminationCharts.OrdinaryRequestRooms
import Hilbert16.EliminationCharts.PacketReferenceTargets
/-! # The room of the graph cut to a smaller frame

A frame which restricts the context may have a smaller real room. The real branch of the graph is near the limiting
root at the far points with ordinary part near the ordinary point (`branch_close`), so on a product of a ball about the
ordinary point and a far free region inside the free room of the frame the graph inputs lie in the room of the frame.
Every real target of the context and every regime of the context, with the unknowns erased, eventually lies in this
product: their ordinary inputs tend to the ordinary point or lie in a chosen room, their free inputs are their free
scales, which enter every far region, and they eventually lie in the room of the frame by its cofinality.
Source: `02-flags.tex:51–71,467–493`; `04-calculus.tex:46–77,210–241,540–605,623–652,675–687`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}

section Targets

variable {T₁ : Type} {C : PacketCore T₁ F (n + q) (Fin.append b u)} {R : PacketRequest m (n + q) k (Fin.append b u)}

/-- With the unknowns erased, the free inputs of real targets are their free scales. -/
theorem targets_erased_free (T : PacketTargets C R) (a : ℕ) :
    packetFreeInput (eraseGraphState (T.point a)) = fun l => T.flag.scale a (F.freeNode l) := by
  have band : T.firstBand = C.firstBand := Fin.ext (T.firstBand_zero.trans C.firstBand_zero.symm)
  have same : ∀ i, (T.logarithm a i).value = (C.realLogarithm _ (T.point_admissible a) i).value := by
    intro i
    have key : ∀ (f : Fin m) (_ : f = C.firstBand)
        (r : RepresentativeAt (C.logarithm true f i) (T.lift a) (fun j => (T.point a j : ℂ))),
        r.value = (C.realLogarithm _ (T.point_admissible a) i).value := by
      rintro f rfl r
      exact RepresentativeAt.value_eq_of_eq r _ (T.lift_real a) rfl
    exact key _ band _
  funext l
  rw [T.flag_scale, same, ← C.realScale_identity _ (T.point_admissible a),
    Target.independent C _ (T.point_admissible a)]
  simp only [packetFreeInput, eraseGraphState, Fin.append_right]

/-- With the unknowns erased, real targets eventually enter every far region. -/
theorem targets_farFree (T : PacketTargets C R) (level : ℝ) :
    ∀ᶠ a in atTop, packetFreeInput (eraseGraphState (T.point a)) ∈ farFree F level :=
  (saturated_farFree T.flag_saturated level).mono fun a h => by rw [targets_erased_free T a]; exact h

end Targets

section Shrink

variable {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

/-- A pull room shrinks to every open product inside it about the ordinary point. -/
def PullRoom.shrink (D : PullRoom G) (O : Set (Space n)) (W : Set (Space k)) (openO : IsOpen O) (base : b ∈ O)
    (hO : O ⊆ D.ordinaryDomain) (openW : IsOpen W) (hW : W ⊆ D.freeDomain) : PullRoom G where
  ordinaryDomain := O
  ordinary_open := openO
  ordinary_contains := base
  freeDomain := W
  free_open := openW
  value := D.value
  analytic y h₁ h₂ := D.analytic y (hO h₁) (hW h₂)
  realLift := D.realLift
  realLift_fixed y h₁ h₂ := D.realLift_fixed y (hO h₁) (hW h₂)
  real_central y h₁ h₂ := D.real_central y (hO h₁) (hW h₂)
  realFirstBand sign y h₁ h₂ := D.realFirstBand sign y (hO h₁) (hW h₂)

end Shrink

variable {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- **The room of the graph cut to a frame which restricts the context.** A pull room of the graph inside its room, with
its branch and its lifts, on which the graph inputs lie in the room of the frame, and which every real target of the
context, for a refined request, and every regime of the context eventually enter with the unknowns erased.
Source: `02-flags.tex:51–71,467–493`; `04-calculus.tex:46–77,210–241,540–605,623–652,675–687`. -/
theorem SheetGraph.exists_cutRoom (H : SheetGraph X L weight) {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
    (frameCut : PacketRestriction S.context Ko) :
    ∃ D : PullRoom H.graph, D.realDomain ⊆ H.graph.realDomain ∧ D.value = H.branch.value ∧
      D.realLift = H.graph.realLift ∧
      (∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ Ko.realDomain) ∧
      (∀ O : PacketRequest m (n + q) k (Fin.append b u), ∃ O' : PacketRequest m (n + q) k (Fin.append b u),
        O.Refines O' ∧ ∀ T : PacketTargets S.context O', ∀ᶠ a in atTop, eraseGraphState (T.point a) ∈ D.realDomain) ∧
      ∀ A : PacketRegimeWitness S.context, ∀ᶠ a in atTop, eraseGraphState (A.point a) ∈ D.realDomain := by
  classical
  obtain ⟨ρ, ρPositive, ρFit⟩ := Metric.isOpen_iff.mp Ko.ordinaryDomain_open _ Ko.ordinary_contains
  obtain ⟨N, M, openN, inN, -, read⟩ := X.reads 0
  obtain ⟨σ, T, σPositive, -, close⟩ := CoreSquare.branch_close X.square H.room H.wide openN inN read ρPositive
  let σ' := min σ ρ
  have σ'Positive : 0 < σ' := lt_min σPositive ρPositive
  let O : Set (Space n) := H.graph.ordinaryDomain ∩ ball b σ'
  let Wf : Set (Space k) := H.graph.freeDomain ∩ (farFree F T ∩ Ko.freeDomain)
  have openO : IsOpen O := H.graph.ordinary_open.inter isOpen_ball
  have baseO : b ∈ O := ⟨H.graph.ordinary_contains, mem_ball_self σ'Positive⟩
  have openW : IsOpen Wf := H.graph.free_open.inter ((isOpen_farFree F T).inter Ko.freeDomain_open)
  let D : PullRoom H.graph := Series.PullRoom.shrink (graphPullRoom H.graph) O Wf openO baseO inter_subset_left
    openW inter_subset_left
  have mem (y : Space (n + k)) : y ∈ D.realDomain ↔
      (packetOrdinaryInput y ∈ H.graph.ordinaryDomain ∧ packetOrdinaryInput y ∈ ball b σ') ∧
        (packetFreeInput y ∈ H.graph.freeDomain ∧ packetFreeInput y ∈ farFree F T ∧
          packetFreeInput y ∈ Ko.freeDomain) :=
    Iff.rfl
  have value : D.value = H.branch.value := rfl
  have lift : D.realLift = H.graph.realLift := rfl
  have split (y : Space (n + k)) : Fin.append (packetOrdinaryInput y) (packetFreeInput y) = y :=
    Fin.append_castAdd_natAdd
  refine ⟨D, fun y hy => ⟨((mem y).mp hy).1.1, ((mem y).mp hy).2.1⟩, value, lift, fun y hy' => ?_,
    fun O₀ => ?_, fun A => ?_⟩
  · -- the graph input lies in the room of the frame
    have hy := (mem y).mp hy'
    have source : y ∈ H.actual.problem.sourceDomain := H.graph.source_room y hy.1.1 hy.2.1
    have wide : y ∈ H.room.problem.sourceDomain := by
      have h := source
      rw [H.source] at h
      exact H.wide_source ⟨h.1, h.2.2⟩
    have ordinary : ‖packetOrdinaryInput y - b‖ < σ' := mem_ball_iff_norm.mp hy.1.2
    have distance : ‖H.wide.value y - u‖ < ρ := by
      have h := close (packetOrdinaryInput y) (ordinary.trans_le (min_le_left _ _)) (packetFreeInput y) hy.2.2.1
        (by rw [split y]; exact wide)
      rwa [split y] at h
    have value : D.value y = H.wide.value y := (congrFun value y).trans (H.same y source)
    refine (Ko.real_domain_product _).mpr ⟨?_, ?_⟩
    · refine ρFit (mem_ball_iff_norm.mpr ((pi_norm_lt_iff ρPositive).mpr fun j => ?_))
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · have h := (norm_le_pi_norm (packetOrdinaryInput y - b) l).trans_lt (ordinary.trans_le (min_le_right _ _))
        simpa only [Pi.sub_apply, realOrdinaryGraphInput, Fin.append_left] using h
      · have h := (norm_le_pi_norm (H.wide.value y - u) l).trans_lt distance
        rw [← value] at h
        simpa only [Pi.sub_apply, realOrdinaryGraphInput, Fin.append_left, Fin.append_right] using h
    · simpa only [realOrdinaryGraphInput, Fin.append_right] using hy.2.2.2
  · -- targets enter the cut room for a refined request
    obtain ⟨O₁, refined₁, graphTargets⟩ := H.graph.cofinal O₀
    obtain ⟨O₂, refined₂, frameTargets⟩ := frameCut.cofinal O₁
    let first : Space (n + q) → Space n := fun x j => x (Fin.castAdd q j)
    have openU : IsOpen (first ⁻¹' ball b σ') := isOpen_ball.preimage (by unfold first; fun_prop)
    have baseU : Fin.append b u ∈ first ⁻¹' ball b σ' := by
      change first (Fin.append b u) ∈ ball b σ'
      simpa only [first, Fin.append_left] using (mem_ball_self σ'Positive : b ∈ ball b σ')
    obtain ⟨O₃, refined₃, selected⟩ :=
      Hilbert16.EliminationCharts.request_refine_ordinary_neighborhood O₂ _ openU baseU
    refine ⟨O₃, (refined₁.trans refined₂).trans refined₃, fun Tg => ?_⟩
    filter_upwards [graphTargets (Tg.weaken (refined₂.trans refined₃)), frameTargets (Tg.weaken refined₃),
      targets_farFree Tg T] with a h₁ h₂ h₃
    have ordinary : packetOrdinaryInput (eraseGraphState (Tg.point a)) = first (packetOrdinaryInput (Tg.point a)) := by
      funext j
      simp only [packetOrdinaryInput, eraseGraphState, first, Fin.append_left]
    have free : packetFreeInput (eraseGraphState (Tg.point a)) = fun j => Tg.point a (Fin.natAdd (n + q) j) := by
      funext j
      simp only [packetFreeInput, eraseGraphState, Fin.append_right]
    refine (mem _).mpr ⟨⟨h₁.1, ?_⟩, ⟨h₁.2, h₃, ?_⟩⟩
    · rw [ordinary]
      exact selected _ (Tg.ordinary_range a)
    · rw [free]
      exact ((Ko.real_domain_product _).mp h₂).2
  · -- regimes enter the cut room
    have ordinary : ∀ᶠ a in atTop, packetOrdinaryInput (eraseGraphState (A.point a)) ∈ O :=
      (erased_ordinary_tendsto A).eventually (openO.mem_nhds baseO)
    have frame : ∀ᶠ a in atTop, A.point a ∈ Ko.realDomain :=
      Hilbert16.EliminationCharts.packetRestriction_eventually_mem_regime frameCut A
        (PacketRequest.nonempty m (n + q) k (Fin.append b u)).some
    filter_upwards [ordinary, H.eventually_erased_room_of A, saturated_farFree A.flag_saturated T, frame]
      with a h₁ h₂ h₃ h₄
    refine (mem _).mpr ⟨h₁, h₂.2, ?_, ?_⟩
    · rw [erased_free A a]
      exact h₃
    · have free : packetFreeInput (eraseGraphState (A.point a)) = fun j => A.point a (Fin.natAdd (n + q) j) := by
        funext j
        simp only [packetFreeInput, eraseGraphState, Fin.append_right]
      rw [free]
      exact ((Ko.real_domain_product _).mp h₄).2

#print axioms targets_erased_free
#print axioms targets_farFree
#print axioms SheetGraph.exists_cutRoom

end Hilbert16.CleanRoom.Series
