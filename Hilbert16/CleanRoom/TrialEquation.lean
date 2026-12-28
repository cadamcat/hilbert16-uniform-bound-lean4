import Mathlib.Analysis.Analytic.Constructions
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.EquationAppend
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RootRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrialBlock
import Hilbert16.EliminationCharts.ImplicitGraphScales
/-! # The stage equations on independent trial inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open ContinuousLinearMap
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n q d l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} (E : Endpoint source)

/-- The trial coordinates replace exactly the last ordinary block.
All coordinates are read from the given endpoint and the varied block.
Source lines `05-elimination.tex:319–328,528–564`. -/
def trialMap (_h : E.n = l + q) : Space (E.n + E.k) × Space q →L[ℝ] Space (E.n + E.k) :=
  ContinuousLinearMap.pi fun i =>
    if h : l ≤ i.val ∧ i.val < l + q then
      (ContinuousLinearMap.proj ⟨i.val - l, by omega⟩).comp (snd ℝ _ _)
    else (ContinuousLinearMap.proj i).comp (fst ℝ _ _)

theorem trialMap_apply (h : E.n = l + q) (p : Space (E.n + E.k) × Space q) :
    E.trialMap h p = E.trialPoint h p.1 p.2 := by
  funext i
  simp only [trialMap, trialPoint, ContinuousLinearMap.pi_apply]
  split <;> rfl

/-- Varying the trial unknown preserves the maximum-radius estimate in
independent coordinates. Source lines `05-elimination.tex:212–220,528–546`. -/
theorem trialMap_norm (h : E.n = l + q) : ‖E.trialMap h‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun p => ?_
  rw [one_mul, trialMap_apply, pi_norm_le_iff_of_nonneg (norm_nonneg p)]
  intro i
  unfold trialPoint
  split
  · exact (norm_le_pi_norm p.2 _).trans (le_max_right _ _)
  · exact (norm_le_pi_norm p.1 _).trans (le_max_left _ _)

/-- The actual selected equations are analytic in the retained coordinates
and all trial unknowns on the common room of the endpoint history.
Source lines `05-elimination.tex:319–328,528–567`. -/
theorem equations_trial_analytic (h : E.n = l + q) (idx : Fin q → Fin (d + 1)) (hd : d = E.d)
    (p : Space (E.n + E.k) × Space q) (inside : E.trialPoint h p.1 p.2 ∈ E.field.core.realDomain) :
    AnalyticAt ℝ (fun x => E.equations idx hd (E.trialPoint h x.1 x.2)) p := by
  have trial : (E.trialMap h : Space (E.n + E.k) × Space q → Space (E.n + E.k)) =
      fun x => E.trialPoint h x.1 x.2 := funext (E.trialMap_apply h)
  have atTrial : AnalyticAt ℝ (fun x => E.trialPoint h x.1 x.2) p := by
    rw [← trial]
    exact (E.trialMap h).analyticAt p
  apply analyticAt_pi_iff.mpr
  intro i
  let j := Fin.cast (congrArg Nat.succ hd) (idx i)
  have slotRoom : E.trialPoint h p.1 p.2 ∈ (E.slots j).core.realDomain := by
    rw [E.history.slot_domain j]
    exact inside
  change AnalyticAt ℝ ((E.slots j).value ∘ fun x => E.trialPoint h x.1 x.2) p
  exact ((E.slots j).analytic _ slotRoom).comp_of_eq atTrial rfl

/-- Put the retained ordinary and free coordinates before the unknown block
when applying the quantitative implicit estimate to the actual equations.
Source lines `05-elimination.tex:319–328,495–506,528–567`. -/
def trialOrder (h : E.n = l + q) : Fin (E.n + E.k) ≃ Fin ((l + E.k) + q) :=
  let oldBlocks : Fin ((l + q) + E.k) ≃ (Fin l ⊕ Fin q) ⊕ Fin E.k :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
  let swap : (Fin l ⊕ Fin q) ⊕ Fin E.k ≃ (Fin l ⊕ Fin E.k) ⊕ Fin q :=
    (Equiv.sumAssoc _ _ _).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm)
  let newBlocks : (Fin l ⊕ Fin E.k) ⊕ Fin q ≃ Fin ((l + E.k) + q) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  (finCongr (congrArg (· + E.k) h)).trans (oldBlocks.trans (swap.trans newBlocks))

private theorem trialOrder_ordinary (h : E.n = l + q) (j : Fin (l + q)) :
    finCongr (congrArg (· + E.k) h) (Fin.castAdd E.k (Fin.cast h.symm j)) = Fin.castAdd E.k j := by
  apply Fin.ext
  rfl

theorem trialOrder_prefix (h : E.n = l + q) (j : Fin l) :
    E.trialOrder h (Fin.castAdd E.k (Fin.cast h.symm (Fin.castAdd q j))) =
      Fin.castAdd q (Fin.castAdd E.k j) := by
  rw [trialOrder, Equiv.trans_apply, E.trialOrder_ordinary h]
  simp

theorem trialOrder_axis (h : E.n = l + q) (j : Fin q) :
    E.trialOrder h (E.axis h j) = Fin.natAdd (l + E.k) j := by
  rw [axis, trialOrder, Equiv.trans_apply, E.trialOrder_ordinary h]
  simp

theorem trialOrder_free (h : E.n = l + q) (j : Fin E.k) :
    E.trialOrder h (Fin.natAdd E.n j) = Fin.castAdd q (Fin.natAdd l j) := by
  have cast : finCongr (congrArg (· + E.k) h) (Fin.natAdd E.n j) = Fin.natAdd (l + q) j :=
    Fin.ext (by change E.n + j.val = (l + q) + j.val; rw [h])
  simp [trialOrder, cast]

/-- Reordering the free coordinates and unknowns preserves the maximum
norm of the independent inputs, so the power bounds use the same radii. -/
def trialPackedInputs (h : E.n = l + q) : Space ((l + E.k) + q) ≃ₗᵢ[ℝ] Space (E.n + E.k) where
  toLinearEquiv := LinearEquiv.funCongrLeft ℝ ℝ (E.trialOrder h)
  norm_map' x := by
    change ‖x ∘ E.trialOrder h‖ = ‖x‖
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j => norm_le_pi_norm x (E.trialOrder h j)
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
      obtain ⟨i, rfl⟩ := (E.trialOrder h).surjective j
      exact norm_le_pi_norm (x ∘ E.trialOrder h) i

theorem trialPackedInputs_axis (h : E.n = l + q) (x : Space (l + E.k)) (v : Space q) (j : Fin q) :
    E.trialPackedInputs h (Fin.append x v) (E.axis h j) = v j := by
  change Fin.append x v (E.trialOrder h (E.axis h j)) = v j
  rw [trialOrder_axis, Fin.append_right]

theorem trialPackedInputs_free (h : E.n = l + q) (x : Space (l + E.k)) (v : Space q) (j : Fin E.k) :
    E.trialPackedInputs h (Fin.append x v) (Fin.natAdd E.n j) = x (Fin.natAdd l j) := by
  change Fin.append x v (E.trialOrder h (Fin.natAdd E.n j)) = x (Fin.natAdd l j)
  rw [trialOrder_free, Fin.append_left]

/-- Read the retained inputs from the actual point of the equation stage. -/
def retainedTrialValues (h : E.n = l + q) (x : Space (E.n + E.k)) : Space (l + E.k) :=
  fun j => (E.trialPackedInputs h).symm x (Fin.castAdd q j)

/-- Packing the retained inputs with a varied unknown block gives the exact
trial point of the history. Source lines `05-elimination.tex:319–328,528–564`. -/
theorem trialPackedInputs_rebuild (h : E.n = l + q) (x : Space (E.n + E.k)) (v : Space q) :
    E.trialPackedInputs h (Fin.append (E.retainedTrialValues h x) v) = E.trialPoint h x v := by
  have recover (i : Fin (E.n + E.k)) :
      (E.trialPackedInputs h).symm x (E.trialOrder h i) = x i :=
    congrFun ((E.trialPackedInputs h).apply_symm_apply x) i
  have ordinary (i : Fin (l + q)) :
      E.trialPackedInputs h (Fin.append (E.retainedTrialValues h x) v)
          (Fin.castAdd E.k (Fin.cast h.symm i)) = E.trialPoint h x v (Fin.castAdd E.k (Fin.cast h.symm i)) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have kept : ¬ (l ≤ (Fin.castAdd E.k (Fin.cast h.symm (Fin.castAdd q j))).val ∧
          (Fin.castAdd E.k (Fin.cast h.symm (Fin.castAdd q j))).val < l + q) := by
        change ¬ (l ≤ j.val ∧ j.val < l + q)
        omega
      rw [trialPoint, dite_eq_right kept]
      change Fin.append (E.retainedTrialValues h x) v (E.trialOrder h
        (Fin.castAdd E.k (Fin.cast h.symm (Fin.castAdd q j)))) = x (Fin.castAdd E.k (Fin.cast h.symm (Fin.castAdd q j)))
      rw [E.trialOrder_prefix h j, Fin.append_left, retainedTrialValues, ← E.trialOrder_prefix h j]
      exact recover _
    · change E.trialPackedInputs h (Fin.append (E.retainedTrialValues h x) v) (E.axis h j) =
        E.trialPoint h x v (E.axis h j)
      rw [trialPackedInputs_axis, trial_at_axis]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.cast_cast, Fin.cast_refl, id_eq] using ordinary (Fin.cast h j)
  · rw [trialPackedInputs_free, trial_free, retainedTrialValues, ← E.trialOrder_free h j]
    exact recover _

/-- The packed input is the regular system's ordinary graph input in the
original coordinate order. Source lines `05-elimination.tex:319–328`. -/
theorem trialPackedInputs_graphInput (h : E.n = l + q) (y : Space (l + E.k)) (v : Space q) :
    E.trialPackedInputs h (Fin.append y v) =
      realOrdinaryGraphInput y v ∘ finCongr (congrArg (· + E.k) h) := by
  have ordinary (i : Fin (l + q)) :
      E.trialPackedInputs h (Fin.append y v) (Fin.castAdd E.k (Fin.cast h.symm i)) =
        realOrdinaryGraphInput y v (Fin.castAdd E.k i) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change Fin.append y v (E.trialOrder h (Fin.castAdd E.k (Fin.cast h.symm (Fin.castAdd q j)))) =
        realOrdinaryGraphInput y v (Fin.castAdd E.k (Fin.castAdd q j))
      rw [E.trialOrder_prefix h j, Fin.append_left, realOrdinaryGraphInput, Fin.append_left, Fin.append_left]
      rfl
    · change E.trialPackedInputs h (Fin.append y v) (E.axis h j) =
        realOrdinaryGraphInput y v (Fin.castAdd E.k (Fin.natAdd l j))
      rw [E.trialPackedInputs_axis h y v j, realOrdinaryGraphInput, Fin.append_left, Fin.append_right]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · obtain ⟨a, rfl⟩ := (finCongr h).symm.surjective j
    change E.trialPackedInputs h (Fin.append y v) (Fin.castAdd E.k (Fin.cast h.symm a)) =
      realOrdinaryGraphInput y v (finCongr (congrArg (· + E.k) h) (Fin.castAdd E.k (Fin.cast h.symm a)))
    rw [E.trialOrder_ordinary h a]
    exact ordinary a
  · have free : finCongr (congrArg (· + E.k) h) (Fin.natAdd E.n j) = Fin.natAdd (l + q) j :=
      Fin.ext (by change E.n + j.val = (l + q) + j.val; rw [h])
    change E.trialPackedInputs h (Fin.append y v) (Fin.natAdd E.n j) =
      realOrdinaryGraphInput y v (finCongr (congrArg (· + E.k) h) (Fin.natAdd E.n j))
    rw [free, E.trialPackedInputs_free h y v j, realOrdinaryGraphInput, Fin.append_right]
    rfl

/-- The packed field is computed from the selected equation slots of the
endpoint. Its source is the corresponding preimage of the shared room. -/
def packedEquation (h : E.n = l + q) (idx : Fin q → Fin (d + 1)) (hd : d = E.d) :
    Space ((l + E.k) + q) → Space q := E.equations idx hd ∘ E.trialPackedInputs h

theorem packedEquation_on_trial (h : E.n = l + q) (idx : Fin q → Fin (d + 1)) (hd : d = E.d)
    (x : Space (E.n + E.k)) (v : Space q) :
    E.packedEquation h idx hd (Fin.append (E.retainedTrialValues h x) v) = E.equations idx hd (E.trialPoint h x v) := by
  rw [packedEquation, Function.comp_apply, trialPackedInputs_rebuild]

theorem packedEquation_analytic (h : E.n = l + q) (idx : Fin q → Fin (d + 1)) (hd : d = E.d) :
    AnalyticOnNhd ℝ (E.packedEquation h idx hd)
      (E.trialPackedInputs h ⁻¹' E.field.core.realDomain) := by
  intro p hp
  apply analyticAt_pi_iff.mpr
  intro i
  let j := Fin.cast (congrArg Nat.succ hd) (idx i)
  have slotRoom : E.trialPackedInputs h p ∈ (E.slots j).core.realDomain := by
    rw [E.history.slot_domain j]
    exact hp
  change AnalyticAt ℝ ((E.slots j).value ∘ E.trialPackedInputs h) p
  exact ((E.slots j).analytic _ slotRoom).comp_of_eq
    ((E.trialPackedInputs h).toContinuousLinearEquiv.toContinuousLinearMap.analyticAt p) rfl

#print axioms trialMap_norm
#print axioms equations_trial_analytic
#print axioms trialPackedInputs_axis
#print axioms trialPackedInputs_free
#print axioms trialPackedInputs_rebuild
#print axioms packedEquation_on_trial
#print axioms packedEquation_analytic

end Hilbert16.CleanRoom.Endpoint

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag : Type} {m k n M K l q d : ℕ} {F : FlagSignature m k} {b : Space n}
  {G : FlagSignature M K} {c : Space l} {u : Space q}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag G (l + q) (Fin.append c u)}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- The packed independent coordinates give the input used by the regular
equation construction in this history. Source lines `05-elimination.tex:319–328`. -/
theorem trialPackedInputs_graphInput (y : Space (l + K)) (v : Space q) :
    H.endpoint.trialPackedInputs rfl (Fin.append y v) = realOrdinaryGraphInput y v :=
  H.endpoint.trialPackedInputs_graphInput (l := l) (q := q) rfl y v

/-- The center used in a trial is the graph selected by the history's
regular solve. In the actual packed equations it has the exact zero and
the same unknown derivative. Source lines `05-elimination.tex:319–332,528–550`. -/
theorem packed_at_selected_regular_graph (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome) :
    let J := (Stage.solveWithRaws Y B idx H.ready reg).get ok
    AnalyticOnNhd ℝ J.2.1.value J.1.problem.sourceDomain ∧
    ∀ y ∈ J.1.problem.sourceDomain,
      H.endpoint.trialPackedInputs rfl (Fin.append y (J.2.1.value y)) ∈ H.endpoint.field.core.realDomain ∧
      H.endpoint.packedEquation rfl idx rfl (Fin.append y (J.2.1.value y)) = 0 ∧
      fderiv ℝ (fun v => H.endpoint.packedEquation rfl idx rfl (Fin.append y v)) (J.2.1.value y) =
        (J.2.1.jacobian y).toContinuousLinearMap := by
  let J := (Stage.solveWithRaws Y B idx H.ready reg).get ok
  refine ⟨J.2.1.analytic, fun y hy => ?_⟩
  have hit : realOrdinaryGraphInput y (J.2.1.value y) ∈ (Y 0).core.realDomain :=
    J.1.context_room y hy _ (J.1.root_room J.2.1 hy)
  have same (v : Space q) (hv : realOrdinaryGraphInput y v ∈ (Y 0).core.realDomain) :
      H.endpoint.packedEquation rfl idx rfl (Fin.append y v) = J.1.problem.equation (Fin.append y v) := by
    rw [J.1.actual_equation]
    funext i
    rw [(Stage.system Y idx H.ready reg).equation_append, Stage.equation_value Y idx H.ready reg i _ hv]
    change (Y (idx i)).value (H.endpoint.trialPackedInputs rfl (Fin.append y v)) =
      (Y (idx i)).value (realOrdinaryGraphInput y v)
    rw [H.trialPackedInputs_graphInput]
  have continuousInput : Continuous (fun v : Space q => realOrdinaryGraphInput y v) := by
    simp_rw [← H.trialPackedInputs_graphInput]
    exact (H.endpoint.trialPackedInputs rfl).continuous.comp
      ((Fin.appendIsometry (α := ℝ) (l + K) q).continuous.comp (continuous_const.prodMk continuous_id))
  have near : ∀ᶠ v in 𝓝 (J.2.1.value y), realOrdinaryGraphInput y v ∈ (Y 0).core.realDomain :=
    continuousInput.continuousAt.preimage_mem_nhds ((Y 0).core.realDomain_open.mem_nhds hit)
  have germ : (fun v => H.endpoint.packedEquation rfl idx rfl (Fin.append y v)) =ᶠ[𝓝 (J.2.1.value y)]
      fun v => J.1.problem.equation (Fin.append y v) := near.mono same
  exact ⟨(H.trialPackedInputs_graphInput y (J.2.1.value y)).symm ▸ hit,
    (same _ hit).trans (J.2.1.equation y hy), germ.fderiv_eq.trans (J.2.1.actual_jacobian y hy)⟩

#print axioms trialPackedInputs_graphInput
#print axioms packed_at_selected_regular_graph

end Hilbert16.CleanRoom.StageHistory
