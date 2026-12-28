import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BranchCenter
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveStage
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrackingPartials
import Hilbert16.EliminationNumerics.Blocks
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Regularity of a replayed square system

Use the analytic representatives of the lifted slots themselves. The
first-order comparison at the lifted anchors identifies their base
values and their Jacobian in the unknown block with those of the center
system. This tests regularity before solving on the lifted chart.
Source: `04-calculus.tex:197–220,675–687`, `05-elimination.tex:319–328`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics

variable {n n' q : ℕ} {u : Space q} {b : Space n} {b' : Space n'}

/-- The entries of the partial Jacobian are ordinary partials of the
component functions in the final block. -/
theorem solved_jacobian_entry {L : Space (n + q) → Space q}
    (h : AnalyticAt ℝ L (Fin.append b u)) (i j : Fin q) :
    fderiv ℝ (fun x => L (Fin.append b x)) u (Pi.single j 1) i =
      fderiv ℝ (fun z => L z i) (Fin.append b u) (Pi.single (Fin.natAdd n j) 1) := by
  have single : unkIncl n q (Pi.single j 1) = Pi.single (Fin.natAdd n j) 1 := by
    funext l
    refine Fin.addCases (fun k => ?_) (fun k => ?_) l
    · have ne : Fin.castAdd q k ≠ Fin.natAdd n j := by
        intro e
        have := congrArg Fin.val e
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega
      simp [ne]
    · by_cases eq : k = j <;> simp [eq]
  let p := (ContinuousLinearMap.proj i : Space q →L[ℝ] ℝ)
  have row : fderiv ℝ (fun z => L z i) (Fin.append b u) =
      p.comp (fderiv ℝ L (Fin.append b u)) :=
    (p.hasFDerivAt.comp _ h.differentiableAt.hasFDerivAt).fderiv
  rw [row, fderiv_append_right h.differentiableAt, ContinuousLinearMap.comp_apply, single]
  rfl

theorem solved_jacobian_eq {L : Space (n + q) → Space q} {L' : Space (n' + q) → Space q}
    (h : AnalyticAt ℝ L (Fin.append b u)) (h' : AnalyticAt ℝ L' (Fin.append b' u))
    (entries : ∀ i j : Fin q,
      fderiv ℝ (fun z => L z i) (Fin.append b u) (Pi.single (Fin.natAdd n j) 1) =
      fderiv ℝ (fun z => L' z i) (Fin.append b' u) (Pi.single (Fin.natAdd n' j) 1)) :
    fderiv ℝ (fun x => L (Fin.append b x)) u = fderiv ℝ (fun x => L' (Fin.append b' x)) u := by
  apply ContinuousLinearMap.ext
  intro v
  rw [← (Pi.basisFun ℝ (Fin q)).sum_repr v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, Pi.basisFun_apply]
  congr 1
  funext i
  rw [solved_jacobian_entry h, solved_jacobian_entry h', entries]

namespace StageHistory

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A₀ : PacketRegimeWitness P.core}
  {source : RootCertificate P A₀}
  {TU : Type} {MU KU dU : ℕ} {GU : FlagSignature MU KU}
  {YU : Fin (dU + 1) → RealPacketField TU GU (n + q) (Fin.append b u)}
  {BU : PacketRegimeWitness (YU 0).core}
  {TW : Type} {MW KW dW : ℕ} {GW : FlagSignature MW KW}
  {YW : Fin (dW + 1) → RealPacketField TW GW (n' + q) (Fin.append b' u)}
  {BW : PacketRegimeWitness (YW 0).core}

/-- The same equation slots after the replay pass the regularity test.
Only the values and the first partials in the solved variables are used. -/
theorem regular_of_slot_comparison (HU : StageHistory source YU BU)
    (HW : StageHistory source YW BW) {idx : Fin q → Fin (dU + 1)} (reg : Stage.Regular YU idx)
    {σ : Fin n → Fin n'} {τF : Fin KU → Fin KW}
    (hσ : Function.Injective σ) (hτF : Function.Injective τF)
    (τB : Fin (dU + 1) → Fin (dW + 1)) {s : ℕ → ℕ}
    (track : Tracks BU.point (Fin.append b u)
      (fun i => select (passiveSigma σ q) τF (BW.point i)) s)
    {ρ : ℕ → ℝ} {power k₁ : ℕ} {freeW : Fin k₁ → Fin KW}
    (lim : Tendsto ρ atTop (𝓝 0)) (pos : ∀ᶠ i in atTop, 0 < ρ i)
    (inside : ∀ᶠ i in atTop, select (passiveSigma σ q) τF (BW.point i) ∈ (YU 0).core.realDomain)
    (near : ∀ i, NearIn BW.point ρ power (frozenSlice freeW BW.point) 1 1
      (fun _ => (YW (τB (idx i))).value)
      (fun _ => (YU (idx i)).value ∘ select (passiveSigma σ q) τF)) :
    Stage.Regular YW (τB ∘ idx) := by
  obtain ⟨L, hL, coeff, zero, bij⟩ := reg
  let R (i : Fin q) := Classical.choice (HW.ordinary_limit (τB (idx i)))
  let W : Space (n' + q) → Space q := fun z i => (R i).value z
  have hW : AnalyticAt ℝ W (Fin.append b' u) :=
    analyticAt_pi_iff.mpr fun i => (R i).analytic_at
  have self : Tracks BW.point (Fin.append b' u) BW.point id :=
    Tracks.self tendsto_id BW.ordinary_converges
  have dom : ∀ᶠ i in atTop, BW.point i ∈ (YW 0).core.realDomain :=
    Eventually.of_forall BW.admissible
  have rows (i : Fin q) : AnalyticAt ℝ (fun z => L z i) (Fin.append b u) :=
    analyticAt_pi_iff.mp hL i
  have hc (i : Fin q) : ((YU (idx i)).core.tree.array true).coeff 0 =
      realCoefficientGerm (fun z => L z i) (rows i) := (coeff i true).symm
  refine ⟨W, hW, fun i side => ((R i).zero_coefficient side).symm, ?_, ?_⟩
  · funext i
    have right := HU.tendsto_coefficient_tracking (.base (idx i)) rfl (HU.positive _)
      (rows i) (hc i) track inside
    have left := HW.tendsto_coefficient_tracking (.base (τB (idx i))) rfl (HW.positive _)
      (R i).analytic_at ((R i).zero_coefficient true) self dom
    exact ((near i).same_limit (frozenSlice_anchor _ _) lim pos left right).trans (congrFun zero i)
  · suffices e : fderiv ℝ (fun x => W (Fin.append b' x)) u =
        fderiv ℝ (fun x => L (Fin.append b x)) u by rwa [e]
    refine solved_jacobian_eq hW hL fun i j => ?_
    have left := HW.tendsto_partial_tracking (τB (idx i)) (Fin.natAdd n' j)
      (R i).analytic_at ((R i).zero_coefficient true) self dom
    have right := HU.tendsto_partial_tracking (idx i) (Fin.natAdd n j) (rows i) (hc i) track inside
    let l := Fin.castAdd KU (Fin.natAdd n j)
    have d := (near i).deriv (order := 0)
      (Pi.single (selectIndex (passiveSigma σ q) τF l) 1) (pos.mono fun _ h => h.le)
    refine d.same_limit (frozenSlice_anchor _ _) lim pos ?_ ?_
    · have eq : selectIndex (passiveSigma σ q) τF l = Fin.castAdd KW (Fin.natAdd n' j) := by
        simp only [l, selectIndex, Fin.addCases_left, passiveSigma, Fin.addCases_right]
      rw [eq]
      exact left
    · simp only [fderiv_select (passiveSigma_injective hσ q) hτF]
      exact right

end StageHistory

#print axioms solved_jacobian_entry
#print axioms solved_jacobian_eq
#print axioms StageHistory.regular_of_slot_comparison

end Hilbert16.CleanRoom
