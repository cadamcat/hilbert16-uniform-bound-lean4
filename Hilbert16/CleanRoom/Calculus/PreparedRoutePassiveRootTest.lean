import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.Calculus.PreparedRouteRetestStart
/-! # The prepared root test with added passive ordinary inputs -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.FlagSequences Hilbert16.EliminationCharts Hilbert16.OneRateLayers
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {m n k q : ℕ} {F : FlagSignature m k}

private def prependOrdinaryFlag (O : OrdinaryFlag F n) (x : ℕ → Space q)
    (small : Tendsto x atTop (𝓝 0)) : OrdinaryFlag F (q+n) := by
  let π := coordinatePullback (Fin.natAdd q : Fin n → Fin (q+n)) (id : Fin m → Fin m)
  refine {
    sequence := O.sequence
    ordinary := fun a => Fin.append (x a) (O.ordinary a)
    ordinaryLimit := Fin.append (0 : Space q) O.ordinaryLimit
    ordinary_converges := ?_
    chart := π ⁻¹' O.chart
    chart_open := O.chart_open.preimage π.continuous
    selected_inside := ?_
    backgroundValue := fun i => O.backgroundValue i ∘ π
    background_analytic := fun i z hz => (O.background_analytic i (π z) hz).comp (π.analyticAt z)
    background_identity := ?_ }
  · apply tendsto_pi_nhds.mpr
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [Fin.append_left, Pi.zero_apply] using tendsto_pi_nhds.mp small i
    · simpa only [Fin.append_right] using tendsto_pi_nhds.mp O.ordinary_converges i
  · intro a
    change π (Fin.append (Fin.append (x a) (O.ordinary a)) (O.sequence.scale a)) ∈ O.chart
    simpa only [π, coordinatePullback_append, Function.comp_def, Fin.append_right, id_eq] using O.selected_inside a
  · intro a i hi
    simpa only [Function.comp_def, π, coordinatePullback_append, Fin.append_right, id_eq] using
      O.background_identity a i hi

/-- The selected flag acquires a leading block of passive ordinary
inputs. It keeps all its original scale values and dependent rows.
Source: `02-flags.tex:94–130`; `04-calculus.tex:1107–1127`. -/
def preparedLeadingPassiveSaturation (O : OrdinaryFlag F n) (sat : Saturated O.sequence)
    (s : ℕ → ℕ) (grows : StrictMono s) (x : ℕ → Space q) (small : Tendsto x atTop (𝓝 0)) : FlagSaturation O where
  scaleCount := m
  freeCount := k
  ordinaryCount := q+n
  signature := F
  flag := prependOrdinaryFlag (restrictFlag O s grows) x small
  subsequence := s
  strictMono := grows
  oldNode := (OrderIso.refl _).toOrderEmbedding
  old_scale _ _ := rfl
  old_dependent _ h := h
  old_background _ _ _ := rfl
  old_coefficient _ _ _ := rfl
  no_new_old_terms _ _ j outside := (outside ⟨j, rfl⟩).elim
  saturated := sat.reindex s grows
  retainedOrdinary := Fin.natAddEmb q
  retained_values a i := Fin.append_right (x a) (O.ordinary (s a)) i

/-- The leading passive block qualifies for the original root retest.
There are no new dependent rows and its added limiting inputs are zero.
Source: `04-calculus.tex:1107–1127`; `05-elimination.tex:256–262`. -/
theorem preparedLeadingPassiveSaturation_eligible (O : OrdinaryFlag F n) (sat : Saturated O.sequence)
    (s : ℕ → ℕ) (grows : StrictMono s) (x : ℕ → Space q) (small : Tendsto x atTop (𝓝 0)) :
    let S := preparedLeadingPassiveSaturation O sat s grows x small
    FloorPlan.eligible S (OrderIso.refl _).toOrderEmbedding := by
  intro S
  refine ⟨fun _ => rfl, ⟨univ, isOpen_univ, mem_univ _, ?_⟩, ?_, ?_, ?_⟩
  · intro i outside
    exact (outside ⟨i, rfl⟩).elim
  · intro i
    change q+i.val = (q+n-n)+i.val
    omega
  · intro j fresh
    change Fin.append (0 : Space q) O.ordinaryLimit j = 0
    induction j using Fin.addCases with
    | left i => rw [Fin.append_left, Pi.zero_apply]
    | right i => exact (fresh ⟨i, rfl⟩).elim
  · intro i outside
    exact (outside ⟨i, rfl⟩).elim

variable {T : Type} {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b} {flag : T = FlagLift F} {e : Joint.Presented T C}

end Hilbert16.CleanRoom.Route
